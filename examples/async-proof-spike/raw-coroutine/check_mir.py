#!/usr/bin/env python3
"""Optional finite-path comparison of pinned rustc MIR and the .343 Lean inputs."""
import argparse
import os
from pathlib import Path
import re
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parents[2] / "tools"))

from compile_async import RUST, build, compile_task
from controls import changes
from project import Branch, projected_bodies
from toolchain_preflight import extraction_env
from validate_async_llbc import INDEXED, read, require

CASES = {
    "ready": ("awaiting", "std::future::Ready"),
    "pending": ("with_pending", "PendingOnce"),
    "wake_once": ("with_wake", "WakeOnce"),
}
RECEIVER = "vetch_async_host::Receiver"
ARITY = {"ctor": 1, "resume": 2, "drop": 1, "child": 2}


def lean_paths(body):
    """One observation per structural path, including failure arms. Storage is checked in Lean."""
    for index, step in enumerate(body):
        if isinstance(step, Branch):
            choices = list(step.labels)
            if step.fallback is not None:
                choices.append(("_", step.fallback))
            require({i for _, i in choices} == set(range(len(step.arms))), "unused LLBC alternative")
            for label, arm in choices:
                for trail in lean_paths(step.arms[arm] + body[index + 1:]):
                    yield (f"when {step.expr} | {label}", *trail)
            return
        if step in ("failure", "finish"):
            yield (step,)
            return
        if not step.startswith(("live ", "dead ")):
            for trail in lean_paths(body[index + 1:]):
                yield (step, *trail)
            return
    yield ()


def mir_paths(blocks):
    """Follow normal edges. Only compiler-generated impossible fallback blocks may be absent."""
    visited = set()

    def walk(bb, active):
        require(bb not in active, "cycle in MIR")
        visited.add(bb)
        *prefix, term = blocks[bb]
        if term in ("finish", "failure"):
            yield (*prefix, term)
        elif term.startswith("goto "):
            for suffix in walk(term[5:], active | {bb}):
                yield (*prefix, *suffix)
        else:
            require(term.startswith("switch "), "unsupported MIR exit")
            expr, choices = term[7:].split(" | ")
            # Charon folds a discriminant immediately consumed by its switch.
            if prefix and expr.startswith("move "):
                dst = expr[5:]
                assignment = f"assign {dst} (tagOf "
                if prefix[-1].startswith(assignment):
                    require(sum(line.count(dst) for block in blocks.values() for line in block) == 2,
                            "shared MIR discriminant temporary")
                    expr = prefix.pop()[len(f"assign {dst} ("):-1]
            for case in choices.split():
                label, target = case.split(":")
                for suffix in walk(target, active | {bb}):
                    yield (*prefix, f"when {expr} | {label}", *suffix)

    paths = list(walk("0", set()))
    require(all(bb in visited or code == ["unreachable"] for bb, code in blocks.items()),
            "unaccounted normal MIR block")
    return paths


def observations(name, traces):
    # One bijection for the entire function. Sharing across any two paths matters.
    locals_ = {str(n): n for n in range(ARITY[name] + 1)}

    def rename(match):
        return f"({locals_.setdefault(match[1], len(locals_))}, ["

    paths = {}
    for trace in traces:
        labels = tuple(op.split(" | ")[1] for op in trace if op.startswith("when "))
        require(labels not in paths, "ambiguous trace")
        paths[labels] = trace
    return {key: tuple(re.sub(r"\((\d+), \[", rename, op) for op in paths[key]) for key in sorted(paths)}


def adapt_frame(code, captures, drop):
    # Rustc numbers the upvars from zero and saved fields within each
    # variant. The logical frame reserves its first fields for captures.
    if drop:
        frame = "1"  # &mut Self
    else:
        pin = "copy (1, [.field none 0])"
        frame, = re.findall(r"(?m)^assign \((\d+), \[\]\) \(" + re.escape(pin) + r"\)$", code)
        code = code.replace(pin, "readPin (1, [.field none 0])")
    prefix = f"({frame}, [.deref, .field "
    for i in range(captures):
        code = code.replace(prefix + f"none {i}])", prefix + f"(some 0) {i}])")

    def saved(m):
        return prefix + f"(some {m[1]}) {captures + int(m[2])}, .field none 1, .field none 0])"
    return re.sub(re.escape(prefix) + r"\(some ([34])\) (\d+)\]\)", saved, code)


def mir_blocks(output, task, slot, *, storage, captures=1):
    arities = {**ARITY, "ctor": captures}
    sections = {}
    header = []
    current = None
    for line in output.splitlines():
        if line.startswith(("task ", "slot ", "variant ")):
            header.append(line.rstrip())
        elif line.startswith("body "):
            _, current, arity = line.split()
            require(current not in sections and int(arity) == arities[current], "unexpected MIR body")
            sections[current] = []
        else:
            require(current is not None, "operation before MIR body")
            sections[current].append(line)
    if slot is None:
        # The direct checker permits the recognized local child's own name.
        slot, = [v[5:] for v in header if v.startswith("slot ")]
        require(re.fullmatch(r"[a-zA-Z_][a-zA-Z_0-9]*", slot), "expected a local child")
    fields, variants = [slot], ["variant 3 0"]
    if captures == 2:
        require(slot == RECEIVER, "expected a receiver pair")
        # The untouched second owner, retained word, two await slots and
        # one shared drop flag. Both suspended layouts must use flag 4.
        fields = [RECEIVER, "u32", RECEIVER, RECEIVER, "bool"]
        variants = ["variant 3 0,2,4", "variant 4 1,3,4"]
    require(header == [f"task {task}", *(f"slot {f}" for f in fields),
                       "variant 0", "variant 1", "variant 2", *variants], "unexpected saved coroutine layout")

    result = {}
    for name, lines in sections.items():
        code = "\n".join(lines)
        if name == "resume" or (name == "drop" and slot == RECEIVER):
            code = adapt_frame(code, captures, name == "drop")
        blocks = {}
        bb = None
        for line in code.splitlines():
            if line.startswith("bb "):
                bb = line[3:]
                require(bb not in blocks, "duplicate MIR block")
                blocks[bb] = []
            else:
                require(bb is not None, "operation before MIR block")
                if not storage and line.startswith(("live ", "dead ")):
                    continue
                # Charon removes unused unit temporaries. Check the local
                # occurs only in this assignment before discarding it.
                unit = re.fullmatch(r"assign \(([1-9]\d*), \[\]\) \(eval \.unit \[\]\)", line)
                if not storage and unit and int(unit[1]) > arities[name] and code.count(f"({unit[1]}, [") == 1:
                    continue
                blocks[bb].append(line)
        result[name] = blocks
    return result


def parse_mir(output, task, slot):
    bodies = mir_blocks(output, task, slot, storage=False)
    return {name: observations(name, mir_paths(blocks)) for name, blocks in bodies.items()}


def compared(doc, companion, plan):
    bodies = projected_bodies(doc, companion, plan)
    return {name: observations(name, lean_paths(body)) for name, body in bodies.items()}


def tool(binary, env):
    """Use the same pinned rustc-dev installation as the checked extraction."""
    def locate(*args):
        return Path(subprocess.check_output(args, env=env, text=True, timeout=20).strip())

    rustc = locate("rustup", "which", "--toolchain", env["RUSTUP_TOOLCHAIN"], "rustc")
    sysroot = locate("rustc", "--print=sysroot")
    require(rustc == sysroot / "bin" / "rustc", "MIR probe requires the pinned nightly")
    lib = sysroot / "lib"
    libs = os.pathsep.join(map(str, [lib, locate("rustc", "--print=target-libdir")]))
    subprocess.run([rustc, "--edition=2024", "-Dwarnings", "-Zthreads=1", "-Cprefer-dynamic",
                    "-L", lib, HERE / "mir.rs", "-o", binary], cwd=binary.parent,
                   env=dict(env, LD_LIBRARY_PATH=libs), check=True, timeout=90)

    # Only the rustc-dev probe needs the compiler's dynamic libraries.
    # Keep its loader path local to the probe. Lean uses its own libraries.
    loader = "DYLD_LIBRARY_PATH" if sys.platform == "darwin" else "LD_LIBRARY_PATH"
    probe_env = {**env, loader: libs}

    def probe(source, extern=()):
        return subprocess.check_output([binary, "--sysroot", sysroot, *RUST, "-Funsafe-code", "-Zthreads=1",
                                        "-Zmir-opt-level=0", *extern, source.name], cwd=source.parent,
                                       env=probe_env, text=True, timeout=45)
    return probe


def verify(bundle, upstream, work, env):
    probe = tool(work / "mir", env)
    for case, (task_name, slot) in CASES.items():
        stage = work / case
        stage.mkdir()
        source = stage / "input.rs"
        source.write_bytes((HERE.parent / f"{case}.rs").read_bytes())
        module = stage / "kernel.mjs"
        companion = compile_task(bundle, source, module, env, upstream=upstream)
        original = read(module.with_suffix(".upstream.llbc"))
        plan = read(module.with_suffix(".async.json"))
        require(original["charon_version"] == INDEXED, "expected Charon 0.1.343")
        task, = plan["tasks"]
        require(task["name"] == task_name
                and original["translated"]["files"][0]["contents"].encode() == source.read_bytes(),
                "unexpected source snapshot")
        rust = parse_mir(probe(source), task_name, slot)
        lean = compared(original, companion, plan)
        expected = {"ctor": 1, "resume": 6, "drop": 3}
        if case != "ready":
            expected["child"] = 2
        require({k: len(v) for k, v in rust.items()} == expected == {k: len(v) for k, v in lean.items()},
                f"unexpected {case} paths")
        for name, paths in rust.items():
            for labels, trace in paths.items():
                require(lean[name].get(labels) == trace, f"different {case} {name} trace at {labels}")
        print(f"{case} matched {sum(expected.values())} structural paths for {slot}.")
        if case == "wake_once":
            detected = set()
            for label, _, doc, witness in changes(original, companion, plan):
                if compared(doc, witness, plan) != rust:
                    detected.add(label)
            # The ninth case removes a Charon StorageDead, outside this comparison.
            require(detected == {"wrongSlot", "sharedPin", "copyOwner", "noMark", "wrongWake",
                                 "earlyComplete", "noDropReturn", "wrongAnswer"}, "unexpected MIR sensitivity")
            print("Eight changed projections differed. Lean separately checks storage annotations.")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("bundle", type=Path, help="pinned Aeneas bundle")
    parser.add_argument("--upstream", type=Path, required=True, help="separate Charon 0.1.343 bundle")
    args = parser.parse_args()
    bundle = args.bundle.resolve()
    env = dict(extraction_env(bundle), RUSTUP_AUTO_INSTALL="0", PYTHONDONTWRITEBYTECODE="1")
    build(env)
    with tempfile.TemporaryDirectory() as directory:
        verify(bundle, args.upstream.resolve(), Path(directory), env)


if __name__ == "__main__":
    main()
