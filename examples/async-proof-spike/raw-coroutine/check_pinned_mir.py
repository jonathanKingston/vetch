#!/usr/bin/env python3
"""Compare direct typed rustc observations with the pinned model using core Lean."""
import argparse
from pathlib import Path
import re
import subprocess
import tempfile

from check_mir import ARITY, HERE, mir_blocks, tool
from check_async_bridge import execute, roots
from compile_async import build, compile_task
from project import Branch, nat, render
from toolchain_preflight import extraction_env, local_pins
from validate_async_llbc import CRATE, declarations, read, require
from verify_async_proof import checked_claims, digest, exports

LEAN = ["lean", "-j1", "-M1100", "-DElab.async=false", "-DwarningAsError=true"]


def function(name, blocks):
    # MIR locals without storage markers are live for the entire call.
    # Only insert invocation boundaries for those. Retain every explicit marker.
    statements = [line for block in blocks.values() for line in block]
    used = {int(n) for line in statements for n in re.findall(r"\((\d+), \[", line)}
    explicit = {int(s.split()[1]) for s in statements if s.startswith(("live ", "dead "))}
    args = set(range(1, ARITY[name] + 1))
    implicit = sorted((used | args) - explicit)
    entry = tuple("live " + nat(i) for i in implicit if i not in args)
    exit_ = tuple("dead " + nat(i) for i in reversed(implicit) if i != 0)
    seen = set()

    def visit(bb, active):
        require(bb not in active, "cyclic coroutine outside the direct comparison")
        seen.add(bb)
        *prefix, term = blocks[bb]
        prefix = tuple(prefix)
        if term == "finish":
            return prefix + exit_ + ("finish",)
        if term == "failure":
            return prefix + ("failure",)
        if term.startswith("goto "):
            return prefix + visit(term[5:], active | {bb})
        require(term.startswith("switch "), "unexpected normal terminator")
        value, choices = term[7:].split(" | ")
        labels, fallback, arms = [], None, []
        for case in choices.split():
            tag, dest = case.split(":")
            if tag == "_":
                require(fallback is None, "duplicate fallback")
                fallback = len(arms)
            else:
                labels.append((int(tag), len(arms)))
            arms.append(visit(dest, active | {bb}))
        require(len(dict(labels)) == len(labels), "duplicate MIR tag")
        return prefix + (Branch(value, tuple(labels), fallback, tuple(arms)),)

    code = entry + visit("0", set())
    require(all(b in seen or ops == ["unreachable"] for b, ops in blocks.items()),
            "unaccounted normal MIR block")
    return code


def schedule(task, model):
    """Derive every stopping point from the accepted child and actual lowered LLBC."""
    table = declarations(model)
    functions = roots(table)
    name, kind = task["name"], task["kind"]
    word, expr, saved = ("word", 0), ".input", ".input"
    for i, op in enumerate(task["ops"]):
        require(op["op"] == "wrapping_add", "direct check requires wrapping additions")
        expr = f"(.add {expr} (.lit {nat(op['operand'])}))"
        word = ("wrapping_add", word, op["operand"])
        if i < task.get("await_after", 0):
            saved = expr
    require(execute(table, functions[name], [("word", 0)]) == word, "lowered continuation differs")

    def event(suffix, code):
        result = execute(table, functions[name + "_" + suffix], [phase, code])
        require(type(result) is (int if suffix == "step" else bool), "unexpected protocol result")
        return result

    phase = 0
    effects = [".newFrame 0 .input"]
    while True:
        complete = phase == 2
        require(event("step", 2) == (2 if complete else 3) and not event("wake", 2),
                "cancellation differs")
        tag = {0: 0, 1: 3, 2: 1}[phase]
        yield effects + [f".inspect {tag}", f".destroy {tag}"]
        if complete:
            return
        following, wake = event("step", 0), event("wake", 0)
        waiting = phase == 0 and kind != "ready"
        require(following == (1 if waiting else 2) and wake == (waiting and kind == "wake_once"),
                "poll differs from accepted plan")
        effects.append(f".inspect {tag}")
        if phase == 0:
            child = f".ready {saved}" if kind == "ready" else ".once false .input"
            effects.append(f".save 0 ({child})")
        if waiting:
            effects.append(".mark true")
        if wake:
            effects.append(".wake")
        effects.extend([".publish 3", ".reply none"] if waiting else [".publish 1", f".reply (some {expr})"])
        phase = following


def changed(output, kind):
    # Alter typed instructions only after successful compilation and observation.
    # No alternate source or model is sent to the emitter.
    pattern, replacement = {
        "ready": (r"eval \.transmute \[move ", "eval .transmute [copy "),
        "pending_once": (r"(\.field \(some 3\) 0\]\) \()move ", r"\1copy "),
        "wake_once": (r"eval \.wakeByRef \[move \(\d+, \[\]\)\]", "eval .unit []"),
    }[kind]
    other, count = re.subn(pattern, replacement, output)
    require(count == 1, "missing or ambiguous direct MIR control")
    return other


def evidence(index, source, plan, model, output):
    require(digest(source) == plan["source_sha256"], "source snapshot differs")
    table = model["translated"]
    require(model["has_errors"] is False and model["charon_version"] == local_pins()["charon_version"]
            and table["crate_name"] == CRATE and table["preset"] == "Aeneas"
            and table["runtime_checks"]["overflow_checks"] is True
            and exports(plan) == set(roots(declarations(model))), "unexpected pinned model")
    task, = plan["tasks"]
    require(task["kind"] in ("ready", "pending_once", "wake_once"), "expected a unary await")
    ready = task["kind"] == "ready"

    def program(text):
        blocks = mir_blocks(text, task["name"], "std::future::Ready" if ready else None, storage=True)
        require(set(blocks) == (set(ARITY) - {"child"} if ready else set(ARITY)), "unexpected MIR bodies")
        return render({name: function(name, body) for name, body in blocks.items()})

    logs = list(schedule(task, model))
    claims = [f"trace program {n} = some [{', '.join(log)}]" for n, log in enumerate(logs)]
    claims.append(f"trace program {len(claims)} = none")
    if task["kind"] == "wake_once":
        muted = [op for op in logs[1] if op != ".wake"]
        claims.append(f"trace Changed.program 1 = some [{', '.join(muted)}]")
    else:
        claims.append("trace Changed.program 1 = none")
    theorem = " ∧\n    ".join(claims)
    return f"""
namespace Case{index}
{program(output)}
namespace Changed
{program(changed(output, task["kind"]))}
end Changed
theorem agrees : {theorem} := by decide +kernel
#print axioms agrees
end Case{index}
"""


def verify(bundle, work, env, inputs):
    require(inputs, "empty direct MIR batch")
    probe = tool(work / "mir", env)
    script = ["import Raw\nopen Raw\nset_option maxHeartbeats 20000000\n"
              "set_option maxRecDepth 100000\nnamespace AsyncProtocol\n"]
    claims = []
    for i, item in enumerate(inputs):
        stage = work / str(i)
        stage.mkdir()
        source = stage / "input.rs"
        source.write_bytes(item.read_bytes())
        module = stage / "kernel.mjs"
        compile_task(bundle, source, module, env)
        plan, model = read(module.with_suffix(".async.json")), read(module.with_suffix(".llbc"))
        script.append(evidence(i, source, plan, model, probe(source)))
        claims.append(f"Case{i}.agrees")
    path = work / "PinnedMIR.lean"
    path.write_text("".join(script) + "\nend AsyncProtocol\n")
    lean = dict(env, LEAN_PATH=str(work), LEAN_NUM_THREADS="1", ELAN_TOOLCHAIN=local_pins()["lean"])
    subprocess.run([*LEAN, f"--root={HERE}", "-o", work / "Raw.olean", HERE / "Raw.lean"],
                   cwd=work, env=lean, check=True)
    result = subprocess.run([*LEAN, path], cwd=work, env=lean, capture_output=True, text=True)
    require(checked_claims(result, claims), "missing direct MIR check\n" + result.stdout + result.stderr)
    print(result.stdout, end="")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("bundle", type=Path, help="pinned Aeneas bundle")
    parser.add_argument("--source", type=Path, action="append", help="check a single-task unary file (repeatable)")
    args = parser.parse_args()
    bundle = args.bundle.resolve()
    env = dict(extraction_env(bundle), RUSTUP_AUTO_INSTALL="0", PYTHONDONTWRITEBYTECODE="1")
    build(env)
    inputs = args.source or [HERE.parent / f"{case}.rs" for case in ("ready", "pending", "wake_once")]
    with tempfile.TemporaryDirectory() as directory:
        verify(bundle, Path(directory), env, inputs)


if __name__ == "__main__":
    main()
