#!/usr/bin/env python3
"""Conditional polling experiments. No compiler or certificate imports this script."""
import argparse
from copy import deepcopy
from difflib import unified_diff
from hashlib import sha256
import json
import os
from pathlib import Path
from shutil import copyfile
import subprocess
import sys

import poll_path
import suspension

HERE = Path(__file__).resolve().parent
# The complete x86_64-unknown-linux-gnu input and output, including layout,
# cleanup and statement identities. No source or LLBC is accepted via the CLI.
CASES = {
    "noawait": ("add", "082f96c93da7be913c7042a1d4466230efdcff8f664ff12a5e142433b4c8f960"),
    "ready": ("awaiting", "67f20f28b9db3c1806f2d00aae2bdc6e643f9760993460b739da5d4b5b98b315"),
}
SUBJECTS = {**CASES,
    "pending": ("with_pending", "f0751440197e139325373406dd92961f9807e5e593d821b797d1177096022a8d"),
}
LLBC = {
    "0.1.341": {
        "noawait": ("e52037584a8f78e7e8e574798665f5cedddcdf2e514381ab318db993b9095432",
                    "53c47c93c3f0e550d5a62a3833e43450c5dfe95cde63067bb7de3572ba1fd5d7"),
        "ready": ("1030ef0cb983ab684f0daeeed72287e949ce56b880ee22d6a3acc1d05d5deb92",
                  "d4a025cc1aeb47af0f87f5d05437c192bb2f2dc5a7c4408b1c955d859988ec18"),
    },
    "0.1.343": {
        "pending": ("21b5fb50986c1dbbd0be1bdfc1b5f67abe5c898eb1377f7f4e87abbf73b349a0",
                    "74c283735d13192b557b4bf541bcb8bec6d6d9f1ac353fe9aa2ad52b054abf7f"),
        "noawait": ("ec0a61fd8a5945700c8e2c62f2bd336a1750230e9ddb4d38f268c5a562515c92",
                    "9b586555b2dddc2eb15fdbeb22fadf2518ec24c3d5f9ecc3d5891d506751c48a"),
        "ready": ("522549947d98beeb54de7665e197ae09d536d75b212d5058de3b234f9307ed15",
                  "43d2ae6237aa5b1b51b484c6edc91d17dc0a7a7dafbdeeec2c48bccec650f8fc"),
    },
}
# Each triple fixes Charon, its compiler driver and the paired Aeneas.
BUNDLES = {
    ("981750778910fb06c2e28a4514403944b0a25ff58773866181dc068f3e3c546b",
     "58804d71478bac56f8a8a1b1313998a14470bbd2fa824b0e04916e58944af62d",
     "c01a9e63597b8a6bbcacfd1c5b1a2f4750cce87bcce9b3eca206bc76f37ce5f2"):
        ("0.1.341", "f981ec142c425fd41aa6b1087112af0cb55c9409", "nightly-2026.12.14-b89ab1e"),
    ("1eda60cf6e35188a06f00d26e2b615cfa3a85cb4999d5d926011186a20105ac7",
     "dbc9425a21a4eafddcb737a30ed2718c18f738468e39cee0a2863cd9ab6b456c",
     "3cf2e22d6c8a8c596505ad5587c7f42dec2a457fd028cf350141f749cb6baad3"):
        ("0.1.343", "bea3fcc27f625ee05ffe2a1acd1d761e8d2f32b9", "nightly-2026.12.28-f06cd91"),
}
RUST = ["--edition=2024", "-Funsafe-code", "-Coverflow-checks=on"]
FOUNDATIONS = "depends on axioms: [propext, Classical.choice, Quot.sound]"


def require(condition, message):
    if not condition:
        raise ValueError(message)


def run(folder, label, *command, status=0, timeout=90, **extra):
    env = dict(os.environ, RUSTUP_TOOLCHAIN="nightly-2026-11-25", RUSTUP_AUTO_INSTALL="0",
               ELAN_TOOLCHAIN="leanprover/lean4:v4.38.0-rc2", **extra)
    result = subprocess.run(command, cwd=folder, env=env, text=True, timeout=timeout,
                            stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
    log = folder / (label + ".log")
    log.write_text(result.stdout)
    require(result.returncode == status, f"{label} exited {result.returncode}, see {log}")
    return result.stdout


def extract(folder, upstream, case):
    name, source = SUBJECTS[case]
    original = (HERE.parent / f"{case}.rs").read_bytes()
    require(sha256(original).hexdigest() == source, "unexpected source revision")
    (folder / "original.rs").write_bytes(original)
    if case == "pending":
        for file in ("subject.rs", "observe.rs", "oracle.rs"):
            copyfile(HERE / "pending" / file, folder / file)
    else:
        (folder / "subject.rs").write_text(
            "mod original;\npub fn drive(x:u32)->core::task::Poll<u32>{\n"
            f" let pinned=core::pin::pin!(original::{name}(x));\n"
            " pinned.poll(&mut core::task::Context::from_waker(core::task::Waker::noop()))\n}\n")
        (folder / "observe.rs").write_text(
            "pub fn observe(x:u32)->core::task::Poll<u32>{subject::drive(x)}\n")
        (folder / "oracle.rs").write_text("""fn main() {
    for lo in 0..=u16::MAX as u32 {
        for x in [lo, u32::MAX - lo, lo * 0x10001] {
            assert_eq!(subject::drive(x), core::task::Poll::Ready(x.wrapping_add(1)));
        }
    }
}
""")
    run(folder, "native", "rustc", *RUST, "--crate-type=lib", "-Copt-level=3",
        "-Zmir-strip-debuginfo=all-locals", "-Zinline-mir=yes", "-Zinline-mir-threshold=1000",
        "-Zinline-mir-hint-threshold=1000", "-Zalways-encode-mir", "subject.rs", "--emit=mir,llvm-ir,link")
    flags = ["--include=subject", "--include=core::pin::Pin", "--include=core::pin::PinMacroHelper"]
    if case == "ready":
        flags.extend(["--include=core::future::ready::Ready", "--include=core::pin::helper::PinHelper"])
    if case == "pending":
        # The optimized driver has both child polls inlined. Omit only the
        # standalone poll bodies. The real destructor remains reachable.
        flags.extend(["--include=core::pin::helper::PinHelper", "--opaque=subject::original::_::poll",
                      "--opaque=subject::original::with_pending::_::poll"])
    charon = [upstream / "charon", "rustc", "--preset=aeneas", "--mir=optimized",
              "--sysroot=default", "--no-dedup-serialized-ast", *flags, "--collect-instantiated-layouts"]
    observe = ["--", *RUST, "--crate-type=lib", "--extern", "subject=libsubject.rlib", "observe.rs"]
    run(folder, "extract", *charon, "--dest-file=Raw.llbc", *observe)
    if case == "pending":
        # Independent layout evidence only. Aeneas cannot translate this union.
        run(folder, "wrappers", *charon, "--include=core::mem::maybe_uninit::MaybeUninit",
            "--include=core::mem::manually_drop::ManuallyDrop", "--dest-file=Wrappers.llbc", *observe)
    run(folder, "oracle", "rustc", *RUST, "--extern", "subject=libsubject.rlib", "oracle.rs")
    run(folder, "compare", "./oracle")
    return (folder / "Raw.llbc").read_bytes()


def statements(node):
    if isinstance(node, dict):
        if node.keys() == {"id", "kind", "span", "comments_before"}:
            yield node["id"], node
        node = node.values()
    elif not isinstance(node, list):
        return
    for child in node:
        yield from statements(child)


def derive(case, raw, version):
    """Rewrite only the reviewed inputs. Frame.lean models the successful paths."""
    before, after = LLBC[version][case]
    require(sha256(raw).hexdigest() == before, "unreviewed first-poll LLBC")
    doc = json.loads(raw)
    require(doc["charon_version"] == version and doc["has_errors"] is False, "partial extraction")
    if case == "pending":
        sys.path.insert(0, str(HERE.parents[2] / "tools"))
        from pending.controls import check_selector
        from pending.slots import rewrite
        flag = rewrite(doc)
        model = json.dumps(doc, separators=(",", ":")).encode()
        require(sha256(model).hexdigest() == after, "unexpected pending derivative")
        check_selector(raw, model, statements)
        # The changed child never records its first poll. It must still
        # return Pending on the second call for every input.
        require(flag == {"Bool": True}, "missing child flag update")
        flag["Bool"] = False
        return model, json.dumps(doc, separators=(",", ":")).encode()

    driver = doc["translated"]["fun_decls"][22]
    if version == "0.1.343":
        driver = driver["Ok"]
    body = driver["body"]["Structured"]["body"]
    nodes = dict(statements(body))
    ready = case == "ready"
    init, tag, add = (16, 70, 67) if ready else (13, 35, 32)
    # This rustc layout stores x at byte zero and the tag at byte 4 or 12.
    # Preserve x when retagging the frame. Aeneas otherwise reads bottom.
    dest, state = nodes[tag]["kind"]["SetDiscriminant"]
    value = deepcopy(nodes[init]["kind"]["Assign"][1])
    value["Aggregate"][0]["Adt"][1] = state
    nodes[tag]["kind"] = {"Assign": [dest, value]}
    if ready:
        # Keep the initialized Ready<u32> in _6 for the sole Option::take.
        # Elide the store into Suspend0 and the PinHelper projection chain.
        # This relies on immediate completion and absence of observable identity.
        cell = nodes[27]["kind"]["Assign"][0]
        borrow = deepcopy(nodes[44]["kind"]["Assign"][1])
        borrow["Ref"]["place"] = cell
        nodes[53]["kind"]["Assign"][1] = borrow
        top = body["statements"]
        fresh = top[12]["kind"]["Switch"]["branches"][0]["statements"]
        require(fresh.pop()["id"] == 29, "unexpected child store")
        body["statements"] = [s for s in top if s["id"] not in (44, 45, 50, 51)]
    model = json.dumps(doc, separators=(",", ":")).encode()
    require(sha256(model).hexdigest() == after, "unexpected first-poll derivative")
    # A separate control changes just the arithmetic after deriving the model.
    op = nodes[add]["kind"]["Assign"][1]["BinaryOp"]
    require(op[0] == {"Add": "Wrap"}, "expected addition")
    op[0] = {"Sub": "Wrap"}
    return model, json.dumps(doc, separators=(",", ":")).encode()


def verify(folder, libraries, changed, case):
    # Only the template filenames change. The axiom check below requires that
    # the generated driver and its claims are independent of those placeholders.
    lean = ["lean", "-j1", "-DwarningAsError=true", f"--root={folder}"]
    path = {"LEAN_PATH": str(folder) + os.pathsep + libraries}
    for part in ("TypesExternal", "Types", "FunsExternal", "Funs"):
        base = f"Model/{part}"
        if part.endswith("External"):
            (folder / (base + "_Template.lean")).rename(folder / (base + ".lean"))
        if changed and part != "Funs":
            # Only a changed driver can reuse modules from its own positive
            # build. Check every dependency in order and always rebuild Funs.
            positive = folder.parent / "positive"
            require((folder / (base + ".lean")).read_bytes() == (positive / (base + ".lean")).read_bytes(),
                    f"control also changed {base}")
            for suffix in (".olean", ".olean.private", ".olean.server", ".ir", ".ir.sig"):
                copyfile(positive / (base + suffix), folder / (base + suffix))
            continue
        require(not run(folder, part, *lean, "-o", base + ".olean", base + ".lean", **path),
                f"unexpected Lean output compiling {base}")

    if case == "pending":
        proof = "Unmarked" if changed else "Suspend"
        copyfile(HERE / "pending" / (proof + ".lean"), folder / (proof + ".lean"))
        prove(folder, libraries, proof)
        return

    for proof in (["Subtracted", "Observed"] if changed else ["Observed"]):
        source = proof + ".lean"
        copyfile(HERE / source, folder / source)
        rejection = changed and proof == "Observed"
        save = [] if changed else ["-o", "Observed.olean"]
        output = run(folder, proof, *lean, *save, source, status=int(rejection), **path)
        if rejection:
            # A parser error, missing import or arbitrary Lean failure would be inconclusive.
            lines = (folder / source).read_text().splitlines()
            site, = [i for i, line in enumerate(lines, 1) if line.startswith("  exact bind_ok")]
            require(output.count("error:") == 1 and f"{source}:{site}:2: error: Type mismatch" in output
                    and "observe.subject.drive x = Result.ok (observe.core.task.poll.Poll.Ready (nextWord x))" in output,
                    "unexpected failure for the changed driver")
            continue
        free = []
        if changed:
            names = ["Changed.subtracts", "Changed.at_zero", "Changed.differs"]
        else:
            free = ["Verification.nextWord", "Verification.nextWord_value", "Verification.wrapping_add_one"]
            names = ["observe.subject.drive", "observe.observe", "Verification.driver_correct",
                     "Verification.observer_correct", "Verification.first_poll", "Verification.max_wraps"]
        expected = [f"'{name}' does not depend on any axioms" for name in free]
        expected.extend(f"'{name}' {FOUNDATIONS}" for name in names)
        require(output.splitlines() == expected, f"unexpected axioms in {source}, see {folder}")


SHARED = {"exact_file": "does not depend on any axioms",
          **dict.fromkeys(("parses", "plus_one", "shared_result"), FOUNDATIONS)}
CLAIMS = {
    "Suspend": {"Verification.nextWord": "does not depend on any axioms",
                **dict.fromkeys(("observe.subject.drive", "observe.observe", "Verification.driver_correct",
                                 "Verification.observer_correct", "Verification.both_polls"), FOUNDATIONS),
                "saved_child": "depends on axioms: [propext]"},
    "Unmarked": {"unmarked": "depends on axioms: [propext, Quot.sound]", "never_ready": FOUNDATIONS},
    "Frame": {"preserve_capture": "depends on axioms: [propext, Quot.sound]",
              "consume_locally": "depends on axioms: [propext]"},
    "Projected": dict.fromkeys(("original", "derived", "reduce_poll"), FOUNDATIONS),
    "Shared": {**SHARED, "polls": FOUNDATIONS},
    "PendingShared": {**SHARED, "reject_edits": FOUNDATIONS, "controls": FOUNDATIONS, "polls": FOUNDATIONS},
}


def prove(folder, libraries, module):
    shared = module.endswith("Shared")
    memory = "-M4096" if shared else "-M2500"
    extra = [] if shared or module == "Unmarked" else ["-o", module + ".olean"]
    output = run(folder, module, "lean", "-j1", memory, "-DElab.async=false", "-DwarningAsError=true",
                 f"--root={folder}", *extra, folder / (module + ".lean"), timeout=300,
                 LEAN_PATH=str(folder) + os.pathsep + libraries)
    expected = []
    for name, deps in CLAIMS[module].items():
        qualified = name if "." in name else "FirstPoll." + name
        expected.append(f"'{qualified}' {deps}")
    require(output.splitlines() == expected, f"unexpected axioms in {module}, see {folder}")


def check(folder, upstream, case, version, libraries):
    folder.mkdir()
    raw = extract(folder, upstream, case)
    model, changed = derive(case, raw, version)
    if case == "pending":
        from pending.slots import check_wrappers
        witness = (folder / "Wrappers.llbc").read_bytes()
        require(sha256(witness).hexdigest() == "ee1997119936612d244adf35326b88e613b01051d8daa87e8cf2de3e7e907bdf",
                "unreviewed wrapper evidence")
        check_wrappers(raw, json.loads(witness))
    aeneas = [upstream / "aeneas", "-backend", "lean", "-checks", "-eval-drops",
              "-no-progress-bar", "-sequential", "-print-error-emitters", "-split-files", "-warnings-as-errors"]
    (folder / "raw").mkdir()
    failure = run(folder, "blocked", *aeneas, "-dest", "raw", "Raw.llbc", status=2)
    diagnostic = "The value to move contains bottom" if case == "noawait" else "InterpPaths.ml, line 172"
    require(diagnostic in failure and "Could not translate the body of function 'subject::drive" in failure,
            "unexpected raw Aeneas diagnostic")

    for label, content in (("positive", model), ("changed", changed)):
        work = folder / label
        (work / "Model").mkdir(parents=True)
        (work / "Model.llbc").write_bytes(content)
        run(work, "translate", *aeneas, "-dest", "Model", "Model.llbc")
        if label == "positive":
            before = run(folder, "input", upstream / "charon", "pretty-print", "Raw.llbc")
            after = run(work, "derived", upstream / "charon", "pretty-print", "Model.llbc")
            (folder / "changes.diff").write_text("".join(unified_diff(
                before.splitlines(True), after.splitlines(True), "raw", "derived")))
            positive = (work / "Model/Funs.lean").read_bytes()
        elif case == "pending":
            require(positive != (work / "Model/Funs.lean").read_bytes(), "flag update had no effect")
        else:
            old, new = b"Std.U32.wrapping_add x 1#u32", b"Std.U32.wrapping_sub x 1#u32"
            require(positive.count(old) == 1 and (work / "Model/Funs.lean").read_bytes() == positive.replace(old, new),
                    "the generated driver did not follow the arithmetic change")
        verify(work, libraries, label == "changed", case)
    work = folder / "positive"
    if case == "pending":
        suspension.generate(before, after, work / "Projected.lean")
    else:
        poll_path.generate(case, raw, before, after, work)
    prove(work, libraries, "Projected")
    count = 786432 if case == "pending" else 196608
    print(f"{case}: {count} native calls, expected raw rejection, projected path, all-u32 proof and control passed",
          flush=True)


def verify_shared(root, case, bundle, compiler, env):
    folder = root / case
    work = folder / "positive"
    entry, digest = SUBJECTS[case]
    module = work / "kernel.mjs"
    compiler.compile_task(bundle, folder / "original.rs", module, env)
    manifest = json.loads(module.with_suffix(".async.json").read_bytes())
    require(manifest["source_sha256"] == digest and [task["name"] for task in manifest["tasks"]] == [entry],
            "shared compilation did not use the reviewed source and task")
    code = module.read_bytes()
    (work / "entry").write_text(entry)
    proof, fragment = (("PendingShared", "pending/Calls.lean") if case == "pending"
                       else ("Shared", "ReadyCalls.lean"))
    (work / (proof + ".lean")).write_text((HERE / "Shared.lean").read_text() + (HERE / fragment).read_text())
    prove(work, str(root) + os.pathsep + env["LEAN_PATH"], proof)
    require(code == module.read_bytes() and (work / "entry").read_text() == entry,
            "shared module or export changed during verification")
    print(f"{case}: checked exact shared step, wake and value for every u32 ({sha256(code).hexdigest()})")


def check_shared(root, bundle, cases=CASES):
    repo = HERE.parents[2]
    sys.path.insert(0, str(repo / "tools"))
    import compile_async
    import certify_crate
    from toolchain_preflight import extraction_env

    env = dict(extraction_env(bundle, aeneas=True), LEAN_NUM_THREADS="1")
    env.pop("LEAN_PATH", None)
    compile_async.build(env)
    with certify_crate.checker_environment(repo, bundle, env) as ready:
        for name in cases:
            verify_shared(root, name, bundle, compile_async, ready)


def main():
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("pinned", type=Path, help="project bundle with built Lean libraries")
    cli.add_argument("upstream", type=Path, help="isolated December 14 or 21 Linux x86_64 bundle")
    cli.add_argument("output", type=Path, help="fresh output directory")
    cli.add_argument("--shared", action="store_true", help="also compile and prove exact shared exports")
    cli.add_argument("--pending", action="store_true",
                     help="check only the two-poll driver (December 21 bundle)")
    args = cli.parse_args()
    root, upstream = args.output.resolve(), args.upstream.resolve()
    hashes = tuple(sha256((upstream / name).read_bytes()).hexdigest()
                   for name in ("charon", "charon-driver", "aeneas"))
    require(hashes in BUNDLES, "unexpected Charon and Aeneas bundle")
    version, revision, release = BUNDLES[hashes]
    require(not args.pending or version == "0.1.343", "pending requires the December 21 bundle")
    root.mkdir(parents=True)
    require(run(root, "charon", upstream / "charon", "version").strip() == f"{version} ({revision})",
            "unexpected Charon revision")
    require(run(root, "aeneas", upstream / "aeneas", "-version").strip() == f"aeneas {release}",
            "unexpected Aeneas release")
    require(run(root, "rustc", "rustc", "--version").strip() == "rustc 1.102.0-nightly (739adecd4 2026-11-24)",
            "unexpected Rust compiler")
    project = args.pinned.resolve() / "backends/lean"
    require((project / "lean-toolchain").read_text().strip() == "leanprover/lean4:v4.38.0-rc2", "wrong Lean pin")
    libraries = run(root, "libraries", "lake", "--dir", project, "--keep-toolchain", "env", "printenv",
                    "LEAN_PATH", LEAN_PATH="").strip()
    cases = ("pending",) if args.pending else CASES
    if not args.pending:
        copyfile(HERE / "Frame.lean", root / "Frame.lean")
        prove(root, libraries, "Frame")
    for name in cases:
        check(root / name, upstream, name, version, str(root) + os.pathsep + libraries)
    if args.shared:
        check_shared(root, args.pinned.resolve(), cases)


if __name__ == "__main__":
    main()
