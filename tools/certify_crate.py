"""Certify the exported functions of a compiled crate with the Lean translation-validation checker.

usage: certify_crate.py [--require] ROOT AENEAS_BUNDLE CRATE.llbc BINDINGS.json OUTPUT.mjs

Run by `tools/compile_crate.sh --certify` after it has written OUTPUT.mjs with
the default emitter, inside `lake env` of the bundle's Lean backend so the
Aeneas library is on LEAN_PATH.

For every Rust function named in BINDINGS.json "exports" it

1. extracts the Aeneas model of the crate (from the same LLBC),
2. exports the function's tree with proof/ExportAeneasScalar.lean,
3. emits it with the compact-control emitter's Aeneas route,
4. runs the checker (proof/ValidateAeneasJsMain.lean) and checks the
   certificate it writes with Lean's kernel.

A function whose certificate passes the kernel is *certified*: OUTPUT.mjs then
re-exports it from its certified module in OUTPUT.certified/. Every other
function stays the default emitter's code, moved to OUTPUT.unverified.mjs, and
is reported as *unverified* with the step that refused it. A report goes to
OUTPUT.certified/report.json.

Without --require, unverified functions are warnings and the exit status is 0.
With --require, any unverified function fails the compile (exit status 1).
"""
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys

# The checker's Lean modules, compiled once into ROOT/target/certify-lean.
ROOTS = ["ExportAeneasScalar", "JsCoreParse", "AeneasJsCoreCheck",
         # imported by the source certificates ExportAeneasScalar writes
         "AeneasEncoding", "AeneasFunctionalLoops", "AeneasPrivateDecoders", "AeneasVectorAppend"]
IMPORT = re.compile(r"^(?:public )?import (\S+)", re.M)
MODEL = "CrateModel"


def run(cmd, env=None, check=True):
    result = subprocess.run([str(c) for c in cmd], env=env, capture_output=True, text=True)
    if check and result.returncode != 0:
        raise SystemExit(f"{Path(str(cmd[0])).name} failed\n{result.stdout[-2000:]}\n{result.stderr[-2000:]}")
    return result


def checker_modules(proof):
    """The proof/ modules the checker needs, dependencies first."""
    order = []

    def visit(module):
        path = proof / f"{module}.lean"
        if module in order or not path.exists():
            return
        for imported in IMPORT.findall(path.read_text()):
            visit(imported)
        order.append(module)

    for module in ROOTS:
        visit(module)
    return order


def build_checker(root, cache, env):
    """Compiles the checker's modules into cache, skipping any whose olean is newer than its sources."""
    cache.mkdir(parents=True, exist_ok=True)
    newest = 0.0
    for module in checker_modules(root / "proof"):
        source = root / "proof" / f"{module}.lean"
        olean = cache / f"{module}.olean"
        newest = max(newest, source.stat().st_mtime)
        if olean.exists() and olean.stat().st_mtime >= newest:
            continue
        print(f"certify: compiling the checker ({module})", file=sys.stderr, flush=True)
        run(["lean", "-DwarningAsError=true", f"--root={root / 'proof'}", "-o", olean, source], env)
        newest = olean.stat().st_mtime


def identifier(name):
    """A Lean identifier for a Rust path such as `Score::apply`."""
    return re.sub(r"\W", "_", name)


def first_line(text):
    lines = [line.strip() for line in text.splitlines() if line.strip()]
    errors = [line for line in lines if "error" in line.lower()]
    return (errors or lines or ["no output"])[0][:300]


def certify(root, bundle, llbc, exports, work, emitter, env):
    """Returns {rust name: (certified?, detail)}."""
    results = {}
    run([bundle / "aeneas", "-backend", "lean", llbc, "-dest", work, "-namespace", MODEL], env)
    run(["lean", "-DwarningAsError=true", f"--root={work}", "-o", work / f"{MODEL}.olean", work / f"{MODEL}.lean"], env)
    requests = []
    for rust, _ in exports:
        fn = identifier(rust)
        requests.append([MODEL, f"{MODEL}.{rust.replace('::', '.')}", str(work / f"{fn}.json"),
                         str(work / f"{fn}Artifact.lean"), f"{fn}.json", "--closed-calls"])
    (work / "requests.json").write_text(json.dumps(requests))
    run(["lean", "--run", root / "proof/RunAeneasScalar.lean", "--batch", MODEL, work / "requests.json",
         work / "exported.json"], env)
    exported = json.loads((work / "exported.json").read_text())
    for (rust, js), outcome in zip(exports, exported):
        fn = identifier(rust)
        if outcome["exit_code"] != 0:
            results[rust] = (False, f"the Aeneas model is outside the checked subset: {first_line(outcome['error'])}")
            continue
        artifact = run(["lean", "-j1", "-M8192", "-DElab.async=false", "-DwarningAsError=true", f"--root={work}",
                        "-o", work / f"{fn}Artifact.olean", work / f"{fn}Artifact.lean"], env, check=False)
        if artifact.returncode != 0:
            results[rust] = (False, f"the source certificate failed: {first_line(artifact.stdout + artifact.stderr)}")
            continue
        manifest = work / f"{fn}.manifest.json"
        manifest.write_text(json.dumps({"roots": [f"{MODEL}.{rust.replace('::', '.')}"],
                                        "exports": [{"name": js, "function": 0}],
                                        "boundary": "checked_rust_scalars"}))
        module = work / f"{fn}.mjs"
        emitted = run([emitter, "aeneas", work / f"{fn}.json", manifest, module], check=False)
        if emitted.returncode != 0:
            results[rust] = (False, f"the compact-control emitter refused it: {first_line(emitted.stderr)}")
            continue
        certificate = work / f"G{fn}.lean"
        driver = run(["lean", "-DwarningAsError=true", "--run", root / "proof/ValidateAeneasJsMain.lean", f"G{fn}",
                      certificate, f"{fn}Artifact", work / f"{fn}Artifact.lean", work / f"{fn}.json", manifest,
                      module.name, module.name, module, module.name], env, check=False)
        if driver.returncode != 0 or f"certified: 1 ({js})" not in driver.stdout:
            reason = re.search(r"not certified: (.*)", driver.stdout)
            detail = reason.group(1) if reason else first_line(driver.stdout + driver.stderr)
            results[rust] = (False, f"the checker could not read it: {detail}")
            continue
        kernel = run(["lean", "-j1", "-M8192", "-DElab.async=false", "-DwarningAsError=true", f"--root={work}",
                      certificate], env, check=False)
        if kernel.returncode != 0:
            results[rust] = (False, f"Lean's kernel refused the certificate: {first_line(kernel.stdout + kernel.stderr)}")
            continue
        results[rust] = (True, f"{certificate.name} checked by Lean's kernel")
    return results


def main():
    args = sys.argv[1:]
    require = args[:1] == ["--require"]
    if require:
        args = args[1:]
    if len(args) != 5:
        raise SystemExit(__doc__)
    root, bundle, llbc, bindings, output = map(lambda p: Path(p).resolve(), args)
    exports = list(json.loads(bindings.read_text()).get("exports", {}).items())
    certified_dir = output.with_suffix(".certified")
    unverified = output.with_name(output.stem + ".unverified.mjs")
    work = certified_dir / "work"
    shutil.rmtree(certified_dir, ignore_errors=True)
    work.mkdir(parents=True)
    env = dict(os.environ, LEAN_PATH=os.pathsep.join(
        [str(work), str(root / "target/certify-lean"), os.environ.get("LEAN_PATH", "")]))
    shutil.copyfile(llbc, work / f"{MODEL}.llbc")
    build_checker(root, root / "target/certify-lean", env)
    emitter = root / "target/compact-scanner/debug/scalar-unit-emit"
    results = certify(root, bundle, work / f"{MODEL}.llbc", exports, work, emitter, env)

    js_names = dict(exports)
    certified = [rust for rust, _ in exports if results[rust][0]]
    for rust in certified:
        fn = identifier(rust)
        shutil.copyfile(work / f"{fn}.mjs", certified_dir / f"{js_names[rust]}.mjs")
        shutil.copyfile(work / f"G{fn}.lean", certified_dir / f"{js_names[rust]}.certificate.lean")
    if certified:
        # OUTPUT.mjs becomes a facade: certified exports from their checked modules, the rest unchanged.
        shutil.move(output, unverified)
        lines = ["// Generated by tools/certify_crate.py. See " + certified_dir.name + "/report.json."]
        for rust, js in exports:
            source = f"./{certified_dir.name}/{js}.mjs" if results[rust][0] else f"./{unverified.name}"
            lines.append(f'export {{ {js} }} from "{source}";')
        output.write_text("\n".join(lines) + "\n")
    report = {"certified": [{"rust": r, "export": js_names[r], "detail": results[r][1]} for r in certified],
              "unverified": [{"rust": r, "export": js, "reason": results[r][1]}
                             for r, js in exports if not results[r][0]]}
    (certified_dir / "report.json").write_text(json.dumps(report, indent=2) + "\n")

    for rust, js in exports:
        ok, detail = results[rust]
        print(f"certify: {js} ({rust}): {'certified' if ok else 'UNVERIFIED'}, {detail}")
    print(f"certify: {len(certified)} of {len(exports)} exports certified; report in {certified_dir / 'report.json'}")
    if len(certified) < len(exports):
        if require:
            print("certify: error: --certify=require and some exports are unverified", file=sys.stderr)
            return 1
        print("certify: warning: unverified exports use the default emitter's code, which has no certificate",
              file=sys.stderr)
    return 0


if __name__ == "__main__":
    sys.exit(main())
