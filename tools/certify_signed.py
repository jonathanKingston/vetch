"""Direct all-input certificates for signed words in the compact shared backend."""

import json
import os

GROUPS = {"SignedBitwise", "SignedCasts"}
EDITS = {
    "and_i32": (" & ", " | "),
    "or_i32": (" | ", " & "),
    "xor_i32": (" ^ ", " | "),
    "equal_i32": (" === ", " !== "),
    "i32_to_u32": (" >>> 0;", " >>> 1;"),
    "u32_to_i32": (" | 0;", " | 1;"),
}
AXIOMS = "depends on axioms: [propext, Classical.choice, Quot.sound]"


def edit(fn, text):
    old, new = EDITS[fn]
    if text.count(old) != 1:
        raise AssertionError(f"{fn}: expected one signed operation to edit")
    return text.replace(old, new)


def check_reports(result, expected, label):
    if result.returncode or result.stderr or result.stdout.splitlines() != expected:
        raise AssertionError(f"{label}: unexpected Lean output\n{result.stdout}{result.stderr}")


def certificate(source, exports, preflight):
    def read(stem):
        return (source / f"{stem}.lean.in").read_text()

    pieces = [read("Checked"), *map(read, exports)]
    if preflight:
        pieces += [f"def selected : List Spec := [{', '.join(exports)}]\n", read("Preflight")]
        return "\n".join(pieces), exports

    # For every independently parsed edit, prove that the symbolic check rejects
    # it and that its result differs from the fresh Aeneas model at the witness.
    pieces.insert(0, "import Lean\nimport JsCore.Reflect\nimport JsCoreDecide")
    pieces.append(read("Quote"))
    reports = []

    def bind(module, filename):
        pieces.append(read("Parsed").replace("@module@", module).replace("@filename@", filename))
        reports.append(f"{module}.parsed")

    bind("Actual", "actual.mjs")
    for fn in exports:
        bind("Wrong_" + fn, f"{fn}.mjs")
        pieces.append(f"""theorem accepts_{fn} : {fn}.accepts Actual.program = true := by decide_closed_kernel
theorem checked_{fn} : {fn}_agreement Actual.program :=
  {fn}_agrees Actual.program accepts_{fn}
theorem guards_{fn} : {fn}.Guarded Actual.program :=
  Spec.guarded accepts_{fn} (by decide)
theorem refused_{fn} : {fn}.refutes Actual.program Wrong_{fn}.program = true := by
  decide_closed_kernel
#print axioms checked_{fn}
#print axioms guards_{fn}
#print axioms refused_{fn}
""")
        reports += [f"checked_{fn}", f"guards_{fn}", f"refused_{fn}"]
    pieces.append("end SignedCheck\n")
    return "\n".join(pieces), [f"'SignedCheck.{item}' {AXIOMS}" for item in reports]


def check(root, bundle, out, emitter, rust_env, fixture, run, kernel, *, preflight):
    name, source, crate, namespace, exports = fixture
    out = out.resolve()
    out.mkdir(parents=True)
    proofs = root / "tools/signed_words"
    llbc, js, bindings = out / "SignedSource.llbc", out / "actual.mjs", out / "bindings.json"
    run([bundle / "charon", "rustc", "--preset=aeneas", "--sysroot=default", "--no-dedup-serialized-ast",
         *(f"--start-from=crate::{fn}" for fn in exports), f"--dest-file={llbc}", "--",
         f"--crate-name={crate}", "--crate-type=lib", "--edition=2024", "-C", "overflow-checks=on",
         root / source], rust_env)
    if json.loads(llbc.read_bytes())["has_errors"] is not False:
        raise AssertionError(f"{name}: incomplete signed LLBC")
    bindings.write_text(json.dumps({"exports": {fn: fn for fn in exports}, "imports": {}}))
    run([emitter, llbc, js, bindings])
    native = out / "native"
    run(["rustc", "--edition=2024", "-C", "overflow-checks=on", root / f"tools/{crate}_native.rs",
         "-o", native], rust_env)
    run(["node", proofs / "native.mjs", native, js, *exports])
    run([bundle / "aeneas", "-backend", "lean", "-dest", out, "-namespace", namespace, llbc], rust_env)
    env = dict(os.environ, LEAN_PATH=str(out) + os.pathsep + os.environ.get("LEAN_PATH", ""))
    model = out / "SignedSource.lean"
    check_reports(kernel(env, out, model, module=model.with_suffix(".olean")), [], name)
    text, changes = js.read_text(), []
    for fn in exports:
        path = out / f"{fn}.mjs"
        path.write_text(edit(fn, text))
        changes.append(path)
    proof = out / "SignedCheck.lean"
    contents, expected = certificate(proofs, exports, preflight)
    proof.write_text(contents)
    if preflight:
        result = run(["lean", "-j1", "-DwarningAsError=true", "--run", proof, js, *changes], env)
    else:
        result = kernel(env, out, proof)
    check_reports(result, expected, name)
    return {"fixture": name, "exports": exports, "mutations": [[fn, "wrong result"] for fn in exports]}
