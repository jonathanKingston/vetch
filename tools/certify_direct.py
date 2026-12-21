"""One shared module checked directly against its Aeneas model and native Rust."""

import json
import os

AXIOMS = "depends on axioms: [propext, Classical.choice, Quot.sound]"


def check_reports(result, expected, label):
    if result.returncode or result.stderr or result.stdout.splitlines() != expected:
        raise AssertionError(f"{label}: unexpected Lean output\n{result.stdout}{result.stderr}")


def template(source, name, namespace):
    text = (source.parent / "direct_checks" / f"{name}.lean.in").read_text()
    return text.replace("@namespace@", namespace)


def check(root, bundle, out, emitter, rust_env, fixture, run, kernel, *, preflight,
          prefix, folder, edits, certificate, link_model=None):
    name, source, crate, namespace, exports = fixture
    out = out.resolve()
    out.mkdir(parents=True)
    proofs = root / "tools" / folder
    llbc, js, bindings = out / f"{prefix}Source.llbc", out / "actual.mjs", out / "bindings.json"
    run([bundle / "charon", "rustc", "--preset=aeneas", "--sysroot=default", "--no-dedup-serialized-ast",
         *(f"--start-from=crate::{fn}" for fn in exports), f"--dest-file={llbc}", "--",
         f"--crate-name={crate}", "--crate-type=lib", "--edition=2024", "-C", "overflow-checks=on",
         root / source], rust_env)
    if json.loads(llbc.read_bytes())["has_errors"] is not False:
        raise AssertionError(f"{name}: incomplete {prefix.lower()} LLBC")
    bindings.write_text(json.dumps({"exports": {fn: fn for fn in exports}, "imports": {}}))
    run([emitter, llbc, js, bindings])
    native = out / "native"
    run(["rustc", "--edition=2024", "-C", "overflow-checks=on", root / f"tools/{crate}_native.rs",
         "-o", native], rust_env)
    run(["node", proofs / "native.mjs", native, js, *exports])
    run([bundle / "aeneas", "-backend", "lean", "-dest", out, "-namespace", namespace, llbc], rust_env)
    env = dict(os.environ, LEAN_PATH=str(out) + os.pathsep + os.environ.get("LEAN_PATH", ""))
    model = out / f"{prefix}Source.lean"
    if link_model is not None:
        model.write_text(link_model(model.read_text(), exports))
    check_reports(kernel(env, out, model, module=model.with_suffix(".olean")), [], name)
    text, changes, mutations = js.read_text(), [], []
    for fn in exports:
        for case, label, changed in edits(fn, text):
            path = out / f"{case}.mjs"
            path.write_text(changed)
            changes.append(path)
            mutations.append([fn, label])
    proof = out / f"{prefix}Check.lean"
    contents, expected = certificate(proofs, exports, preflight)
    proof.write_text(contents)
    if preflight:
        result = run(["lean", "-j1", "-DwarningAsError=true", "--run", proof, js, *changes], env)
    else:
        result = kernel(env, out, proof)
    check_reports(result, expected, name)
    return {"fixture": name, "exports": exports, "mutations": mutations}
