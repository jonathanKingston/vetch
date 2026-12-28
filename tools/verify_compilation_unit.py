"""Shared-module parity, generic fresh extraction and proof mutation checks."""
from pathlib import Path
import json
import os
import re
import shutil
import subprocess
import sys
import tempfile
from test_validation import require_rejection
from validation_timing import TIMINGS

stage, root, bundle = map(Path, sys.argv[1:])
emitter = root / "target/emitter/debug/scalar-unit-emit"
exporter = root / "proof/RunAeneasScalar.lean"

rust_env = dict(os.environ, RUSTUP_TOOLCHAIN=re.search(r'^channel = "([^"]+)"$', (root / "rust-toolchain.toml").read_text(), re.M)[1])
# lake env on macOS exposes Lean's LLVM; Rust/Charon need their own LLVM.
for key in ["DYLD_LIBRARY_PATH", "DYLD_FALLBACK_LIBRARY_PATH", "LD_LIBRARY_PATH"]:
    rust_env.pop(key, None)
def run(args, **kwargs):
    if Path(args[0]).name in {"rustc", "charon", "aeneas"}:
        kwargs.setdefault("env", rust_env)
    return TIMINGS.run(args, check=True, **kwargs)

def export_many(requests, env):
    # Reuse only an immutable module environment. Every output keeps its own
    # unchanged kernel/source/byte check below; logical codes are not OS exits.
    assert requests and len(requests) <= 256
    for request in requests:
        assert len(request) >= 5 and request[0] == requests[0][0]
        for output in request[2:4]:
            assert not Path(output).exists(), f"batch output already exists: {output}"
    with tempfile.TemporaryDirectory() as folder:
        folder = Path(folder)
        manifest, report = folder / "requests.json", folder / "report.json"
        assert not report.exists()
        manifest.write_text(json.dumps([[str(arg) for arg in request] for request in requests]))
        result = run(["lean", "-DwarningAsError=true", "--run", exporter, "--batch", requests[0][0], manifest, report], env=env, capture_output=True, text=True)
        assert result.returncode == 0 and result.stdout == "" and result.stderr == "", result
        results = json.loads(report.read_text())
        assert isinstance(results, list) and len(results) == len(requests), results
        for entry in results:
            assert isinstance(entry, dict) and set(entry) == {"exit_code", "error"}, entry
            assert type(entry["exit_code"]) is int and entry["exit_code"] == 0 and entry["error"] == "", entry
        for request in requests:
            assert all(Path(output).is_file() for output in request[2:4])
        print(f"Exporter batch generated {len(results)} separate certificates; each is checked below.", flush=True)


def kernel_refuses(args, label, env=None):
    with TIMINGS.stage(f"expected kernel refusal: {label}"):
        result = subprocess.run(args, capture_output=True, text=True, env=env)
        require_rejection(result, label, mode="kernel-false-claim")

def exporter_refuses(args, output, certificate, reason, label, env=None):
    with TIMINGS.stage(f"expected exporter refusal: {label}"):
        for path in (output, certificate):
            if path.exists():
                raise AssertionError(f"{label}: refusal output already exists: {path}")
        result = subprocess.run(args, capture_output=True, text=True, env=env)
        require_rejection(result, label, mode="aeneas-exporter-admission", reason=reason)
        for path in (output, certificate):
            if path.exists():
                raise AssertionError(f"{label}: rejected export produced {path}")

def compiler_refuses(args, output, label, diagnostic, env=None):
    with TIMINGS.stage(f"expected compiler refusal: {label}"):
        outputs = (output, output.with_suffix(".d.mts"))
        for path in outputs:
            if path.exists():
                raise AssertionError(f"{label}: refusal output already exists: {path}")
        result = subprocess.run(args, capture_output=True, text=True, env=env)
        require_rejection(result, label, diagnostic=diagnostic)
        for path in outputs:
            if path.exists():
                raise AssertionError(f"{label}: rejected compiler produced {path}")

def manifest(roots, names):
    return {"roots": roots, "exports": [{"name": n, "function": i} for i,n in enumerate(names)], "boundary":"checked_rust_scalars"}

with tempfile.TemporaryDirectory() as folder:
    temp = Path(folder)
    native = temp / "native"
    run(["rustc", "--edition=2021", root / "tools/native.rs", "-o", native])
    for variant in ["counter-aeneas.mjs", "counter-unit-llbc.mjs"]:
        run(["node", root / "tools/scalar_core_parity.mjs", stage / "dist/counter.mjs", stage / "dist" / variant, native])
    # Exact interchange bytes and actual source equivalence are independent gates.
    (temp / "dist").mkdir()
    (temp / "proof/generated").mkdir(parents=True)
    cert = temp / "proof/generated/Extracted.lean"
    original = (stage / "proof/generated/AeneasScalarArtifact.lean").read_text()
    cert.write_text(original)
    tree = (stage / "dist/counter-aeneas.json").read_text()
    (temp / "dist/counter-aeneas.json").write_text(tree.replace('["literal",10]', '["literal",11]', 1))
    kernel_refuses(["lean", "-DwarningAsError=true", cert], "tampered functional bytes")
    (temp / "dist/counter-aeneas.json").write_text(tree.replace('["literal",10]', '["literal",11]', 1))
    assert '⟨10, by decide⟩' in original
    cert.write_text(original.replace('⟨10, by decide⟩', '⟨11, by decide⟩', 1))
    kernel_refuses(["lean", "-DwarningAsError=true", cert], "coherent functional source-witness forgery")
    print("Kernel rejected tampered functional bytes and source-equivalence witness.", flush=True)

    fixture = temp / "fixture"
    fixture.mkdir()
    (fixture / "dist").mkdir()
    (fixture / "proof/generated").mkdir(parents=True)
    llbc = fixture / "counter.llbc"
    run([bundle / "charon", "rustc", "--preset=aeneas", "--sysroot=default", "--no-dedup-serialized-ast", f"--dest-file={llbc}", "--", "--crate-name=counter", "--crate-type=lib", "--edition=2024", "-C", "overflow-checks=on", root / "tools/unit_fixture.rs"])
    run([bundle / "aeneas", "-backend", "lean", llbc, "-dest", fixture, "-namespace", "Fixture"])
    model = fixture / "Counter.lean"
    # Synthetic refusal fixtures supplement the freshly extracted Rust fixtures.
    model.write_text(model.read_text() + '\nnamespace Refusal\ndef bound (a : Aeneas.Std.U32) : Aeneas.Std.Result Aeneas.Std.U32 := do\n let _ ← (Aeneas.Std.Result.div : Aeneas.Std.Result Aeneas.Std.U32)\n .ok a\ndef wide (a : Aeneas.Std.U128) : Aeneas.Std.Result Aeneas.Std.U128 := .ok a\ndef paired (a b : Aeneas.Std.U32) : Aeneas.Std.Result Aeneas.Std.U32 :=\n match a, b with\n | 0#uscalar, 1#uscalar => .ok 2#u32\n | _, _ => .ok 3#u32\nend Refusal\ndef p0 (a : Aeneas.Std.U32) : Aeneas.Std.Result Aeneas.Std.U32 := .ok a\n')
    env = dict(os.environ, LEAN_PATH=str(fixture) + os.pathsep + os.environ["LEAN_PATH"])
    run(["lean", "-DwarningAsError=true", f"--root={fixture}", "-o", fixture / "Counter.olean", model], env=env)
    declarations=[]
    export_many([["Counter", f"Fixture.{name}", fixture / f"dist/{name}.json",
                  fixture / f"proof/generated/{name}.lean", f"../../dist/{name}.json"]
                 for name in ["choose", "flag", "answer"]], env)
    for name in ["choose", "flag", "answer"]:
        out=fixture / f"dist/{name}.json"
        proof=fixture / f"proof/generated/{name}.lean"
        run(["node", root / "tools/aeneas_completion.mjs", "--single", proof], env=env)
        declarations += json.loads(out.read_text())["functions"]
    # Root names cannot be captured by generated proof parameter binders.
    out=fixture / "dist/hygiene.json"
    proof=fixture / "proof/generated/hygiene.lean"
    run(["lean", "-DwarningAsError=true", "--run", exporter, "Counter", "p0", out, proof, "../../dist/hygiene.json"], env=env)
    run(["node", root / "tools/aeneas_completion.mjs", "--single", proof], env=env)
    rejected_exports = [
        ("Refusal.bound", {"kind": "unsupported-functional-effect"}),
        ("Refusal.wide", {"kind": "unsupported-nominal-u128"}),
        ("Refusal.paired", {"kind": "unsupported-matcher-shape"}),
        ("Fixture.missing", {"kind": "unknown-constant", "declaration": "Fixture.missing"}),
    ]
    for index, (name, reason) in enumerate(rejected_exports):
        out = fixture / f"refused-{index}.json"
        rejected_certificate = fixture / f"refused-{index}.lean"
        exporter_refuses(["lean", "-DwarningAsError=true", "--run", exporter,
                          "Counter", name, out, rejected_certificate, f"dist/refused-{index}.json"],
                         out, rejected_certificate, reason, f"Aeneas exporter {name}", env)
    combined=fixture / "unit.json"
    combined.write_text(json.dumps({"version":1,"functions":declarations}))
    outputs=[]
    for frontend,source,roots in [("llbc",llbc,["choose","flag","answer"]),("aeneas",combined,["Fixture.choose","Fixture.flag","Fixture.answer"])]:
        config=fixture / f"{frontend}.json"
        config.write_text(json.dumps(manifest(roots,["choose","flag","answer"])))
        out=fixture / f"{frontend}.mjs"
        run([emitter,frontend,source,config,out])
        outputs.append(out)
    driver=fixture / "native.rs"
    driver.write_text(f'#[path={json.dumps(str(root / "tools/unit_fixture.rs"))}] mod fixture;\nfn main(){{for (x,y) in [(0,0),(1,2),(2,1),(u32::MAX,0),(0,u32::MAX),(2147483648,0)]{{for b in [false,true]{{println!("{{}} {{}} {{}} {{}} {{}} {{}}",x,y,b,fixture::choose(b,x,y),fixture::flag(x,b),fixture::answer());}}}}}}')
    native=fixture / "native"
    run(["rustc", "--edition=2024", "-C", "overflow-checks=on", driver, "-o", native])
    run(["node", "--input-type=module", "--eval", "import{execFileSync}from'node:child_process';import{pathToFileURL}from'node:url';import assert from'node:assert/strict';const rows=execFileSync(process.argv[1],{encoding:'utf8'}).trim().split(String.fromCharCode(10));for(const path of process.argv.slice(2)){const m=await import(pathToFileURL(path));for(const row of rows){const[x,y,b,n,flag,answer]=row.split(' ');assert.equal(m.choose(b==='true',+x,+y),+n);assert.equal(m.flag(+x,b==='true'),flag==='true');assert.equal(m.answer(),+answer)}}",native,*outputs])
    types=fixture / "types.mts"
    types.write_text("import * as a from './aeneas.mjs'; import * as b from './llbc.mjs';\nfor(const m of [a,b]){const n:number=m.choose(true,1,2);const flag:boolean=m.flag(n,true);const c:number=m.answer();void flag;void c;\n// @ts-expect-error Wrong parameter order.\nm.choose(1,true,2);\n// @ts-expect-error Constant takes no arguments.\nm.answer(1);\n}\n")
    run(["node", root / "node_modules/typescript/bin/tsc", "--noEmit", "--strict", "--module", "NodeNext", types])
    print("Fresh Rust/Aeneas/LLBC shared units passed reordered three-argument, Boolean-result and zero-argument fixture parity; unsupported operations/widths refused.", flush=True)

    # Fresh sequencing fixture: source certificates precede backend admission.
    sequence = temp / "sequence"
    sequence.mkdir()
    (sequence / "dist").mkdir()
    (sequence / "proof/generated").mkdir(parents=True)
    llbc = sequence / "counter.llbc"
    source = root / "tools/scalar_conformance.rs"
    run([bundle / "charon", "rustc", "--preset=aeneas", "--sysroot=default", "--no-dedup-serialized-ast", f"--dest-file={llbc}", "--", "--crate-name=counter", "--crate-type=lib", "--edition=2024", "-C", "overflow-checks=on", source])
    run([bundle / "aeneas", "-backend", "lean", llbc, "-dest", sequence, "-namespace", "ScalarConformance"])
    env = dict(os.environ, LEAN_PATH=str(sequence) + os.pathsep + os.environ["LEAN_PATH"])
    run(["lean", "-DwarningAsError=true", f"--root={sequence}", "-o", sequence / "Counter.olean", sequence / "Counter.lean"], env=env)
    names = ["chain", "shared_join", "unused_check", "lazy_and", "lazy_or", "equal_u32", "different_u32", "equal_bool", "different_bool", "negate", "copied", "explicit_trap", "classify", "checked_subject", "match_result", "match_bool", "nested_matches", "fallback_binding", "selected_subject", "noop", "checked_discard", "branch_unit", "unit_match", "unit_copy", "assert_unit", "unit_ignore"]
    declarations = []
    export_many([["Counter", f"ScalarConformance.{name}", sequence / f"dist/{name}.json",
                  sequence / f"proof/generated/{name}.lean", f"../../dist/{name}.json"]
                 for name in names], env)
    for name in names:
        out = sequence / f"dist/{name}.json"
        proof = sequence / f"proof/generated/{name}.lean"
        run(["node", root / "tools/aeneas_completion.mjs", "--single", proof], env=env)
        declarations += json.loads(out.read_text())["functions"]
    run(["node", root / "tools/exporter_reuse.mjs", root, sequence, "Counter", "ScalarConformance", "chain", "noop"], env=env)
    # Exercise the last arm of the nested decision. Leave the positive
    # certificate and its exact input in place for the remaining checks.
    forged = temp / "nested-byte-change"
    (forged / "dist").mkdir(parents=True)
    (forged / "proof/generated").mkdir(parents=True)
    genuine = (sequence / "dist/nested_matches.json").read_text()
    arm = '["sub",["param",1],["literal",1]]'
    assert genuine.count(arm) == 1
    (forged / "dist/nested_matches.json").write_text(genuine.replace(arm, arm.replace('"sub"', '"add"')))
    copied = forged / "proof/generated/nested_matches.lean"
    shutil.copyfile(sequence / "proof/generated/nested_matches.lean", copied)
    kernel_refuses(["lean", "-j1", "-M4096", "-DElab.async=false", "-DwarningAsError=true", copied],
                   "changed nested branch bytes", env=env)
    # Matching changed JSON is insufficient if an unused checked effect is dropped.
    unused = sequence / "dist/unused_check.json"
    original_unused = unused.read_text()
    changed = json.loads(original_unused)
    changed["functions"][0]["body"] = ["ret", ["literal", 42]]
    unused.write_text(json.dumps(changed, separators=(",", ":")))
    certificate = (sequence / "proof/generated/unused_check.lean").read_text()
    dropped = sequence / "proof/generated/dropped.lean"
    dropped.write_text(re.sub(r"^def program : Tree := .*", "def program : Tree := (.ret (.literal ⟨42, by decide⟩))", certificate, flags=re.M))
    try:
        kernel_refuses(["lean", "-DwarningAsError=true", dropped], "dropped checked effect", env=env)
    finally:
        unused.write_text(original_unused)
    argument_json = sequence / "dist/unit_argument.json"
    argument_proof = sequence / "proof/generated/unit_argument.lean"
    run(["lean", "-DwarningAsError=true", "--run", exporter, "Counter", "ScalarConformance.unit_argument", argument_json, argument_proof, "../../dist/unit_argument.json"], env=env)
    run(["node", root / "tools/aeneas_completion.mjs", "--single", argument_proof], env=env)
    for frontend, source_input, root_name in [("llbc", llbc, "unit_argument"), ("aeneas", argument_json, "ScalarConformance.unit_argument")]:
        config = sequence / f"{frontend}-unit-argument.json"
        config.write_text(json.dumps(manifest([root_name], ["unit_argument"])))
        out = sequence / f"{frontend}-unit-argument.mjs"
        compiler_refuses([emitter, frontend, source_input, config, out], out, f"{frontend} unit argument", diagnostic="scalar unit refused: UnsupportedSignature")
    config = sequence / "legacy-unit-argument.json"
    config.write_text(json.dumps({"owned_collections": True, "export_only": ["unit_argument"]}))
    oracle = root / "target/emitter/debug/llbc-emit-js-legacy-reference"
    compiler_refuses([oracle, llbc, sequence / "legacy-unit-argument.mjs", config], sequence / "legacy-unit-argument.mjs", "legacy unit argument", diagnostic="LLBC emission failed: unit_argument: public inputs must be u32, i32, f64 or bool")
    combined = sequence / "unit.json"
    combined.write_text(json.dumps({"version":1,"functions":declarations}))
    outputs = []
    for frontend in ("llbc", "aeneas"):
        roots = names if frontend == "llbc" else [f"ScalarConformance.{n}" for n in names]
        config = sequence / f"{frontend}.json"
        config.write_text(json.dumps(manifest(roots, names)))
        out = sequence / f"{frontend}.mjs"
        run([emitter, frontend, llbc if frontend == "llbc" else combined, config, out])
        outputs.append(out)
    # Existing emitter control uses its established owned-scalar admission mode.
    legacy_config = sequence / "legacy.json"
    legacy_config.write_text(json.dumps({"owned_collections": True, "export_only": names}))
    legacy = sequence / "legacy.mjs"
    run([oracle, llbc, legacy, legacy_config])
    shutil.copyfile(stage / "dist/scalar.mjs", sequence / "scalar.mjs")
    outputs.append(legacy)
    # Dynamic formatting remains refused. The literal panic roots above now
    # run in the same native comparison as the rest of the scalar matrix.
    literal = sequence / "literal-panic.llbc"
    run([bundle / "charon", "rustc", "--preset=aeneas", "--sysroot=default", "--no-dedup-serialized-ast", f"--dest-file={literal}", "--", "--crate-name=literal_panic_fixture", "--crate-type=lib", "--edition=2024", "-C", "overflow-checks=on", root / "tools/llbc_literal_panic_fixture.rs"])
    config = sequence / "panic.json"
    config.write_text(json.dumps(manifest(["dyn_format"], ["dyn_format"])))
    compiler_refuses([emitter, "llbc", literal, config, sequence / "refused.mjs"], sequence / "refused.mjs", "panic formatting call", diagnostic="scalar unit refused: scalar Core refuses statement/effect")
    panic_native = sequence / "literal-panic-native"
    run(["rustc", "--edition=2024", "-C", "overflow-checks=on", root / "tools/llbc_literal_panic_native.rs", "-o", panic_native])
    run(["node", root / "tools/verify_llbc_literal_panic.mjs", emitter, emitter.with_name("scalar-unit-check"), literal,
         panic_native, sequence, root / "node_modules/typescript/bin/tsc"])
    driver = sequence / "native.rs"
    signatures = [["x","y"],["x","y","b"],["x"],["b","x"],["b","x"],["x","y"],["x","y"],["b","c"],["b","c"],["b"],["x","b"],["x","b"],["x"],["x"],["x","y"],["x"],["x","y"],["x"],["x","y","b"],[],["x"],["x","y","b"],["x"],[],["x","b"],["x"]]
    assert len(names) == len(signatures)
    calls = []
    for name, args in zip(names, signatures):
        arglist = ",".join(args)
        placeholders = ",".join(["{}"] * len(args))
        mapper = '|()|"unit".to_owned()' if name in {"noop", "checked_discard", "branch_unit", "unit_match", "unit_copy", "assert_unit", "unit_ignore"} else '|v|v.to_string()'
        arguments = (arglist + ',' if args else '') + 'result'
        calls.append('let result=std::panic::catch_unwind(||fixture::' + name + '(' + arglist + '));let result=result.map(' + mapper + ').unwrap_or_else(|_|"panic".into());println!("' + name + '|' + placeholders + '|{}",' + arguments + ');')
    driver.write_text('#[path=' + json.dumps(str(source)) + '] mod fixture;\nfn main(){std::panic::set_hook(Box::new(|_|{}));for x in [0u32,1,2,6,7,8,9,2147483648,u32::MAX-1,u32::MAX]{for y in [0u32,1,2,7,u32::MAX]{for b in [false,true]{for c in [false,true]{' + ''.join(calls) + '}}}}}')
    native = sequence / "native"
    run(["rustc", "--edition=2024", "-C", "overflow-checks=on", driver, "-o", native])
    run(["node", root / "tools/scalar_conformance.mjs", native, *outputs])
    types = sequence / "types.mts"
    types.write_text("import * as a from './aeneas.mjs'; import * as b from './llbc.mjs'; import * as c from './legacy.mjs';\nfor (const m of [a,b,c]) {const n:number=m.classify(7);const flag:boolean=m.match_bool(n);const selected:number=m.match_result(n,2);void flag;void selected;const unit:void=m.noop();const discarded:void=m.checked_discard(n);void unit;void discarded;\n// @ts-expect-error Unit results are not Numbers.\nconst wrongUnit:number=m.noop();void wrongUnit;\n// @ts-expect-error Literal dispatch requires a u32 Number.\nm.classify(true);\n// @ts-expect-error Boolean match results are not Numbers.\nconst wrong:number=m.match_bool(7);void wrong;\n}\n")
    run(["node", root / "node_modules/typescript/bin/tsc", "--noEmit", "--strict", "--module", "NodeNext", types])
    print("Fresh sequencing, shared joins, comparisons, short-circuit and unused-overflow native parity passed; all 26 Aeneas source certificates and the rejected public-unit-argument source certificate checked, with the existing emitter as an additional control.", flush=True)

    # Closed-call body certificates use source-function resolvers and real
    # partial_fixpoint unfolding equations; they do not prove Core recursion.
    from verify_scalar_core import verify_calls
    calls = temp / "closed-calls"
    calls.mkdir()
    llbc = calls / "counter.llbc"
    run([bundle / "charon", "rustc", "--preset=aeneas", "--sysroot=default", "--no-dedup-serialized-ast", f"--dest-file={llbc}", "--", "--crate-name=counter", "--crate-type=lib", "--edition=2024", "-C", "overflow-checks=on", root / "tools/call_frontend_fixture.rs"])
    run([bundle / "aeneas", "-backend", "lean", llbc, "-dest", calls, "-namespace", "SharedCalls"])
    env = dict(os.environ, LEAN_PATH=str(calls) + os.pathsep + os.environ["LEAN_PATH"])
    run(["lean", "-DwarningAsError=true", f"--root={calls}", "-o", calls / "Counter.olean", calls / "Counter.lean"], env=env)
    doc, certificate = calls / "calls.json", calls / "Artifact.lean"
    selected = "SharedCalls.calculate,SharedCalls.triangular,SharedCalls.even,SharedCalls.odd"
    run(["lean", "-DwarningAsError=true", "--run", exporter, "Counter", selected, doc, certificate, "calls.json", "--closed-calls"], env=env)
    proof_args = ["lean", "-j1", "-M4096", "-DElab.async=false", "-DwarningAsError=true", certificate]
    run(["node", root / "tools/aeneas_completion.mjs", doc, certificate], env=env)
    foreign = calls / "Foreign.lean"
    foreign.write_text('import Counter\nopen Aeneas Aeneas.Std\ndef externalCaller (n : U32) : Result U32 := SharedCalls.subtract n n\n')
    run(["lean", "-DwarningAsError=true", f"--root={calls}", "-o", calls / "Foreign.olean", foreign], env=env)
    refused_doc = calls / "refused.json"
    refused_certificate = calls / "Refused.lean"
    exporter_refuses(["lean", "-DwarningAsError=true", "--run", exporter, "Foreign", "externalCaller", refused_doc, refused_certificate, "refused.json", "--closed-calls"],
                     refused_doc, refused_certificate, {"kind": "foreign-source-callee", "declaration": "SharedCalls.subtract"}, "foreign source callee", env=env)
    original_json, original_certificate = doc.read_text(), certificate.read_text()
    original_certificate_bytes = certificate.read_bytes()
    # Fail before testing rejection if the intended certificate mutation drifted.
    certificate_pattern = '[(.param 1),(.param 0)]'
    program_lines = [line for line in original_certificate.splitlines()
                     if line.startswith("def program") and " : Tree := " in line and certificate_pattern in line]
    assert len(program_lines) == 1, "argument-forgery program missing or ambiguous"
    program_line = program_lines[0]
    assert program_line.count(certificate_pattern) == 1, "argument-forgery certificate pattern missing or ambiguous"
    changed_line = program_line.replace(certificate_pattern, '[(.param 0),(.param 1)]', 1)
    changed_certificate = original_certificate.replace(program_line, changed_line, 1)
    assert changed_certificate != original_certificate, "argument-forgery certificate was not changed"
    # Reject changed JSON and a changed program with deliberately stale byte chunks.
    assert '["param",1],["param",0]' in original_json
    doc.write_text(original_json.replace('["param",1],["param",0]', '["param",0],["param",1]', 1))
    kernel_refuses(["lean", "-DwarningAsError=true", certificate], "call argument byte mutation", env=env)
    certificate.write_text(changed_certificate)
    assert certificate.read_bytes() != original_certificate_bytes, "argument-forgery certificate bytes were not changed"
    kernel_refuses(["lean", "-DwarningAsError=true", certificate], "call argument stale-encoding tree mutation", env=env)
    doc.write_text(original_json)
    certificate.write_text(original_certificate)
    run(["node", root / "tools/closed_call_certificate.mjs", doc, certificate], env=env)
    verify_calls(root, bundle, rust_env, calls, aeneas=(doc,"SharedCalls"), runtime=stage / "dist/scalar.mjs")
    print("Seven Aeneas closed-call source bodies and callee links kernel checked, with exact bytes and argument-order mutation rejection.", flush=True)
