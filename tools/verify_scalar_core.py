"""Fresh extraction, scalar refusal regressions and independent counter parity."""
from pathlib import Path
import json
import shutil
import subprocess
import tempfile
from test_validation import require_rejection


def compiler_refuses(root, args, output, diagnostic, label):
    outputs = (output, output.with_suffix(".d.mts"))
    for path in outputs:
        if path.exists():
            raise AssertionError(f"{label}: refusal output already exists: {path}")
    result = subprocess.run(args, cwd=root, capture_output=True, text=True)
    require_rejection(result, label, diagnostic=diagnostic)
    for path in outputs:
        if path.exists():
            raise AssertionError(f"{label}: rejected compiler produced {path}")

def verify(root, bundle, rust_env, temp):
    run = lambda args: subprocess.run(args, cwd=root, env=rust_env, check=True)
    emitter = root / "target/emitter/debug/llbc-emit-js"
    source = root / "emitter/tests/scalar_core_fixture.rs"
    llbc = temp / "scalar-fixture.llbc"
    run([bundle / "charon", "rustc", "--preset=aeneas", "--sysroot=default",
         "--no-dedup-serialized-ast", f"--dest-file={llbc}", "--",
         "--crate-type=lib", "--edition=2024", "-C", "overflow-checks=on", source])
    bindings = temp / "scalar-bindings.json"
    bindings.write_text(json.dumps({"scalar_core_root": "adjust"}))
    reference = root / "target/emitter/debug/llbc-emit-js-legacy-reference"

    def refuse(source, name, label, diagnostic, historical):
        for exe, suffix, message in [(emitter, "", diagnostic), (reference, "-legacy", historical)]:
            output = temp / f"{name}{suffix}.mjs"
            compiler_refuses(root, [exe, source, output, bindings], output,
                             "LLBC emission failed: " + message, f"{label} ({exe.name})")

    out = temp / "scalar-fixture.mjs"
    run([emitter, llbc, out, bindings])
    native_source = temp / "scalar-native.rs"
    native_source.write_text(f'#[path={json.dumps(str(source))}] mod fixture;\n'
                             'fn main(){for n in [0,1,2,3,6,7,8,u32::MAX]{for up in [false,true]{'
                             'println!("{} {} {}",n,up,fixture::adjust(n,up));}}}')
    native = temp / "scalar-native"
    run(["rustc", "--edition=2024", "-C", "overflow-checks=on", native_source, "-o", native])
    rows = subprocess.check_output([native], text=True).strip().splitlines()
    interpreted = subprocess.check_output([root / "target/emitter/debug/scalar-core-check", llbc, "adjust"],
        input="".join(" ".join(row.split()[:2]) + chr(10) for row in rows), text=True).splitlines()
    assert interpreted == [row.split()[2] for row in rows]
    run(["node", "--input-type=module", "--eval",
         "import{execFileSync}from'node:child_process';import{pathToFileURL}from'node:url';"
         "const m=await import(pathToFileURL(process.argv[1]));"
         "for(const line of execFileSync(process.argv[2],{encoding:'utf8'}).trim().split(String.fromCharCode(10))){"
         "const[n,b,v]=line.split(' ');if(m.adjust(+n,b==='true')!==+v)throw Error(line)}", out, native])
    data = json.loads(llbc.read_text())
    declarations = data["translated"]["fun_decls"]
    decl = next(d for d in declarations if d and any("adjust" in str(p) for p in d["item_meta"]["name"]))
    # Unknown syntax/effects must refuse, even when placed after a return.
    for kind, diagnostic, context in [
        ("UnknownCoreStatement", "unknown variant `UnknownCoreStatement`", "adjust: unsupported LLBC shape: "),
        ({"Call": {}}, "missing field `call`", "adjust: unsupported LLBC shape: "),
        ({"Loop": {"statements": []}}, "statement after LLBC return", "adjust: "),
    ]:
        mutated = json.loads(llbc.read_text())
        target = next(d for d in mutated["translated"]["fun_decls"] if d and d["def_id"] == decl["def_id"])
        target["body"]["Structured"]["body"]["statements"].append({"kind": kind})
        bad = temp / "bad-scalar.llbc"
        bad.write_text(json.dumps(mutated))
        refuse(bad, "refused", f"dead scalar statement {kind!r}", diagnostic, context + diagnostic)
    # A borrow-checker-only read must still name an initialized, typed local.
    mutated = json.loads(llbc.read_text())
    target = next(d for d in mutated["translated"]["fun_decls"] if d and d["def_id"] == decl["def_id"])
    marker = next(s for s in target["body"]["Structured"]["body"]["statements"]
                  if isinstance(s["kind"], dict) and "Borrowck" in s["kind"])
    marker["kind"]["Borrowck"]["FakeRead"]["kind"] = {"Local": 0}
    bad = temp / "uninitialized-fake-read.llbc"
    bad.write_text(json.dumps(mutated))
    refuse(bad, "fake-read", "uninitialized scalar fake read", "uninitialized record/scalar local",
           "adjust: uninitialized record/scalar local")
    bindings.write_text('{"scalar_core_root":"missing"}')
    refuse(llbc, "missing", "missing scalar root", "scalar Core root must be a selected public function",
           "scalar Core root must resolve uniquely")
    # Same native counter source used by the existing verification suite.
    counter_native = temp / "core-counter-native"
    run(["rustc", "--edition=2021", root / "tools/native.rs", "-o", counter_native])
    counter_llbc = temp / "counter-core.llbc"
    run([bundle / "charon", "rustc", "--preset=aeneas", "--sysroot=default", "--no-dedup-serialized-ast",
         f"--dest-file={counter_llbc}", "--", "--crate-type=lib", "--edition=2024", "-C", "overflow-checks=on", root / "src/update.rs"])
    bindings.write_text('{"scalar_core_root":"update_mut"}')
    refuse(counter_llbc, "refused-reference", "reference scalar root", "unknown LLBC record identity",
           "update_mut: unknown LLBC record identity")
    rows = subprocess.check_output([counter_native], text=True).strip().splitlines()
    interpreted = subprocess.check_output([root / "target/emitter/debug/scalar-core-check", counter_llbc, "update_count"],
        input="".join(" ".join(row.split()[:2]) + chr(10) for row in rows), text=True).splitlines()
    assert interpreted == [row.split()[2] for row in rows]
    oracle = root / "target/legacy-reference/dist"
    for candidate in (oracle / "counter-core.mjs", root / "dist/counter-core.mjs"):
        run(["node", root / "tools/scalar_core_parity.mjs", oracle / "counter.mjs", candidate, counter_native])
    print("Fresh renamed scalar LLBC/native parity and unsupported-root/effect refusals passed.", flush=True)


def verify_calls(root, bundle, rust_env, temp, aeneas=None, runtime=None):
    """Fresh extraction, closed-unit reference execution and emitted JS parity."""
    run = lambda args, **kw: subprocess.run(args, cwd=root, env=rust_env, check=True, **kw)
    source = root / "tools/call_frontend_fixture.rs"
    llbc = temp / "calls.llbc"
    run([bundle / "charon", "rustc", "--preset=aeneas", "--sysroot=default",
         "--no-dedup-serialized-ast", f"--dest-file={llbc}", "--",
         "--crate-type=lib", "--edition=2024", "-C", "overflow-checks=on", source])
    manifest = temp / "calls-manifest.json"
    names = ["calculate", "triangular", "even", "odd"]
    manifest.write_text(json.dumps({"roots": names, "exports": [{"name": n, "function": i} for i,n in enumerate(names)], "boundary": "checked_rust_scalars"}))
    emitter = root / "target/emitter/debug/scalar-unit-emit"
    module = temp / "llbc-calls.mjs"
    run([emitter, "llbc", llbc, manifest, module])
    cases = [("calculate", [a,b]) for a in [0,1,7,0x80000000,0xffffffff] for b in [0,1,9,0x80000000,0xffffffff]]
    cases += [("triangular", [n]) for n in [0,1,2,7,31,100]]
    cases += [(name,[n]) for n in range(32) for name in ["even","odd"]]
    native_source = temp / "call-native.rs"
    native_source.write_text(f'#[path={json.dumps(str(source))}] mod fixture;\n' + r'''
use std::io::{self,BufRead};
fn main(){std::panic::set_hook(Box::new(|_|{}));for line in io::stdin().lock().lines(){let line=line.unwrap();let p:Vec<_>=line.split_whitespace().collect();let n=p[1].parse().unwrap();let result=std::panic::catch_unwind(||match p[0]{"calculate"=>fixture::calculate(n,p[2].parse().unwrap()).to_string(),"triangular"=>fixture::triangular(n).to_string(),"even"=>fixture::even(n).to_string(),_=>fixture::odd(n).to_string()}).unwrap_or_else(|_|"panic".into());println!("{result}");}}
''')
    native = temp / "call-native"
    run(["rustc", "--edition=2024", "-C", "overflow-checks=on", native_source, "-o", native])
    calls = "".join(f'{n} {" ".join(map(str,a))}\n' for n,a in cases)
    expected = run([native], input=calls, text=True, capture_output=True).stdout.splitlines()
    reference_input = "".join(f'{names.index(n)} {" ".join(map(str,a))}\n' for n,a in cases)
    reference = run([root / "target/emitter/debug/scalar-unit-check", "llbc", llbc, manifest], input=reference_input, text=True, capture_output=True).stdout.splitlines()
    assert reference == expected and len(expected) == 95
    rows = temp / "call-rows.txt"
    rows.write_text("".join(f'{n} {e} {" ".join(map(str,a))}\n' for (n,a),e in zip(cases,expected)))
    run(["node", root / "tools/call_frontend_parity.mjs", module, rows])
    config = temp / "call-bindings.json"
    config.write_text(json.dumps({"owned_collections": True, "export_only": names}))
    shutil.copyfile(runtime or root / "dist/scalar.mjs", temp / "scalar.mjs")
    for compiler in ("llbc-emit-js", "llbc-emit-js-legacy-reference"):
        module = temp / f"call-{compiler}.mjs"
        run([root / "target/emitter/debug" / compiler, llbc, module, config])
        run(["node", root / "tools/call_frontend_parity.mjs", module, rows])
    types = temp / "call-types.mts"
    types.write_text('import * as m from "./llbc-calls.mjs";\n'
                     'const a: number = m.calculate(1,2); const b: number = m.triangular(3);\n'
                     'const c: boolean = m.even(4); const d: boolean = m.odd(5);\n'
                     '// @ts-expect-error scalar arguments stay numeric\nm.calculate(true,2);\n'
                     '// @ts-expect-error Boolean return stays Boolean\nconst e: number = m.even(4);\n'
                     '// @ts-expect-error private dependency is absent from declarations\nm.consume(undefined,2);\n')
    run(["node", root / "node_modules/typescript/bin/tsc", "--noEmit", "--strict", "--module", "NodeNext", types])

    if aeneas:
        doc, namespace = aeneas
        manifest.write_text(json.dumps({"roots": [f"{namespace}.{n}" for n in names], "exports": [{"name": n, "function": i} for i,n in enumerate(names)], "boundary":"checked_rust_scalars"}))
        aeneas_module = temp / "aeneas-calls.mjs"
        run([emitter, "aeneas", doc, manifest, aeneas_module])
        reference = run([root / "target/emitter/debug/scalar-unit-check", "aeneas", doc, manifest], input=reference_input, text=True, capture_output=True).stdout.splitlines()
        assert reference == expected
        run(["node", root / "tools/call_frontend_parity.mjs", aeneas_module, rows])
        aeneas_types = temp / "aeneas-call-types.mts"
        aeneas_types.write_text(types.read_text().replace("./llbc-calls.mjs", "./aeneas-calls.mjs"))
        run(["node", root / "node_modules/typescript/bin/tsc", "--noEmit", "--strict", "--module", "NodeNext", aeneas_types])
        print("Aeneas closed-call Core/JavaScript matched all 95 native Rust observations, signed-zero and TypeScript checks.", flush=True)

    # Keep diagnostic browser modules outside the product distribution.
    target = root / "target/browser-fixtures"
    target.mkdir(parents=True, exist_ok=True)
    for stem, roots, exports in [("chain", ["calculate"], ["run"]), ("triangular", ["triangular"], ["run"]), ("parity", ["even","odd"], ["even","odd"])]:
        manifest.write_text(json.dumps({"roots": roots, "exports": [{"name": n, "function": i} for i,n in enumerate(exports)], "boundary":"checked_rust_scalars"}))
        run([emitter, "llbc", llbc, manifest, target / f"llbc-calls-{stem}.mjs"])
        if aeneas:
            doc, namespace = aeneas
            manifest.write_text(json.dumps({"roots": [f"{namespace}.{r}" for r in roots], "exports": [{"name": n, "function": i} for i,n in enumerate(exports)], "boundary":"checked_rust_scalars"}))
            run([emitter, "aeneas", doc, manifest, target / f"aeneas-calls-{stem}.mjs"])
