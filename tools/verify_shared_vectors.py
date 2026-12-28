"""Compare shared mutable vector operations with native Rust on both LLBC targets."""

from llbc import llbc_decls, llbc_path
import json
import re
import subprocess
from pathlib import Path


def _mutations(text):
    def load(name):
        document = json.loads(text)
        declaration = next(
            d for d in llbc_decls(document["translated"]["fun_decls"])
            if d and d["item_meta"]["is_local"]
            and llbc_path(d["item_meta"]["name"])[-1]["Ident"][0] == name
        )
        statements = declaration["body"]["Structured"]["body"]["statements"]
        return document, [s["kind"] for s in statements]

    def first_call(steps):
        return next(s["Call"] for s in steps if "Call" in s)

    doc, steps = load("put")
    first_call(steps)["call"]["func"]["Regular"]["generics"]["types"].pop()
    yield "allocator", doc, "word vector call or instantiation mismatch"

    doc, steps = load("put")
    method = first_call(steps)["call"]["func"]["Regular"]["kind"]["Fun"]
    decl = doc["translated"]["fun_decls"][method]["Ok"]
    decl["signature"]["output"]["Untagged"]["Ref"][2] = "Shared"
    yield "index-mut", doc, "exact standard Vec IndexMut and inherited Index"

    doc, steps = load("previous")
    first_call(steps)["on_unwind"]["statements"].pop()
    yield "unwind", doc, "word vector release or unwind mismatch"

    doc, steps = load("copy_to_first")
    # Attempt to write through the shared input loan after a new mutable
    # borrow. The scalar types still match.
    dest = next(s["Assign"][0] for s in steps
                if "Assign" in s and "Projection" in s["Assign"][0]["kind"])
    dest["kind"]["Projection"][0] = first_call(steps)["dest"]
    yield "stale", doc, "unsupported mutable vector loan or scalar edit"

    doc, steps = load("bump")
    switch = next(s["Switch"] for s in steps if "Switch" in s)
    switch["data"]["fallback"] = 1
    yield "branch", doc, "unsupported mutable vector loan or scalar edit"

    doc, steps = load("change")
    binary = next(s["Assign"][1]["BinaryOp"] for s in steps
                  if "Assign" in s and "BinaryOp" in s["Assign"][1])
    binary[0]["Add"] = "Wrap"
    yield "helper-overflow", doc, "unsupported mutable vector loan or scalar edit"

    doc, steps = load("rebound")
    # Redirect the scalar store to the rebound parent reference itself.
    parent = next(s["Assign"][0] for s in steps if "Assign" in s
                  and s["Assign"][1].get("Ref", {}).get("place", {}).get("kind", {}).get("Local"))
    store = next(s["Assign"][0] for s in steps if "Assign" in s
                 and s["Assign"][0]["kind"].get("Projection", [None, None])[1] == "Deref")
    store["kind"]["Projection"][0] = parent
    yield "parent", doc, "invalid private record field, storage or reborrow"

    doc, steps = load("append")
    push = next(d for d in llbc_decls(doc["translated"]["fun_decls"])
                if d and d["item_meta"]["diagnostic_item"] == "string_push_str")
    push["item_meta"]["diagnostic_item"] = None
    yield "push-str", doc, "private String field requires a checked standard call"

    doc, steps = load("append")
    cleanup = next(s["Call"]["on_unwind"]["statements"] for s in steps
                   if "Call" in s and "Drop" in s["Call"]["on_unwind"]["statements"][0]["kind"])
    cleanup[0]["kind"]["Drop"]["on_unwind"]["statements"].pop()
    yield "nested-cleanup", doc, "invalid private record cleanup"

    bad_literal = "invalid primitive Vec constructor, allocation or cleanup"
    doc, steps = load("byte_list")
    cast = next(s["Assign"][1]["UnaryOp"][0]["Cast"]["Unsize"] for s in steps
                if "Assign" in s and "UnaryOp" in s["Assign"][1]
                and "Unsize" in s["Assign"][1]["UnaryOp"][0]["Cast"])
    cast[1]["Length"]["Untagged"]["kind"]["Integer"]["Unsigned"][1] = "2"
    yield "list-unsize", doc, bad_literal

    doc, steps = load("byte_list")
    cleanup = first_call(steps)["on_unwind"]["statements"]
    cleanup[0]["kind"]["Drop"]["kind"] = "Precise"
    yield "list-drop", doc, bad_literal

    doc, steps = load("byte_repeat")
    first_call(steps)["call"]["func"]["Regular"]["generics"]["trait_refs"].clear()
    yield "repeat-clone", doc, bad_literal

    doc, steps = load("byte_repeat")
    refs = first_call(steps)["call"]["func"]["Regular"]["generics"]["trait_refs"]
    witness = refs[0]["skip_binder"]["Untagged"]["kind"]["TraitImpl"]
    clone = doc["translated"]["trait_impls"][witness["id"]]["Ok"]
    clone["methods"][0]["skip_binder"]["generics"]["regions"].clear()
    yield "repeat-binder", doc, bad_literal

    doc, steps = load("wrapped_repeat")
    # An otherwise identical local integer method has no intrinsic authority.
    method = first_call(steps)["call"]["func"]["Regular"]["kind"]["Fun"]
    doc["translated"]["fun_decls"][method]["Ok"]["item_meta"]["is_local"] = True
    yield "repeat-method", doc, "invalid inherent integer method identity"


def _reject(emitter, folder, bindings, label, document, diagnostic):
    llbc = folder / f"bad-{label}.llbc"
    llbc.write_text(json.dumps(document, separators=(",", ":")))
    _reject_output(emitter, llbc, llbc.with_suffix(".mjs"), bindings, label, diagnostic)


def _reject_output(emitter, llbc, module, bindings, label, diagnostic):
    result = subprocess.run([emitter, llbc, module, bindings], capture_output=True, text=True)
    if (result.returncode != 1 or diagnostic not in result.stderr
            or module.exists() or module.with_suffix(".d.mts").exists()):
        raise AssertionError(f"Expected {label} refusal without outputs, got {result!r}")


def _steps(document, name):
    declaration = next(
        d for d in llbc_decls(document["translated"]["fun_decls"])
        if d and d["item_meta"]["is_local"] and llbc_path(d["item_meta"]["name"])[-1]["Ident"][0] == name
    )

    def visit(block):
        for statement in block["statements"]:
            step = statement["kind"]
            yield step
            if "Loop" in step:
                yield from visit(step["Loop"])
            if "Switch" in step:
                for branch in step["Switch"]["branches"]:
                    yield from visit(branch)

    return visit(declaration["body"]["Structured"]["body"])


def _multiplication(document, name):
    return next(s["Assign"][1]["BinaryOp"] for s in _steps(document, name)
                if "Assign" in s and "Mul" in s["Assign"][1].get("BinaryOp", [{}])[0])


def _fresh_controls(text):
    def call_to(doc, root, name):
        declarations = llbc_decls(doc["translated"]["fun_decls"])
        for step in _steps(doc, root):
            if "Call" in step:
                method = step["Call"]["call"]["func"]["Regular"]["kind"]["Fun"]
                if llbc_path(declarations[method]["item_meta"]["name"])[-1]["Ident"][0] == name:
                    return step["Call"]
        raise AssertionError(f"expected a call to {name} in {root}")

    doc = json.loads(text)
    shared = next(d for d in llbc_decls(doc["translated"]["fun_decls"])
                  if d and llbc_path(d["item_meta"]["name"])[0].get("Ident", [None])[0] == "alloc"
                  and llbc_path(d["item_meta"]["name"])[-1].get("Ident", [None])[0] == "index")
    index = call_to(doc, "doubled_slots", "index_mut")
    index["call"]["func"]["Regular"]["kind"]["Fun"] = shared["def_id"]
    yield "fresh-index", doc, "exact standard Vec IndexMut and inherited Index"

    doc = json.loads(text)
    call_to(doc, "doubled_slots", "index_mut")["on_unwind"]["statements"].pop()
    yield "fresh-unwind", doc, "unsupported private word vector loop"

    doc = json.loads(text)
    push = call_to(doc, "evens", "push")
    # Substituting the original loop input skips the checked product.
    push["call"]["args"][1] = _multiplication(doc, "evens")[1]
    yield "fresh-argument", doc, "word vector call or instantiation mismatch"

    doc = json.loads(text)
    cleanup = call_to(doc, "evens", "push")["on_unwind"]["statements"]
    assert "StorageDead" in cleanup[1]["kind"]
    cleanup.pop(1)
    yield "fresh-temporary", doc, "unsupported private word vector loop"

    doc = json.loads(text)
    # Copy-only and computed appends use different return-drop regions.
    def release(name):
        return next(s["Drop"]["fn_ptr"]["generics"]["regions"]
                    for s in _steps(doc, name) if "Drop" in s)

    release("indices")[:] = release("evens")
    yield "fresh-release", doc, "word vector release or unwind mismatch"

    doc = json.loads(text)
    terms = _multiplication(doc, "squares")
    # Even two equal source values must use the original operand witnesses.
    terms[2] = terms[1]
    yield "fresh-reused-input", doc, "unsupported private word vector loop"

    doc = json.loads(text)
    # The second operand must come from the live bound or loop index.
    copies = [s["Assign"][1]["Use"][0]["Copy"] for s in _steps(doc, "with_count")
              if "Assign" in s and "Copy" in s["Assign"][1].get("Use", [{}])[0]]
    copies[-1][0]["kind"]["Local"] = 13
    yield "fresh-dead-input", doc, "unsupported private word vector loop"

    for name in ("evens", "double", "pop_twice"):
        doc = json.loads(text)
        _multiplication(doc, name)[0]["Mul"] = "Wrap"
        yield f"fresh-{name}", doc, "unsupported private word vector loop"


def _mixed_aliases(emitter, llbc):
    # All three sections contain a keyword that needs a private TypeScript
    # declaration. A public __proto__ export stays a namespace property.
    names = {"plain": "default", "rebound": "class", "pop_twice": "switch", "evens": "__proto__"}
    aliases = llbc.with_name("keywords.json")
    aliases.write_text(json.dumps({"export_only": list(names), "exports": names}))
    module = aliases.with_suffix(".mjs")
    subprocess.run([emitter, llbc, module, aliases], check=True)
    text = module.with_suffix(".d.mts").read_text()
    declared = re.findall(r"declare function (\$Export\d+)\(", text)
    used = re.findall(r"export \{ (\$Export\d+) as (\w+) \};", text)
    if (len(set(declared)) != 3 or sorted(declared) != sorted(k for k, _ in used)
            or sorted(v for _, v in used) != ["class", "default", "switch"]):
        raise AssertionError(f"mixed sections lost or repeated private export aliases: {text}")
    for label, bad, diagnostic in (
        ("then", "then", "unsafe then export"),
        ("private", "$Export0", "invalid or duplicate JS export"),
        ("duplicate", "switch", "invalid or duplicate JS export"),
    ):
        invalid = llbc.with_name(f"alias-{label}.json")
        invalid.write_text(json.dumps({
            "export_only": list(names), "exports": {**names, "rebound": bad},
        }))
        _reject_output(emitter, llbc, invalid.with_suffix(".mjs"), invalid, label, diagnostic)
    return module


def _verify_plain(root, env, folder, emitter, flags, source, inputs):
    """Compare the alias control with its Rust definition on both LLBC targets."""
    driver = folder / "plain.rs"
    driver.write_text(f'#[path = {json.dumps(str(source.resolve()), ensure_ascii=False)}]\n' + r'''
        #[allow(dead_code)]
        mod fixture;
        fn main() {
            std::panic::set_hook(Box::new(|_| {}));
            let values = [0, 1, 2, 1 << 31, u32::MAX - 1, u32::MAX];
            for a in values {
                for b in values {
                    let result = std::panic::catch_unwind(|| fixture::plain(a, b))
                        .map_or_else(|_| String::from("null"), |n| n.to_string());
                    println!("[{a},{b},{result}]");
                }
            }
        }
    ''')
    native = folder / "plain-native"
    subprocess.run(["rustc", *flags, driver, "-o", native], cwd=root, env=env, check=True)
    rows = subprocess.check_output([native], cwd=root, timeout=30)
    bindings = folder / "plain.json"
    bindings.write_text('{"export_only":["plain"],"exports":{"plain":"Number"}}')
    modules = []
    for llbc in inputs:
        module = llbc.with_suffix(".plain.mjs")
        subprocess.run([emitter, llbc, module, bindings], cwd=root, check=True)
        modules.append(module)
    subprocess.run(["node", "--input-type=module", "-e", r'''
        import assert from "node:assert/strict";
        import { readFileSync } from "node:fs";
        import { pathToFileURL } from "node:url";
        const rows = readFileSync(0, "utf8").trim().split("\n").map(JSON.parse);
        assert.equal(rows.length, 36);
        for (const file of process.argv.slice(1)) {
            const api = await import(pathToFileURL(file));
            assert.deepEqual(Object.keys(api), ["Number"]);
            for (const [a, b, expected] of rows) {
                if (expected === null) assert.throws(() => api.Number(a, b), /^Error: Rust panic$/);
                else assert.equal(api.Number(a, b), expected);
            }
        }
        console.log("Renamed plain matched native Rust on host and wasm32 LLBC.");
    ''', *modules], cwd=root, input=rows, check=True, timeout=30)


def _verify_fresh(root, bundle, env, folder, emitter, flags):
    source = root / "tools/cli_equivalence/vector_loops.rs"
    native = folder / "loops-native"
    subprocess.run(["rustc", *flags, "--cfg", "native_oracle", source, "-o", native],
                   cwd=root, check=True, env=env)
    names = ["pop_twice", "evens", "doubled_slots", "indices", "scale_left",
             "squares", "with_count", "down_from_three"]
    select = [f"--start-from=crate::{name}" for name in [*names, "plain", "rebound"]]
    bindings = folder / "loops.json"
    bindings.write_text(json.dumps({
        "export_only": names,
        "exports": {"evens": "fill", "doubled_slots": "fillSlots", "pop_twice": "drain"},
    }))
    check = root / "tools/cli_equivalence/vector_loops.mjs"
    inputs = []
    for target, extra in (("host", []), ("wasm32", ["--target=wasm32-unknown-unknown"])):
        llbc = folder / f"loops-{target}.llbc"
        inputs.append(llbc)
        subprocess.run([bundle / "charon", "rustc", "--preset=aeneas", "--sysroot=default",
                        "--no-dedup-serialized-ast", *select, f"--dest-file={llbc}", "--",
                        "--crate-type=lib", *flags, *extra, source],
                       cwd=root, check=True, env=env)
        output = folder / f"loops-{target}.mjs"
        subprocess.run([emitter, llbc, output, bindings], cwd=root, check=True)
        comparison = ["node", check, native, output]
        if target == "host":
            original = llbc.read_text()
            for label, doc, diagnostic in _fresh_controls(original):
                _reject(emitter, folder, bindings, label, doc, diagnostic)
            doc = json.loads(original)
            for name, number in (("evens", "4294967295"), ("double", "3"), ("pop_twice", "100")):
                _multiplication(doc, name)[2]["Const"]["Untagged"]["kind"]["Integer"]["Unsigned"][1] = number
            _multiplication(doc, "squares")[0] = {"Sub": "Panic"}
            modified = folder / "changed.llbc"
            modified.write_text(json.dumps(doc, separators=(",", ":")))
            transformed = modified.with_suffix(".mjs")
            subprocess.run([emitter, modified, transformed, bindings], cwd=root, check=True)
            comparison.append(transformed)
            # Each pair looks scalar at the boundary. The second body
            # contains either a field reservation or a fresh private Vec.
            for root_name in ("rebound", "pop_twice"):
                aliases = folder / f"mixed-{root_name}.json"
                aliases.write_text(json.dumps({
                    "export_only": ["plain", root_name],
                    "exports": {"plain": "Number", root_name: "Object"},
                }))
                mixed = aliases.with_suffix(".mjs")
                subprocess.run([emitter, llbc, mixed, aliases], cwd=root, check=True)
                comparison.append(mixed)
            comparison.append(_mixed_aliases(emitter, llbc))
        subprocess.run(comparison, cwd=root, check=True)
    _verify_plain(root, env, folder, emitter, flags, source, inputs)


def verify_shared_vectors(root, bundle, env, temp):
    source = root / "tools/cli_equivalence/mutable_vector.rs"
    emitter = root / "target/emitter/debug/llbc-emit-js"
    folder = Path(temp) / "shared-vectors"
    folder.mkdir(exist_ok=True)
    bindings = folder / "bindings.json"
    bindings.write_text("{}")
    native = folder / "native"
    rows = folder / "oracle.jsonl"
    flags = ["--edition=2024", "-C", "overflow-checks=on"]
    subprocess.run(["rustc", *flags, "--cfg", "native_oracle", source, "-o", native],
                   cwd=root, check=True, env=env)
    with rows.open("wb") as stream:
        subprocess.run([native], cwd=root, check=True, stdout=stream)

    for target, extra in (("host", []), ("wasm32", ["--target=wasm32-unknown-unknown"])):
        llbc = folder / f"{target}.llbc"
        module = llbc.with_suffix(".mjs")
        subprocess.run([bundle / "charon", "rustc", "--preset=aeneas", "--sysroot=default",
                        "--no-dedup-serialized-ast", f"--dest-file={llbc}", "--",
                        "--crate-type=lib", *flags, *extra, source],
                       cwd=root, check=True, env=env)
        subprocess.run([emitter, llbc, module, bindings], cwd=root, check=True)
        declarations = module.with_suffix(".d.mts").read_text()
        for declaration in (
            "export function sum_words(v: Array<number>): number;",
            "export function word_count(v: Array<number>): number;",
            "export function signed_count(v: Array<number>): number;",
            "export function signed_at(v: Array<number>, i: number): number;",
            "export function put(v: Array<number>, p0: number, p1: number): void;",
            "export function rebound(p0: number, p1: number): number;",
            "export function append(p0: string, p1: string): string;",
            "export function bump(v: Array<number>, p0: number, p1: boolean): number;",
            "export function flag(v: Array<boolean>, p0: number, p1: boolean): boolean;",
        ):
            if declaration not in declarations:
                raise AssertionError(f"{target} lost declaration {declaration}")
        subprocess.run(["node", source.with_suffix(".mjs"), module, rows], cwd=root, check=True)

    for label, document, diagnostic in _mutations((folder / "host.llbc").read_text()):
        _reject(emitter, folder, bindings, label, document, diagnostic)
    print("Shared mutable vectors rejected invalid calls, cleanup, loans and unchecked updates.", flush=True)
    _verify_fresh(root, bundle, env, folder, emitter, flags)
