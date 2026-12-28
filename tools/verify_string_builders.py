"""Check text loans, private counter effects and cleanup on the collections extraction."""
from llbc import llbc_decls, llbc_path
import json

from validation_timing import TIMINGS


def _steps(doc, name):
    function = next(
        d for d in llbc_decls(doc["translated"]["fun_decls"])
        if d and d["item_meta"]["is_local"] and llbc_path(d["item_meta"]["name"])[-1] == {"Ident": [name, 0]}
    )
    return [s["kind"] for s in function["body"]["Structured"]["body"]["statements"]]


def _method(doc, steps, name):
    for step in steps:
        if "Call" in step:
            site = step["Call"]
            target = site["call"]["func"]["Regular"]["kind"]["Fun"]
            decl = doc["translated"]["fun_decls"][target]["Ok"]
            if llbc_path(decl["item_meta"]["name"])[-1] == {"Ident": [name, 0]}:
                return site, decl
    raise AssertionError(f"missing string method {name}")


def _cases(text):
    source = "expected one fresh String and scoped private edits"
    intrinsic = "private string builder requires an exact standard operation"

    doc = json.loads(text)
    _, decl = _method(doc, _steps(doc, "byte_length"), "len")
    decl["signature"]["output"]["Untagged"]["Scalar"]["Integer"]["Unsigned"] = "U32"
    yield "byte_length", "str-len", doc, "str::len declaration identity or signature mismatch"

    doc = json.loads(text)
    _, decl = _method(doc, _steps(doc, "greet"), "new")
    decl["item_meta"]["opacity"] = "Transparent"
    yield "greet", "new-provenance", doc, intrinsic

    doc = json.loads(text)
    site, _ = _method(doc, _steps(doc, "greet"), "push_str")
    site["call"]["args"].reverse()
    yield "greet", "receiver", doc, intrinsic

    doc = json.loads(text)
    switch = next(s["Switch"] for s in _steps(doc, "greet") if "Switch" in s)
    _, decl = _method(doc, [s["kind"] for s in switch["branches"][0]["statements"]], "add_assign")
    impl = decl["src"]["TraitImpl"]["impl_ref"]["id"]
    doc["translated"]["trait_impls"][impl]["Ok"]["methods"][0]["skip_binder"]["id"] += 1
    yield "greet", "add-assign", doc, intrinsic

    doc = json.loads(text)
    call, _ = _method(doc, _steps(doc, "two_lines"), "record")
    call["on_unwind"]["statements"].pop(0)
    yield "two_lines", "release", doc, "private string builder release or unwind mismatch"

    doc = json.loads(text)
    switch = next(s["Switch"] for s in _steps(doc, "two_lines") if "Switch" in s)
    switch["data"]["fallback"] = 1
    yield "two_lines", "clear-branch", doc, source

    doc = json.loads(text)
    store = next(s["Assign"] for s in _steps(doc, "record")
                 if "Assign" in s and "Projection" in s["Assign"][0]["kind"])
    store[0]["kind"]["Projection"][1]["Field"][1] = 0
    yield "two_lines", "aliased-counter", doc, source

    doc = json.loads(text)
    op = next(s["Assign"][1]["BinaryOp"][0] for s in _steps(doc, "record")
              if "Assign" in s and s["Assign"][1].get("BinaryOp", [None])[0] == {"Add": "Panic"})
    op["Add"] = "Wrap"
    yield "two_lines", "overflow-mode", doc, source


def verify(root, llbc, reject):
    text = llbc.read_text()

    def write(name, label, document):
        path = llbc.with_name(f"builder-{label}.llbc")
        path.write_text(json.dumps(document, separators=(",", ":")))
        binding = path.with_suffix(".json")
        binding.write_text(json.dumps({"export_only": [name]}))
        return path, binding

    for name, label, document, diagnostic in _cases(text):
        path, binding = write(name, label, document)
        reject(path, diagnostic, binding)

    # The counter is private and the result may be cleared, but the checked
    # increment on the second call must still panic.
    doc = json.loads(text)
    product = next(s["Assign"][1]["Aggregate"] for s in _steps(doc, "two_lines")
                   if "Assign" in s and "Aggregate" in s["Assign"][1])
    product[1][1]["Const"]["Untagged"]["kind"]["Integer"]["Unsigned"][1] = "4294967294"
    path, binding = write("two_lines", "overflow", doc)
    output = path.with_suffix(".mjs")
    TIMINGS.run([root / "target/emitter/debug/llbc-emit-js", path, output, binding],
                cwd=root, check=True, timeout=30)
    TIMINGS.run(["node", "--input-type=module", "-e", """
        import assert from "node:assert/strict";
        const { two_lines } = await import(process.argv[1]);
        for (const keep of [false, true]) {
            assert.throws(() => two_lines("a", "b", keep), { message: "Rust panic" });
        }
    """, output], cwd=root, check=True, timeout=30)
