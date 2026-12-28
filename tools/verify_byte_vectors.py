"""Refuse invalid ownership, byte views and pop branches on the actual example LLBC."""

from llbc import llbc_decls, llbc_path
import json
import subprocess

from validation_timing import TIMINGS


def _mutations(text):
    def load(name):
        document = json.loads(text)
        declaration = next(
            d for d in llbc_decls(document["translated"]["fun_decls"])
            if d and d["item_meta"]["is_local"]
            and llbc_path(d["item_meta"]["name"])[-1]["Ident"][0] == name
        )
        return document, [s["kind"] for s in declaration["body"]["Structured"]["body"]["statements"]]

    def call(doc, steps, method):
        for step in steps:
            if "Call" in step:
                site = step["Call"]
                target = site["call"]["func"]["Regular"]["kind"]["Fun"]
                decl = doc["translated"]["fun_decls"][target]["Ok"]
                if llbc_path(decl["item_meta"]["name"])[-1]["Ident"][0] == method:
                    return site, decl
        raise AssertionError(f"missing byte-vector method {method}")

    def loop(steps):
        block = next(s["Loop"] for s in steps if "Loop" in s)
        return [s["kind"] for s in block["statements"]]

    doc, steps = load("utf8_bytes")
    _, decl = call(doc, steps, "as_bytes")
    decl["signature"]["output"]["Untagged"]["Ref"][2] = "Mut"
    yield "utf8_bytes", "view-result", doc, "str::as_bytes declaration mismatch"

    doc, steps = load("utf8_bytes")
    site, _ = call(doc, steps, "as_bytes")
    site["call"]["func"]["Regular"]["generics"]["regions"][0]["Body"] = 4294967295
    yield "utf8_bytes", "view-region", doc, "invalid readonly byte method region"

    doc, steps = load("utf8_byte")
    _, decl = call(doc, steps, "to_owned")
    implementation = decl["src"]["TraitImpl"]["impl_ref"]["id"]
    doc["translated"]["trait_impls"][implementation]["Ok"]["methods"][0]["skip_binder"]["id"] += 1
    yield "utf8_byte", "to-owned", doc, "str::to_owned requires the canonical ToOwned implementation"

    doc, steps = load("utf8_byte")
    site, _ = call(doc, steps, "as_bytes")
    site["on_unwind"]["statements"].pop(0)
    yield "utf8_byte", "string-unwind", doc, "string expression requires exact ordered conditional cleanup"

    doc, steps = load("utf8_byte")
    site, _ = call(doc, steps, "as_bytes")
    site["call"]["args"][0]["Move"]["ty"]["Untagged"]["Ref"][2] = "Mut"
    yield "utf8_byte", "string-loan", doc, "String::as_bytes requires an adjacent fresh local String"

    doc, steps = load("copy_bytes")
    site, _ = call(doc, loop(steps), "len")
    site["on_unwind"]["statements"][0]["kind"]["Drop"]["kind"] = "Precise"
    yield "copy_bytes", "vector-release", doc, "only conditional Vec drops can be proved vacuous"

    doc, steps = load("copy_bytes")
    site, _ = call(doc, loop(steps), "push")
    site["on_unwind"]["statements"].pop()
    yield "copy_bytes", "push-unwind", doc, "fresh Vec needs its own exact release and resume"

    doc, steps = load("copy_bytes")
    _, decl = call(doc, loop(steps), "index")
    decl["signature"]["is_unsafe"] = True
    yield "copy_bytes", "byte-index", doc, "byte slice index declaration mismatch"

    doc, steps = load("copy_bytes")
    site, _ = call(doc, loop(steps), "index")
    site["call"]["args"][0]["Copy"][1] = None
    yield "copy_bytes", "offset-copy", doc, "byte loop Copy implementation mismatch"

    doc, steps = load("at")
    site, _ = call(doc, steps, "index")
    output = site["call"]["func"]["Regular"]["generics"]["types"][-1]
    output["Untagged"]["Scalar"]["Integer"]["Unsigned"] = "U32"
    yield "at", "index-element", doc, "word vector call or instantiation mismatch"

    doc, steps = load("at")
    read = next(s["Assign"][1]["Use"][0]["Copy"] for s in steps
                if "Assign" in s and "Use" in s["Assign"][1]
                and s["Assign"][0]["ty"]["Untagged"]["Scalar"]["Integer"]["Unsigned"] == "U8")
    read[1] = None
    yield "at", "index-copy", doc, "word vector move, borrow or result mismatch"

    doc, steps = load("last")
    site, _ = call(doc, steps, "pop")
    site["call"]["func"]["Regular"]["generics"]["types"].pop()
    yield "last", "pop-allocator", doc, "word vector call or instantiation mismatch"

    doc, steps = load("last")
    switch = next(s["Switch"] for s in steps if "Switch" in s)
    switch["data"]["branches"][0][1] = 1
    yield "last", "pop-discriminant", doc, "word vector move, borrow or result mismatch"

    doc, steps = load("last")
    switch = next(s["Switch"] for s in steps if "Switch" in s)
    present = switch["branches"][1]["statements"]
    cast = next(s["kind"]["Assign"][1]["UnaryOp"][0]["Cast"] for s in present
                if "Assign" in s["kind"] and "UnaryOp" in s["kind"]["Assign"][1])
    cast["Scalar"]["Integer"]["Unsigned"] = "U8"
    yield "last", "pop-cast", doc, "word vector move, borrow or result mismatch"


def verify(root, llbc):
    """Reuse one Cargo extraction. Isolate each rejected root from unrelated exports."""
    emitter = root / "target/emitter/debug/llbc-emit-js"
    count = 0
    for name, edit, doc, diagnostic in _mutations(llbc.read_text()):
        mutated = llbc.with_name(f"reject-byte-vectors-{edit}.llbc")
        output, declarations = mutated.with_suffix(".mjs"), mutated.with_suffix(".d.mts")
        binding = mutated.with_suffix(".json")
        binding.write_text(json.dumps({"export_only": [name]}))
        mutated.write_text(json.dumps(doc))
        result = TIMINGS.run([emitter, mutated, output, binding], cwd=root, check=False,
                             text=True, capture_output=True, timeout=30)
        if (result.returncode != 1 or diagnostic not in result.stderr
                or output.exists() or declarations.exists()):
            raise SystemExit(f"byte-vector mutation {edit} did not fail closed: {result.stderr}")
        count += 1
    print(f"Rejected {count} malformed byte-vector extractions without output.")
