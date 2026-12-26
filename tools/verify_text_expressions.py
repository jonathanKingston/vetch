"""Check immutable text expressions against one independent Rust executable."""

from llbc import llbc_decls, llbc_path
import json
import subprocess
from itertools import product

# The same source supplies Charon and rustc. Include each PartialEq direction
# and a use of a moved temporary whose result has already been initialized.
UNARY = {
    "three": ("String", "a.to_string() + a + a"),
    "append": ("String", 'a.to_owned() + "ß"'),
    "compare_literal": ("bool", 'a == "Dḗ"'),
    "compare_owned": ("bool", '"🦀" != a.to_owned()'),
    "has_literal": ("bool", 'a.to_string().contains("🦀")'),
}
BINARY = {
    "equal": ("bool", "a.to_string() == b"),
    "different": ("bool", "a != b.to_owned()"),
    "suffix": ("bool", "a.to_owned().ends_with(b)"),
    "search": ("bool", "a.to_string().contains(b)"),
}


def _source():
    for name, (result, expr) in (UNARY | BINARY).items():
        inputs = "a: &str" if name in UNARY else "a: &str, b: &str"
        yield f"pub fn {name}({inputs}) -> {result} {{ {expr} }}"


def _native():
    yield "mod text_expressions; use text_expressions::*;"
    yield "fn main() { for row in std::io::stdin().lines() {"
    yield "let row = row.unwrap(); let p: Vec<_> = row.split('\\t').collect(); match p[0] {"
    for name in UNARY | BINARY:
        args = "p[1]" if name in UNARY else "p[1], p[2]"
        yield f'"{name}" => println!("{{:?}}", {name}({args})),'
    yield "_ => unreachable!(), } } }"


def _mutations(raw):
    def load(name):
        source = json.loads(raw)
        functions = llbc_decls(source["translated"]["fun_decls"])
        root, = (f for f in functions if f and f["item_meta"]["is_local"]
                 and llbc_path(f["item_meta"]["name"])[-1].get("Ident") == [name, 0])
        body = root["body"]["Structured"]["body"]["statements"]
        return source, body, [s["kind"]["Call"] for s in body if "Call" in s["kind"]]

    flow = "invalid text value, loan or move"
    s, _, calls = load("three")
    calls[-1]["call"]["args"][0] = calls[1]["call"]["args"][0]
    yield "reuse", s, flow

    s, _, calls = load("different")
    method = calls[-1]["call"]["func"]["Regular"]["kind"]["Fun"]
    s["translated"]["fun_decls"][method]["Ok"]["src"]["TraitImpl"]["item_id"] = 0
    yield "trait-slot", s, "invalid standard string comparison"

    s, body, calls = load("search")
    # A Deref result still has storage after the String's drop. The loan no
    # longer authorizes reading the content, including a non-consuming read.
    release = next(i for i, step in enumerate(body) if "Drop" in step["kind"])
    stale = dict(body[release])
    stale["id"] = max(step["id"] for step in body) + 1
    stale["kind"] = {"Borrowck": {"FakeRead": calls[1]["dest"]}}
    body.insert(release + 1, stale)
    yield "stale-loan", s, flow

    for edit in ("initializer", "byte-count"):
        s, body, _ = load("compare_literal")
        steps = (step["kind"]["Assign"][1] for step in body if "Assign" in step["kind"])
        read = next(a["Use"][0]["Read"] for a in steps if "Read" in a.get("Use", [{}])[0])
        item = s["translated"]["global_decls"][read["kind"]["Global"]["id"]]["Ok"]
        method = item["value"]["Untagged"]["kind"]["Call"][0]["kind"]["Fun"]
        init = s["translated"]["fun_decls"][method]["Ok"]
        if edit == "initializer":
            init["signature"]["is_unsafe"] = True
            yield edit, s, "invalid promoted text comparison operand"
        else:
            loan = init["body"]["Structured"]["body"]["statements"][2]["kind"]["Assign"][1]["Ref"]
            loan["ptr_metadata"]["Const"]["Untagged"]["kind"]["Integer"]["Unsigned"][1] = "0"
            yield edit, s, "promoted string UTF-8 byte length metadata mismatch"


def verify(root, rust_env, temp, extract, replay, reject):
    source = temp / "text_expressions.rs"
    source.write_text("\n".join(_source()))
    llbc = extract("text_expressions", source=source)
    module = llbc.with_suffix(".mjs")
    subprocess.run([root / "target/emitter/debug/llbc-emit-js", llbc, module, root / "bindings.json"],
                   check=True, timeout=60)
    oracle = temp / "oracle_text.rs"
    oracle.write_text("\n".join(_native()))
    native = temp / "text-native"
    subprocess.run(["rustc", "--edition=2024", "-C", "overflow-checks=on", oracle, "-o", native],
                   env=rust_env, check=True, timeout=60)

    roots = list(UNARY | BINARY)
    texts = ["", "a", "ab", "ba", "Dḗ", "D", "🦀", "a🦀", "ß", "日本", ".*", "$&"]
    cases = [(name, args) for name in roots
             for args in product(texts, repeat=1 if name in UNARY else 2)]
    rows = "".join("\t".join([name, *args]) + "\n" for name, args in cases)
    results = subprocess.check_output([native], input=rows, text=True, timeout=60).splitlines()
    expected = [(name, args, json.loads(value))
                for (name, args), value in zip(cases, results, strict=True)]
    replay(module, roots, [
        (roots.index(name), " ".join("str:" + a.encode().hex() for a in args), value)
        for name, args, value in expected
    ])
    subprocess.run(["node", "--input-type=module", "-e", """
        import assert from "node:assert/strict";
        import { readFileSync } from "node:fs";
        import { pathToFileURL } from "node:url";
        const api = await import(pathToFileURL(process.argv[1]));
        for (const [name, args, expected] of JSON.parse(readFileSync(0, "utf8"))) {
            assert.strictEqual(api[name](...args), expected, JSON.stringify([name, ...args]));
        }
    """, module], input=json.dumps(expected), text=True, check=True, timeout=60)
    for edit, document, diagnostic in _mutations(llbc.read_bytes()):
        reject(temp, f"text-expression-{edit}", document, diagnostic)
