"""Recheck a real mixed-profile Charon extraction, including corrupt variants."""
import json
from pathlib import Path
import subprocess

from llbc import llbc_decls, llbc_path


def verify(directory, reject):
    root = Path(__file__).resolve().parent.parent
    module = directory / "default/crate.mjs"
    subprocess.run(["node", root / "node_modules/typescript/bin/tsc", "--noEmit", "--strict",
                    "--module", "NodeNext", module.with_suffix(".d.mts")], cwd=root, check=True)
    subprocess.run(["node", "--input-type=module", "-e", """
        import assert from "node:assert/strict";
        const api = await import(process.argv[1]);
        const max = 18446744073709551615n;
        assert.equal(api.narrow(max), 4294967295);
        assert.equal(api.high(max), 4294967295);
        assert.equal(api.shifted(max, 63), 1n << 63n);
        assert.throws(() => api.shifted(1n, 64), /^Error: Rust panic$/);
        assert.equal(api.to_byte(NaN), 0);
        assert.equal(api.to_byte(256), 255);
        assert.equal(api.to_word(Infinity), max);
        assert.equal(api.to_word(-Infinity), 0n);
        assert.equal(api.signed_zero(0), -0);
        assert.equal(api.signed_zero(-0), 0);
        assert.equal(api.update(7, 2, true), 7 ^ 9);
        assert.equal(api.sum_even(4294967295, 3), 4294967294);
        for (const bad of [2, -1n, max + 1n, null, undefined])
          assert.throws(() => api.narrow(bad), TypeError);
        for (const bad of [-1, -0, 1.5, NaN, 2 ** 32, 3n, "3"])
          assert.throws(() => api.update(bad, 2, true), TypeError);
        assert.throws(() => api.update(7, 2, 1), TypeError);
    """, module.resolve().as_uri()], check=True)

    raw = (directory / "crate.llbc").read_bytes()

    # Unreachable generic and payload declarations must not select a new
    # representation for an ordinary scalar export.
    only = directory / "selected.json"
    only.write_text(json.dumps({"export_only": ["increment"], "exports": {"increment": "after"}}))
    selected = directory / "selected.mjs"
    reference = directory / "reference.mjs"
    emitter = root / "target/emitter/debug/llbc-emit-js"
    for name, flags in [(selected, []), (reference, ["--shared"])]:
        subprocess.run([emitter, *flags, directory / "crate.llbc", name, only], check=True, cwd=root)
    for ext in (".mjs", ".d.mts"):
        if selected.with_suffix(ext).read_bytes() != reference.with_suffix(ext).read_bytes():
            raise ValueError(f"unused private declarations changed scalar output {ext}")
    subprocess.run(["node", "--input-type=module", "-e", """
        import assert from "node:assert/strict";
        const api = await import(process.argv[1]);
        assert.deepEqual(Object.keys(api), ["after"]);
        assert.equal(api.after(4294967295), 0);
    """, selected.resolve().as_uri()], check=True)

    doc = json.loads(raw)
    first_type = next(d["Ok"] for d in doc["translated"]["type_decls"] if "Ok" in d)
    first_type["def_id"] += 1
    bad = directory / "noncanonical.llbc"
    bad.write_text(json.dumps(doc))
    reject(bad, "noncanonical type_decls identity", directory / "bindings.json")

    def corrupt(name, target, diagnostic, change):
        doc = json.loads(raw)
        decl, = (d for d in llbc_decls(doc["translated"]["fun_decls"])
                 if d and d["src"] == "Normal" and d["item_meta"]["is_local"]
                 and llbc_path(d["item_meta"]["name"])[-1]["Ident"][0] == target)
        statements = decl["body"]["Structured"]["body"]["statements"]
        change(decl, statements)
        path = directory / f"{name}.llbc"
        path.write_text(json.dumps(doc))
        reject(path, diagnostic, directory / "bindings.json")

    def first(statements, tag):
        return next(s["kind"][tag] for s in statements if tag in s["kind"])

    def wrong_use(_, statements):
        first(statements, "Assign")[1]["Use"][0]["Copy"][0]["ty"] = {"Untagged": {"Scalar": "Bool"}}

    def unchecked_shift(_, statements):
        binary, = [s["kind"]["Assign"][1]["BinaryOp"] for s in statements
                   if "Assign" in s["kind"] and "BinaryOp" in s["kind"]["Assign"][1]]
        binary[0]["Shl"] = "Wrap"

    def abandon_cleanup(_, statements):
        first(statements, "Call")["on_unwind"]["statements"][-1]["kind"] = "Return"

    def missing_result(_, statements):
        result, = [s for s in statements if "Assign" in s["kind"]
                   and s["kind"]["Assign"][0]["kind"] == {"Local": 0}]
        statements.remove(result)

    corrupt("unsafe", "narrow", "invalid procedure ABI", lambda d, _: d["signature"].update(is_unsafe=True))
    corrupt("wrong_use", "narrow", "inconsistent procedure place type", wrong_use)
    corrupt("unchecked_shift", "shifted", "expected checked arithmetic", unchecked_shift)
    corrupt("abandon_cleanup", "update", "unexpected procedure unwind target", abandon_cleanup)
    corrupt("missing_result", "to_byte", "uninitialised local 0", missing_result)
    print("Mixed procedures passed strict declarations, export isolation, boundary probes and six source refusals.", flush=True)
