"""Verify the shared compact wasm32 map and collect guards and updates.

After building the compact profile, run
    python3 tools/check_byte_collect.py "$AENEAS_DIR"
The full gate supplies its own freshly built JsCore directory via --stage.
"""

import json
import subprocess

from byte_iterator_proof import ROOT, run
from verify import extract_fixture
from verify_byte_predicates import _compositions


CLAIMS = ("guard_parse", "tail_ok", "add_parse", "cursor_next", "host_size",
          "byte_file", "word_file", "reserve_byte", "reserve_word",
          "shape", "read_byte", "prefix_step")


# JsCore does not support dynamic writes or for loops. Keep the full
# modules for Lean to check the exact concatenation, including the write.
def parts(folder):
    module = (folder / "wasm-u8.mjs").read_bytes()
    opening = b"function $s12_vectorAppendWithCapacityTrap($s13_vector, $s14_element) {\n"
    closing = b"\t$s13_vector[$s17_tail] = $s14_element;\n\treturn $s13_vector;\n}\n"
    start = module.index(b"function $s8_checkedAddU32(")
    append = module.index(opening, start)
    guard = append + len(opening)
    end = module.index(closing, guard)
    (folder / "prelude.js").write_bytes(module[:start])
    (folder / "add.js").write_bytes(module[start:append])
    (folder / "guard.js").write_bytes(module[guard:end])
    # Fail early on divergent helpers. The kernel also checks this equality.
    helpers = module[:end + len(closing)]
    for ty in ("u8", "u32"):
        module = (folder / f"wasm-{ty}.mjs").read_bytes()
        if not module.startswith(helpers + b"function $s18_kernel("):
            raise ValueError(f"unexpected wasm32 {ty} collect helpers")
        (folder / f"{ty}-kernel.js").write_bytes(module[len(helpers):])


def emit(bundle, emitter, env, folder):
    definitions = dict(_compositions())
    source = folder / "collect.rs"
    source.write_text("\n".join(definitions[f"bytes_collect_{ty}_copy"] for ty in ("u8", "u32")))
    llbc = extract_fixture("wasm", bundle, env, folder, source,
                           rust_flags=("--target=wasm32-unknown-unknown",))
    data = json.loads(llbc.read_bytes())
    if (data["has_errors"] is not False
            or data["translated"]["target_information"][0]["value"]["target_pointer_size"] != 4):
        raise ValueError("invalid wasm32 byte collect extraction")
    for ty in ("u8", "u32"):
        name = f"bytes_collect_{ty}_copy"
        bindings = folder / f"wasm-{ty}.json"
        bindings.write_text(json.dumps({"exports": {name: "collect"}, "imports": {}, "export_only": [name]}))
        output = bindings.with_suffix(".mjs")
        subprocess.run([emitter, llbc, output, bindings], cwd=ROOT, env=env, check=True)
        subprocess.run(["node", "--check", output], cwd=ROOT, env=env, check=True)
    parts(folder)


if __name__ == "__main__":
    run(emit, "ByteCollect", CLAIMS, __doc__, modules=("CoreVectorAppend",))
