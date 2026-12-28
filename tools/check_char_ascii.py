"""Check the shared scalar function after the JS wrapper decodes a char.

Run python3 tools/check_char_ascii.py "$AENEAS_DIR" after the compact build.
"""

import json
import subprocess

from byte_iterator_proof import ROOT, run
from verify import extract_fixture


def emit(bundle, emitter, env, folder):
    bindings = folder / "ascii.json"
    bindings.write_text(json.dumps({"export_only": ["ascii"]}))
    for name, flags, width in (("module", (), 8), ("wasm", ("--target=wasm32-unknown-unknown",), 4)):
        llbc = extract_fixture(name, bundle, env, folder, ROOT / "tools/char_ascii.rs",
                               rust_flags=flags, start_from=("ascii",))
        data = json.loads(llbc.read_bytes())
        if (data["has_errors"] is not False
                or data["translated"]["target_information"][0]["value"]["target_pointer_size"] != width):
            raise ValueError(f"invalid {name} character extraction")
        subprocess.run([emitter, llbc, folder / f"{name}.mjs", bindings], env=env, check=True)

    module = (folder / "module.mjs").read_bytes()
    if module != (folder / "wasm.mjs").read_bytes():
        raise ValueError("target-dependent ASCII scalar output")
    # JsCore does not model the wrapper's codePointAt. Retain the surrounding
    # bytes so Lean can check that the scalar helper is part of this module.
    marker = b"function $s5_kernel("
    if module.count(marker) != 1 or module.count(b"$s5_kernel(") != 2:
        raise ValueError("expected one ASCII scalar helper and its call")
    start = module.index(marker)
    end = module.index(b"\n}\n", start) + 3
    scalar = module[start:end]
    if scalar.count(b"127") != 1:
        raise ValueError("expected one ASCII threshold")
    (folder / "prefix.mjs").write_bytes(module[:start])
    (folder / "scalar.mjs").write_bytes(scalar)
    (folder / "suffix.mjs").write_bytes(module[end:])
    (folder / "changed.mjs").write_bytes(scalar.replace(b"127", b"126"))


if __name__ == "__main__":
    run(emit, "AsciiScalar", ("all_characters", "changed_boundary", "Bitmap.guarded"), __doc__)
