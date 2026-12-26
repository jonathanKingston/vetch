"""Check the Web IDL projection and reject a deliberately mismatched Rust ABI."""
from pathlib import Path
import json
import subprocess
import sys

from test_validation import require_rejection


def main():
    emitter, reference, llbc, bindings_path, idl_path = map(Path, sys.argv[1:])
    bindings = json.loads(bindings_path.read_text())
    idl = json.loads(idl_path.read_text())
    # Snapshot storage belongs to TodoMVC, and the callback constructors take the
    # application's state type, which js-dom's `callbacks!` names. Every other
    # js-dom contract has a generated binding.
    application = {"dom_read_json", "dom_write_json", "dom_event_function", "dom_timer_function",
                   "dom_fetch_function"}
    checked_dom = {
        name: signature for name, signature in bindings["host_signatures"].items()
        if name not in application
    }
    for name in sorted(idl.keys() | checked_dom.keys()):
        if idl.get(name) != checked_dom.get(name):
            raise SystemExit(f"Generated signature for {name} disagrees with the checked host contract")
    print("Generated Web IDL signatures match the checked DOM host contract.")

    bindings["host_signatures"]["dom_hash"][1] = "bool"
    bad_bindings = bindings_path.with_name("bad-dom-bindings.json")
    bad_bindings.write_text(json.dumps(bindings))
    for compiler, message in [(emitter, "no reviewed host authority for these bindings"),
                              (reference, "host signature disagrees")]:
        output = bindings_path.with_name(f"bad-dom-{compiler.name}.mjs")
        result = subprocess.run([compiler, llbc, output, bad_bindings], text=True, capture_output=True)
        require_rejection(result, compiler.name, diagnostic=message)
        if output.exists() or output.with_suffix(".d.mts").exists():
            raise SystemExit(f"{compiler.name} published a mismatched DOM host signature")
    print("Both compilers rejected changing a checked DOM text result to bool.")


if __name__ == "__main__":
    main()
