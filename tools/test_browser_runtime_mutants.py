"""Plant bugs in the scope runtime of dom-checked.mjs and check browser_runtime_diff.mjs catches each one.

Usage: python3 tools/test_browser_runtime_mutants.py <dir>
where <dir> holds dom-checked.mjs and the generated dom-idl.mjs.
"""

import shutil
import subprocess
import sys
import tempfile
from pathlib import Path

# (description, text in the runtime, replacement)
#
# Not planted, because no case can tell them apart: a fired timer left in
# `scope.timers` (clearing a spent handle does nothing), a frame not restored
# after `scopeCall` (callbacks never nest), and a failed `start` that does not
# set `stopped` (dispose has already removed every native), and a fetch whose
# `settle` ignores the deleted key (`dispatch` drops it once stopped).
MUTANTS = [
    ("callbacks still run after stop", "      if (stopped) return;\n      pending.push", "      pending.push"),
    ("a callback can run inside another", "    if (busy) return;\n    busy = true;", "    busy = true;"),
    ("a panic keeps the rest of the queue", "      pending.length = 0;\n", ""),
    ("the queue runs newest first", "pending.shift()", "pending.pop()"),
    ("stop leaves timers", "    for (const clear of scope.timers.values()) clear();\n", ""),
    ("stop leaves listeners",
     "      target[remove](type, native, capture);\n    }\n    scope.listeners = [];",
     "    }\n    scope.listeners = [];"),
    ("removal ignores the capture flag", "|| entry.capture !== capture);", ");"),
    ("each Function handle request makes a new native",
     "  let id = scope.functionIds.get(handler);", "  let id;"),
    ("handles are reused", "const handle = nextHandle++;", "const handle = nextHandle;"),
    ("stop disposes only when unmount succeeds",
     "      scopeCall(scope, () => unmount(app));\n    } finally {\n      dispose();\n    }",
     "      scopeCall(scope, () => unmount(app));\n      dispose();\n    } finally {\n    }"),
    ("an event callback loses its event",
     "event => scope.dispatch((app, id = 0) => handler(app, { raw: id }), event));",
     "event => scope.dispatch((app, id = 0) => handler(app, { raw: id })));"),
    ("an event callback run by a timer gets raw undefined",
     "(app, id = 0) => handler(app, { raw: id })", "(app, id) => handler(app, { raw: id })"),
    ("a fetch callback can be a listener",
     'const native = callback(listener, "event", "timer");',
     'const native = callback(listener, "event", "timer", "fetch");'),
    ("a fetch callback can be a timer",
     'const native = callback(id, "event", "timer");', 'const native = callback(id, "event", "timer", "fetch");'),
    ("stop leaves a fetch running", "timers.set(key, () => controller.abort());", "timers.set(key, () => {});"),
    ("a failed fetch loses its error name",
     "error => settle({ err: { name: errorName(error) } })", 'error => settle({ err: { name: "Error" } })'),
    ("stop runs unmount twice", "    if (stopped) return;\n    stopped = true;\n    try {",
     "    stopped = true;\n    try {"),
]


def main():
    source = Path(sys.argv[1])
    runtime = (source / "dom-checked.mjs").read_text(encoding="utf-8")
    survivors = []
    with tempfile.TemporaryDirectory() as scratch:
        shutil.copy(source / "dom-idl.mjs", Path(scratch) / "dom-idl.mjs")
        for description, before, after in MUTANTS:
            if before not in runtime:
                raise SystemExit(f"mutant no longer applies: {description}")
            (Path(scratch) / "dom-checked.mjs").write_text(runtime.replace(before, after, 1), encoding="utf-8")
            result = subprocess.run(["node", "tools/browser_runtime_diff.mjs", scratch, "300"],
                                    capture_output=True, text=True)
            if result.returncode == 0:
                survivors.append(description)
            elif result.returncode != 1 or "RUNTIME_MODEL_MISMATCH" not in result.stderr.splitlines():
                raise SystemExit(f"{description}: expected a runtime/model difference, "
                                 f"got exit {result.returncode}\n{result.stdout}{result.stderr}")
    if survivors:
        raise SystemExit("runtime mutants not caught: " + "; ".join(survivors))
    print(f"All {len(MUTANTS)} runtime mutants caught.")


if __name__ == "__main__":
    main()
