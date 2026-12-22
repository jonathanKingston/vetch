"""Test named Rust functions passed to the checked host as callbacks."""
import json
import subprocess

from test_validation import require_rejection

EVENT = "fn(&mut state,{raw:u32})"
TIMER = "fn(&mut state)"


def verify_host_callbacks(emitter, llbc, temp):
    bindings = temp / "host_callbacks.json"
    data = {
        "owned_collections": True,
        "readable_locals": True,
        "compact_locals": True,
        "callback_state": "mount",
        "imports": {
            name: ["./host-callbacks-platform.mjs", name]
            for name in ("host_event_function", "host_timer_function")
        },
        "host_signatures": {
            "host_event_function": [[EVENT], "{raw:u32}"],
            "host_timer_function": [[TIMER], "{raw:u32}"],
        },
    }
    (temp / "host-callbacks-platform.mjs").write_text("""
export const handlers = [];
export function host_event_function(handler) {
  handlers.push(handler);
  return { raw: handlers.length };
}
export const host_timer_function = host_event_function;
""")
    source = """
import assert from "node:assert/strict";
import { pathToFileURL } from "node:url";
const url = pathToFileURL(process.argv[1]);
const { mount, handle } = await import(url);
const { handlers } = await import(new URL("./host-callbacks-platform.mjs", url));
const app = mount();
assert.equal(handlers.length, 2);
assert.deepEqual(app.handles.map(handle), [1, 2]);
const [click, tick] = handlers;
assert.equal(typeof click, "function");
click(app, { raw: 7 });
click(app, { raw: 9 });
tick(app);
assert.deepEqual([app.clicks, app.last, app.ticks], [2, 9, 1]);
// Callbacks check what the host passes, as exports do.
assert.throws(() => click(app, 7), /Invalid Rust value/);
assert.throws(() => click({ clicks: 0 }, { raw: 1 }), /Invalid Rust value/);
assert.throws(() => tick(null), /Invalid Rust value/);
assert.deepEqual([app.clicks, app.ticks], [2, 1]);
"""
    for compact in (False, True):
        data.update(readable_locals=compact, compact_locals=compact)
        bindings.write_text(json.dumps(data))
        module = temp / f"host-callbacks-{compact}.mjs"
        subprocess.run([emitter, llbc, module, bindings], check=True)
        subprocess.run(["node", "--input-type=module", "-e", source, module], check=True)

    def reject(label, change):
        wrong = json.loads(json.dumps(data))
        change(wrong)
        bindings.write_text(json.dumps(wrong))
        output = temp / f"wrong-callbacks-{label}.mjs"
        result = subprocess.run([emitter, llbc, output, bindings], text=True, capture_output=True)
        require_rejection(result, label, diagnostic="no reviewed host authority for these bindings")
        if output.exists() or output.with_suffix(".d.mts").exists():
            raise SystemExit(f"{label} published a mismatched callback binding")

    reject("state-absent", lambda d: d.pop("callback_state"))
    reject("state-scalar", lambda d: d.update(callback_state="handle"))
    reject("state-missing", lambda d: d.update(callback_state="missing"))
    reject("wrong-timer", lambda d: d["host_signatures"].update(host_timer_function=[[EVENT], "{raw:u32}"]))
    reject("missing-import", lambda d: d["imports"].pop("host_timer_function"))
    print("Named Rust callbacks reached the host as checked functions in both emit modes. "
          "The emitter rejected callbacks without a record state or with a mismatched contract.")
