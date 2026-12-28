# JsCore built-in checks

Run `bash tools/js_core_builtins/check.sh` with the repository Lean toolchain
and Node. Optionally pass an absolute path to a compact `todo-dom.mjs` to
exercise its actual emitted Result guard prefix.

The parser admits only the exact unshadowed one-argument calls. It rejects
computed aliases, lexical rebinding, direct writes and unrelated methods.
It assumes the host has not replaced the intrinsics and does not model proxies.
`Array.isArray` tests the modeled value's array brand. `Object.keys` is modeled
for ordinary records with own enumerable string data properties. Canonical
array indices sort first, in numeric order; the other keys retain insertion
order. Input descriptors and symbols are not modeled, and unsupported kinds
remain stuck instead of pretending they have no keys.

The Result guard reads the keys array's length and its first slot. The
tests compare Node and Lean on one-key objects and on empty and two-key
objects. Supply the optional raw module to check the generated prefix.
Length writes and growth are outside this subset. The check covers the
guard prefix only. It does not certify the complete TodoMVC application.
