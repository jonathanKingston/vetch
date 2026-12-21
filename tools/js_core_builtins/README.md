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

This is not a TodoMVC certificate. The rendered JS bundle still refuses.
In the raw Result helper, the dense keys array's length and index-zero read
are checked when the optional raw module is supplied. Array growth, length
writes, and accesses to absent slots remain outside this subset. The full
helper still needs a model of the string well-formedness check.
