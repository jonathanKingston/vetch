# Lower a dependency closure and a byte array builder

```sh
bash tools/compile_crate.sh "$BUNDLE" examples/llbc-byte-builder examples/llbc-byte-builder/bindings.json target/mono/builder.mjs
node examples/llbc-byte-builder/check.mjs target/mono/builder.mjs
```

The compiler follows the monomorphic generic-array and typenum bodies
from the entry. It derives capacity from Charon's byte layout, follows
the specialized closure by its receiver type and represents borrowed
mutable fields as slots. The narrow MaybeUninit model uses empty array
slots and checks initialization before producing a Uint8Array. This
supports the byte builder from generic-array 0.14.7, without modeling
arbitrary memory, destructors, or pointer provenance.
