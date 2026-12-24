# Checked LLBC host capabilities

The caller supplies an authorized generated BrowserBoundary bindings table.
`llbc_host_capabilities::resolve` checks the source declarations against that
table. It validates the exact source nominal IDs, Rust ABI and readonly region
binders, parameter and result schemas, and authorized module exports. The
standalone resolver reports these declarations and schema witnesses. Shared
compilation also validates call sites, cleanup effects and the public ABI.

The schema resolver uses the shared String, Vec and Option declaration
selectors. It resolves the real `dom_read_json` schema as
`text -> ?{version:u32,next_id:u32,tasks:[{id:u32,completed:bool,title:text}]}`.
The declaration fixture retains all 28 browser import declarations and their
generated table with hashes and provenance.

## Reviewed static text imports

The primitive LLBC path accepts the exact bytes of
[`counter-host-bindings.json`](../counter-host-bindings.json) with
`--host-bindings`. That companion pins the crate, both Rust signatures and
the two reviewed browser export names. The original `bindings.json` stays
unchanged and has no authority to specify those types. The focused check
compares both import maps. A new mapping requires a reviewed policy and
compiler rebuild. The declaration-only resolver, wire, external and Aeneas
paths do not use this policy.

The resolver checks the actual opaque Rust declarations, independent shared
input regions, and builtin `&'static str` result. It checks the local text
place annotations before Core erases their nominal IDs and regions. The
ordinary LLBC compiler handles literals, borrows, calls and cleanup. The
JavaScript CLI uses `backend_js::lower_unit_with_checked_text_imports` to
validate each returned string slice as a primitive, well-formed string
within the existing UTF-8 byte limit. Other primitive results retain their
usual trusted host contract. The setter has a void return and can throw.
The module loader and host code remain trusted.

[`verify_shared_counter_host.mjs`](../tools/verify_shared_counter_host.mjs)
compares native and Core traces with generated code using a controlled host.
It checks repeatable bytes, errors, reentry and exact admission refusals.
No Lean proof covers this path.

## Optional wire views

The explicit `--host-bindings BINDINGS.json --wire-views` mode authorizes the
checked producer contract for structural Option results. Core represents them
with a private nominal identity. Oxc checks for exact null and reads `.value`
once inside the Some arm. Shared local borrows and same-record dereference
reborrows carry that identity. The current source path admits one-level bool and
u32 field observations. Each field read is an ordered host operation, so a
getter can throw the original exception or be skipped by a branch. The producer
owns its normalization checks.

Wire views require the authorized producer, exact standard Option shape,
matching local types, shared loans and bounded body regions. The source path
refuses wire construction, mutable access and ordinary public wire signatures.
A private Rust callee may consume one matching local shared wire loan with an
exact readonly region instantiation and an owned return. Nested vector views,
storage of owned structural payloads and their cleanup, and the shared full
TodoMVC app remain open.

Fresh pinned source fixtures compare native Rust, Core and emitted JavaScript.
Separate tests run the actual checked browser producer and observe getters after
normalization. The Lean models check the small identity and effect-order rules.
