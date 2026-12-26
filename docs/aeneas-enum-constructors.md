# Aeneas enum constructors: private TodoMVC slice

This opt-in stage compiles the unchanged `src/todo.rs::new_model` constructor.
It reuses the existing Core enum layout/EnumConstruct operation and numeric enum
result ABI; Core and backend semantics and production defaults are unchanged.

The exporter admits monomorphic Type0 enums with nullary constructors and a
closed, typed `Discriminant Enum U32` instance. It retains constructor identity,
checks distinct full-width tags and selected-module ownership, then emits one
kernel-checked observation fact per constructor. Exact layout bytes remain part
of the complete document certificate. No constructor ordinal is guessed.
Enum-bearing parameters, payload/generic enums, enum operations and matches do
not gain admission. Vec/String operations and the actual TodoMVC `add` Str input
remain gaps. Returning a constructor is not application verification.

`tools/aeneas_todo_constructor.mjs` freshly extracts the actual unchanged Rust
source, checks every observation/callee/source/byte ledger, tests a typed coherent
wrong-tag mutation (byte-only positive then full-source negative), independently
rejects a wrong observation, restores the original artifact, and compares native
Rust, Core and Oxc output plus TypeScript. Its independent nonordinal fixture
uses Rust tags 7,42,u32::MAX, record/branch results and strict boolean boundaries.
Handwritten native files are explicitly test adapters, not compiler output.
Fresh paired-output admission refusals retain the central strict process/fatal
checks. Existing loop adapter histories remain immutable beside a fresh enum-aware
capture; the handwritten U32 decoder explicitly rejects the new enum value case.

Local staged evidence is under
`/Volumes/RemoteWork/codex-rust-js-builds/2026-12-10/aeneas-todo-filter`.
Candidate03 checked actual new_model's six ledgers at the unchanged 4 GiB kernel
budget. Earlier candidate01 compile errors and candidate02 incomplete source
proof remain invalid attempts. The initial wrong Core literal operation was
caught by a Rust test and fixed to EnumConstruct; only that failed test's observed
fragment survives because the retry overwrote its raw log. No full archive of
that failure is claimed. Scanner attempt01 lacked the task TypeScript link;
attempt02 correctly refused final publication when an unrelated new guard branch
changed during the run. Neither is a complete scanner acceptance. Final frozen
source acceptance and exact prior scanner/vector regression receipts are pending.

Kernel-checked source/encoding equalities and small model facts do not establish
Charon/Aeneas extraction preservation, actual Rust/Core/JavaScript preservation,
heap/alias semantics or complete compiler verification. Only standard Lean axioms
are allowed; no custom axioms/sorry, proof-budget increase or skipped gate.
