# Typed U8 switches: scanner dependency

The shared LLBC frontend used by the default compiler checks typed `u8`
integer switches. [The focused test](../tools/verify_llbc_u8_switches.mjs)
uses direct unit emission and the separate feature-gated legacy binary.
The ordinary public-byte checks also run in [the syntax suite](../tools/verify_syntax.py).

The original port used PR95 head `f67540632226e54456d8fc59a9f0429f20f253b2`.
Its controls derive from `2e1afbd`, `4e38f44`, `446c03f` and `30b3fc9` on
baseline `d44c8fb`. It reused Core `UInt::U8`, equality, branches and
the existing backend representation. The scope and receipts below
describe that port.

The single `SwitchPlan::validate` handles original-source preflight and both live
CPS and CFG paths. Unsigned plans carry the validated U8 or U32 kind. Tag width
and declared type must agree with the subject; U8 tags are decimal digits within
0..255. Duplicate values, missing fallback, invalid indices and unselected arms
refuse before CFG filtering, including unreachable source. Existing U32 parsing
and diagnostics are retained; the unsupported-subject diagnostic now lists U8.
Both lowerers create literals/comparisons with the validated kind. Grouped tags
share one arm; extra tests carry the already evaluated subject and local state.
No U8 arithmetic is admitted. Existing initialization checks still use fresh live
state, separate from the discarded type-only preflight environment.

Production control `ad0c844` already handles typed U8 value switches in
`emitter/src/emitter.rs` (integer-switch width selection/tag checks) and bounds U8
constants in its `constant` helper. The valid semantics intended here agree:
0/255 and grouped arms select their branch, all other byte values select the
required default. This statement is from source review, **not** a newly executed
production or native comparison.

`tests/llbc_u8_switches.rs` is synthetic LLBC coverage, derived explicitly from
the existing handbuilt U32 schema. Prepared tests cover both pointer profiles,
all 256 subjects, grouped/returning/default-only arms, valid dead-source byte
identity, malformed tag/range/type/branch metadata in live/dead and loop paths,
real loop local-state transfers and live initializedness. Existing invalid-U8
empty-return and unsupported-usize controls remain; the former fails because
its result is uninitialized. `tests/fixtures/u8-switch/source.rs` is a prepared
Rust extraction/native control, not an extracted artifact or measured output.

Focused acceptance on compiler checkpoint `2e1afbd` passed 77 emitter tests
and separate fresh 2,560-case host64 and 2,560-case genuine Rust-Wasm32 cohorts.
A test-only lint fix produced `4e38f44`; all compiler bytes were unchanged and
strict all-target Clippy passed. Fifty-six live/dead synthetic mutations of fresh
extractions refused with exact normal exit1 and no paired output artifacts;
eight prior output profiles stayed byte-identical. A direct legacy public-byte
comparison refused its existing unsupported owned-value ABI; a separately
attributed public-U32/private-byte Rust bridge checked 256 values per extracted
profile against native/shared/current legacy JS. Those focused receipts remain
separate from historical61 cohorts and from the new durable-controller checks.

The new mandatory `verify_llbc_u8_switches.mjs` stage extracts the durable tools
fixture separately for genuine host64/Wasm32, compares independent native/Wasm,
Core and generated Node results, checks TypeScript, runs the same source cases
through the legacy emitter's public-byte ABI (accepted since `u8` exports were
added; it was refused before) and runs the separate legacy bridge. It runs after the existing
unsigned stage without removing any old command. Its portable assertion adapter
also drives one correctness browser document. Generated modules remain outside
dist. Fresh run directories preserve failed attempts; only a complete profile
pair publishes canonical fixtures, and the completed report is written last.
This is not transactional I/O: the caller requires new completed report bytes,
current controller/imported-helper/input hashes and all four output hashes.
Missing pinned Wasm targets, resource/process failures or stale artifacts fail.
Raw per-command streams/inputs and tool/compiler hashes are retained. The consumed
`dist/scalar.mjs` produced by the preceding complete build is input-hash bound to
its copied bridge runtime. Native/Wasm outputs and the actual rustup-resolved
rustc executable are hashed; both byte and second-u32 step arguments receive
noncoercive boundary checks.

At the original `446c03f` preparation checkpoint, the durable wiring was
**prepared/light-tested only** and had not yet run through Cargo, actual
extraction/native/Wasm/Node/TS/browser or the full gate. That describes the
original preparation state, not the subsequent historical `30b3fc9` acceptance;
see [Repaired-prefix integration](#repaired-prefix-integration) below for that
separate controller/binary/browser cohort and the still-pending new-prefix gate.
Its fixtures and adapters are handwritten validation, never compiler output.
No new theorem or Rust-to-JavaScript preservation claim is made; actual
frontend/TypeFact/native JavaScript/Oxc bridges remain open. Equality/branch
semantics reuse existing Core contracts.

## Repaired-prefix integration

This PR supplies the byte-match dependency used by the unchanged scanner's
newline/hash/space dispatch. Readonly byte-slice types/operations, scanner
frontend admission and its workload checks are separate changes; this PR alone
does not claim scanner compilation. It includes no Core, JavaScript AST/backend,
Aeneas, workload, proof-model or generated-certificate changes.

On this prefix, the three LLBC compiler source files and original U8 controllers
are byte-identical to `30b3fc9`. The sole cherry-pick conflict was the build's
Node list, resolved by adding the U8 test while retaining every existing entry.
The original build bytes are recovered by removing only that entry; existing
verification ASTs are recovered by removing the new stage/browser document and
mechanically inlining the unchanged original unsigned stage. All PR95 proof
files, including its refreshed generated counter artifact, remain byte-identical.

Light checks passed: 26 Node tests across the new U8 and preserved unsigned/byte
controls, 19 Python validation-tooling tests, and shell/Python syntax checks.
The first Python run hit only a sandbox denial creating its mocked fixture
directory; it passed with isolated-worktree write permission. No new local Cargo,
Charon, Lean, Wasm or browser run is claimed. Historical 2,560 host64 and 2,560
genuine Wasm32 cohorts, 256-value/profile legacy bridges and mutations above
remain separately attributed to their original checked compiler/receipt bytes.

Subsequent historical acceptance of `30b3fc9` also covered the durable controller,
its hash-bound compiler binaries and the correctness-browser cohort. Those
accepted results retain their original receipt identities; they are not merely
prepared checks, and they are not a fresh run on this repaired prefix. The
new-prefix full Linux gate remains pending.

Publication is held on PR95 reaching main and a successful unchanged full Linux
gate on the actual combined tree. The new-prefix CI is authoritative; matching
source hashes and old behavioral evidence do not substitute for that gate or
prove the Rust/TypeFact/native-JavaScript/Oxc bridges.
