# Private closed-record source admission

This branch ports backend #91 (`168d1bb`) separately at `df4e363` on
`f9b5192` (#106 plus owned return codecs). It then reuses planner `06f6853`
and prepared adapter `706931b` with the current original-source typed preflight,
trait/Self/Alias/Opaque guards and public boundary restrictions intact. Core
storage types and semantics are unchanged.

The additional `analyze_for_lowering` policy admits only closed, acyclic private
calls with at most one writable reference, at most one readonly reference, and
scalar arguments/results. A readonly reference requires a writable one. Reference arguments occur in writable/readonly order. Every
loan uses a fresh temporary and reaches its known call through only inert local
scalar preparation and the checked readonly-loan sequence below. Adjacent mutable
reborrows derive from the reserved leaf; parents remain suspended until the call
completes. Formal Free regions and local Body regions are separately checked;
matching integers do not establish a lifetime equivalence. Inherent method paths,
Self identities, safe Rust ABI, region instantiation and unwind cleanup are checked.

A writable reservation may additionally prepare a shared borrow and an immediate
shared dereference-reborrow of one already-constructed, distinct owned flat local.
The local must have one fresh constructor before the reservation. Source origin
identity, rather than different nominal record IDs, establishes distinctness;
the fixture deliberately uses the same `Cell` type for both records. Reference
copies, forks, arbitrary incoming readonly aliases, writable retargeting during
readonly preparation, reconstruction, interposed effects/calls and readonly
parent use after the consuming call refuse. The original owner-epoch guard runs
before every policy step, including reads through retired or dead-owner aliases.
Readonly parameters are a conditional closed-call premise, not a global no-alias
property of Core handles. Public references, callbacks and recursive capability
calls remain refused.

Address-taken records with u32/bool leaves use the existing Core record handles.
For a nested product, the planner checks every field in the nominal path and
rejects cyclic layouts. The live lowerer emits `RecordProject` for its record
steps, retaining child identity and the access of the root handle. Writable
projected loans may start from an owned local or an initialized mutable reference.
Their provenance and construction epoch remain those of the whole storage root.
The disjoint readonly policy continues to require a distinct freshly owned root.

A child value can enter an aggregate through an initialized unborrowed local
move. That move consumes the local in the source plan. Copying or moving out of
a projection, replacing a projected record, and shared projected loans remain
unsupported. The live lowerer emits scalar writes immediately. Reference loops,
drops, the public App ABI, Listener capabilities and vector mutation remain
outside this slice.

`tools/llbc_private_reborrow_fixture.rs` is a genuine small source consumer:
a fresh App-shaped flat record, an explicit mutable borrow/reborrow chain,
and a private TwoPhaseMut inherent call. Its first field write precedes checked
addition. The native observer and fixture-only Core/private-JS observers compare
retained state after overflow without adding a public reference interface.
`tools/verify_llbc_private_reborrow.mjs` uses fresh attempts, strict process/refusal
checks, source/tool/output hashes and report-last publication. Its private export
is test-only; the generated public module remains scalar-only.

`tools/llbc_disjoint_loans_fixture.rs` is the separate actual-source consumer:
a two-phase writable reborrow, followed by a fresh owned local shared borrow and
shared dereference-reborrow, then a known private call. This matches the operand
order observed in the retained full TodoMVC `on_event` declaration, but admits no
public App ABI or composite App storage. Snapshot host wire is unrelated and
remains outside this slice. `tools/verify_llbc_disjoint_loans.mjs` compares both
records in native/Core/private-JS observers, checks the public scalar result,
and rejects same-origin aliases, readonly escape/retirement, phase, metadata,
reinitialization and cleanup mutants with exact exit1 and absent paired outputs.
The original mutable-reborrow fixture and every lifetime control remain separate.

`tools/llbc_nested_loans_fixture.rs` covers both an owned parent and an inherited
mutable parent. Each route takes a projected Model loan, reborrows it, and calls a
private function. The inherited route reads and writes a child field through
the parent after the call. Native Rust, Core and generated JavaScript agree on the
result, stable child identity, unchanged sibling and the write retained before
overflow. The exact unchanged TodoMVC mount uses this loan shape for
`route(&mut app.model)`; its collection, cleanup and host requirements remain
outside the fixture. The small `LlbcProjectedRecord` model checks path composition,
access propagation, a distinct sibling and failure after a write.

No new source or heap preservation theorem is claimed. Existing CoreRecordStorage
and CoreStorageEffects models describe conditional alias/error semantics. Actual
source lifetime/borrow planning, TypeFacts, native array ownership/prototypes,
Oxc output and frontend-to-Core preservation remain open bridges. Passing native,
Core and Node comparisons does not close these obligations. The unchanged
CoreRecordStorage and CoreStorageEffects models are reused;
there is no new theorem connecting this source provenance checker to Core.

## Retained preparation provenance

The following historical material describes `06f6853` and its frozen schema-only
fixtures, not the later actual source cohort above. The public `analyze` API remains
structural preparation; only the stricter checked policy can authorize source
lowering.

# Historical LLBC storage metadata preparation

Current reconstruction: diff-port only original #67 commit
`95853db1e262ccd063c37daa7895b41748d731b2` onto frozen LLBC61
`d44c8fb4dcc54e8dc1f59df7497493c2444ad12a`. The existing TypeVar,
trait-table presence/Alias/Opaque checks and unified original-source preflight
remain unchanged. This checkpoint has light syntax/scope checks only; the tests
below are retained preparation and have not been executed on this port. Original
#64/storage-backend ancestry and actual #69 source lowering are not imported.

At that historical checkpoint the optional library analysis was disconnected.
It emitted no Core or JavaScript and enabled no Rust feature. The legacy decoder retains
its permissive handling of omitted safety/ABI/pointer metadata; strict presence
checks belong only to `llbc_storage_plan::analyze`.

The shared decoder now retains reference region JSON, signature ABI/safety,
call safety and borrow pointer metadata. The planner returns typed nominal
record/local IDs, checked flat places, reference access and region identities,
address-taken local IDs and borrow/callee sites. Region identities are not a
lifetime proof; signature/body region binders are not equated by numeric ID.
Reference argument compatibility compares pointee/access, retaining each region
separately rather than asserting their equality.

The structural slice is local, safe Rust-ABI definitions with closed direct
calls. Nongeneric inherent methods must match their declared Self record.
Region-only parameters are retained; other generic requirements refuse. Records
are flat u32/bool products. Public and returned references, scalar cells, nested
records, whole-record moves/copies, drops, loops and reference-bearing branch
control flow refuse. A `TwoPhaseMut` reservation permits only local scalar `Use`
preparation before its consuming call, plus storage markers and fake reads;
competing borrows, checked arithmetic and writes refuse. This is an intentionally
restricted pattern, not general two-phase borrow semantics.

Pointer metadata must decode as a unit ADT constant with no variant or fields
and a unit-tuple type. Missing/null/unknown metadata refuses planning. Record
field annotations and receiver/dereference shapes are checked against declared
locals/layouts. Private call arity, argument access/pointee, result and trivial
unwind-resume cleanup are checked. Every reachable required definition is visited
by declaration identity; no Rust spelling determines storage eligibility.

The structural plan alone is not a validated executable program.
Allocation timing, complete source move/initialization checking, borrow validity,
call-boundary region substitution, destructor exclusion and actual CFG/lowering
preservation must still be established before source admission. No Core semantic
contract is introduced here. Existing Core storage capabilities do not prove
Rust uniqueness or lifetime validity.

## Evidence and tests

`tests/fixtures/storage-plan/` contains exact selected entries from existing
extractions, explicitly labelled excerpts. `provenance.json` records full input
hashes and selected IDs. The reference-storage source is the archived #57 probe;
the counter input is the previously recorded ordinary update_mut extraction.
No new Rust extraction, native comparison, browser or Lean check is implied by
planning tests. Mutated copies exercise refusals and are synthetic negatives.
The recorded legacy local_call module is retained as an exact generated-byte
control: retained metadata and omitted metadata must both reproduce those bytes.

Targeted tests check actual local Mut/reborrow chains and the actual inherent
method, metadata absence/corruption, ABI/safety, region and signature mismatches,
public reference refusal and unchanged compiler admission. Existing emitter and
shared frontend regression suites remain required for compatibility. No new
Lean theorem is claimed: meaningful future proof work connects accepted source
places and ordered heap-with-error execution to emitted Core, followed by the
separate interpreter/JavaScript/Oxc bridges. Pure Aeneas successful results must
never be used to infer pre-panic writes.

## Owned-local lifetime admission guard

Each address-taken owned record capture retains its local ID and construction
epoch. StorageLive/StorageDead invalidate the active epoch; a later constructor
cannot revive older references. Every field read/write, reborrow, FakeRead and
call operand checks the captured epoch before admission. Formal reference inputs
retain the caller's lifetime contract rather than being confused with local
owner IDs. Constructor positions are epochs only in this straight-line subset;
reference loops and record-valued calls remain refused.

No Lean model covers owner liveness (an earlier standalone LlbcOwnerLiveness
model was removed because it was not tied to the emitter). Core storage
still retains its heap and all earlier writes after failure. The exact formerly
accepted dead-owner mutant must refuse normally with no JS/declaration pair;
all original fixture controls remain, with additional read/write/reborrow/call
and restarted-storage controls.
