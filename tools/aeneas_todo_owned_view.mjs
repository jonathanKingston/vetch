// Replay the pinned String view representation and conditional source proof.
import { llbcDecls } from './llbc.mjs';
import assert from 'node:assert/strict';
import { spawnSync } from 'node:child_process';
import { createHash } from 'node:crypto';
import { existsSync, mkdtempSync, readFileSync, writeFileSync } from 'node:fs';
import { tmpdir } from 'node:os';
import { dirname, join, resolve } from 'node:path';
import { fileURLToPath } from 'node:url';
import { requireLeanRejection, requireLeanSuccess, requireProcessSuccess } from './lean_rejection.mjs';

const args = process.argv.slice(2);
assert.equal(args.length, 8, 'usage: aeneas_todo_owned_view.mjs STAGE LEAN CHECKED LLBC MOUNT_RECEIPT BUNDLE RUSTC AENEAS_SOURCE_CHECKOUT');
const [stage, lean, checked, llbc, priorReceipt, bundle, rustc, aeneasSource] = args.map(path => resolve(path));
const root = fileURLToPath(new URL('..', import.meta.url));
const out = mkdtempSync(join(tmpdir(), 'aeneas-todo-owned-view-'));
console.log(out);
const read = file => readFileSync(file, 'utf8');
const json = file => JSON.parse(read(file));
const sha = file => createHash('sha256').update(readFileSync(file)).digest('hex');
const write = (name, data) => writeFileSync(join(out, name), data);
const retained = json(priorReceipt);
assert.equal(retained.complete, true);
assert.equal(retained.revision, '568d3517ae794ec9b94547e3fe9b5fc78da3ec05');
const leanSource = join(checked, 'TodoDom.lean');
const inputs = Object.fromEntries(Object.entries({
  llbc, lean, leanSource, leanObject: join(checked, 'TodoDom.olean'), exporter: join(stage, 'ExportAeneasScalar.olean'),
}).map(([key, file]) => [key, sha(file)]));
for (const [key, digest] of Object.entries(inputs)) assert.equal(digest, retained.inputs[key], key);
const target = join(dirname(priorReceipt), 'source-target.json');
assert.equal(json(target).llbc_sha256, inputs.llbc);
assert.equal(json(target).lean_sha256, inputs.leanSource);

const rustSource = join(root, 'tools/fixtures/aeneas-owned-view.rs');
const fixture = join(root, 'tools/fixtures/AeneasTodoOwnedView.lean');
const charon = join(bundle, 'charon');
const aeneas = join(bundle, 'aeneas');
const report = { complete: false, commands: [], inputs: { ...inputs, target: sha(target), rustSource: sha(rustSource),
  fixture: sha(fixture), charon: sha(charon), aeneas: sha(aeneas), rustc: sha(rustc), priorReceipt: sha(priorReceipt) } };
const save = () => write('report.json', JSON.stringify(report, null, 2) + '\n');
const env = { ...process.env, LEAN_PATH: [out, checked, stage, process.env.LEAN_PATH].filter(Boolean).join(':') };
const kernel = ['-j1', '-M4096', '-DElab.async=false', '-DwarningAsError=true', '--root=' + out];
function invoke(label, command, argv) {
  const result = spawnSync(command, argv, { cwd: out, env, encoding: 'utf8', timeout: 120_000, maxBuffer: 16 * 1024 * 1024 });
  for (const stream of ['stdout', 'stderr']) write(label + '.' + stream, result[stream] ?? '');
  report.commands.push({ label, command, argv, status: result.status, signal: result.signal, error: result.error?.message });
  save();
  return result;
}
function run(label, command, argv) {
  const result = invoke(label, command, argv);
  requireProcessSuccess(result, label);
  return result.stdout;
}
report.revision = run('revision', 'git', ['-C', root, 'rev-parse', 'HEAD']).trim();
assert.equal(run('charon-version', charon, ['version']).trim(), '0.1.343 (bea3fcc27f625ee05ffe2a1acd1d761e8d2f32b9)');
assert.equal(run('aeneas-version', aeneas, ['-version']).trim(), 'aeneas nightly-2026.12.21-6aaefc2');
assert.match(run('rust-version', rustc, ['-Vv']), /commit-hash: 739adecd444342128b4ef32cbbd8352856cb1651/);
const sysroot = run('rust-sysroot', rustc, ['--print', 'sysroot']).trim();
const rustLibrary = join(sysroot, 'lib/rustlib/src/rust/library/alloc/src/string.rs');
assert.match(read(rustLibrary),
  /pub const fn as_str\(&self\) -> &str \{[\s\S]{0,250}str::from_utf8_unchecked\(self\.vec\.as_slice\(\)\)/);
const pin = '7d2dc3990a5947c7769da8ef5e16c028fc49b592';
const builtin = run('pinned-builtin-map', 'git', ['-C', aeneasSource, 'show', pin + ':src/extract/ExtractBuiltinLean.ml']);
assert.match(builtin, /mk_type "alloc::string::String" "String"/);
assert.doesNotMatch(builtin, /String[^"\n]*::as_str|alloc\.string\.String\.as_str/);
const repr = run('pinned-borrowed-representation', 'git', ['-C', aeneasSource, 'show',
  pin + ':backends/lean/Aeneas/Std/StringDef.lean']);
assert.match(repr, /def Str := Slice U8/);
report.provenance = { rustLibrary: sha(rustLibrary), aeneasSource: pin };
run('native-build', rustc, ['--edition=2024', '-C', 'overflow-checks=on', '--test', rustSource, '-o', join(out, 'native')]);
assert.match(run('native', join(out, 'native'), []), /3 passed; 0 failed/);

function extract(crate, file, extra = []) {
  return run('extract-' + crate, charon, ['rustc', '--preset=aeneas', '--sysroot=default', '--no-dedup-serialized-ast',
    ...extra, '--dest-file=' + join(out, file), '--', '--crate-name=' + crate, '--crate-type=lib',
    '--edition=2024', '-C', 'overflow-checks=on', rustSource]);
}
extract('owned_view', 'OwnedView.llbc');
extract('included_method', 'IncludedMethod.llbc', ['--include=alloc::string::_::as_str']);
run('translate-opaque', aeneas, ['-backend', 'lean', join(out, 'OwnedView.llbc'), '-dest', out, '-namespace', 'OwnedViewSource']);
const explicit = invoke('translate-included-method', aeneas,
  ['-backend', 'lean', join(out, 'IncludedMethod.llbc'), '-dest', out, '-namespace', 'IncludedMethodSource']);
assert.equal(explicit.error, undefined);
assert.equal(explicit.signal, null);
assert.equal(explicit.status, 1);
assert.match(explicit.stdout + explicit.stderr, /Could not translate the body of function 'alloc::string::\{alloc::string::String\}::as_str/);
assert.match(explicit.stdout + explicit.stderr, /alloc\/src\/raw_vec\/mod\.rs', lines 635:8-635:16/);
assert.match(read(join(out, 'IncludedMethod.lean')), /def alloc\.string\.String\.as_str[^\n]*:= do\n  sorry/);
report.extraction = Object.fromEntries(['OwnedView.llbc', 'OwnedView.lean', 'IncludedMethod.llbc', 'IncludedMethod.lean']
  .map(file => [file, sha(join(out, file))]));

const functions = document => llbcDecls(document.translated.fun_decls).filter(Boolean);
const named = (document, name) => functions(document).find(fn => fn.item_meta.name.Untagged.elem.Ident?.[0] === name);
const method = document => functions(document).find(fn => fn.item_meta.diagnostic_item === 'string_as_str');
const ownerDecl = fresh => {
  const decl = method(fresh);
  const [input] = decl.signature.inputs;
  const borrow = type => type.Untagged.Ref;
  const [region, owner, mutability] = borrow(input);
  const [returnedRegion, view, returnedMutability] = borrow(decl.signature.output);
  assert.equal(decl.body, 'Opaque');
  assert.equal(decl.item_meta.is_extern, false);
  assert.equal(decl.item_meta.is_local, false);
  assert.deepEqual(decl.src.InherentImpl.self_ty, owner);
  assert.deepEqual(region, { Var: { Free: 0 } });
  assert.deepEqual(returnedRegion, region);
  assert.equal(mutability, 'Shared');
  assert.equal(returnedMutability, 'Shared');
  assert.equal(view.Untagged.Adt.builtin, 'Str');
  assert.deepEqual(decl.generics.regions, [{ index: 0, name: null, variance: 'Invariant', mutability: 'Unknown', late_bound: true }]);
  return decl;
};
const original = json(llbc);
const fresh = json(join(out, 'OwnedView.llbc'));
const restored = json(join(out, 'IncludedMethod.llbc'));
assert.equal(fresh.has_errors, false);
assert.equal(restored.has_errors, false);
assert(method(restored).body.Structured);
assert.equal(method(restored).item_meta.diagnostic_item, 'string_as_str');
const freshDecl = ownerDecl(fresh);
const originalDecl = ownerDecl(original);
report.declarations = { fresh: freshDecl.def_id, todo: originalDecl.def_id,
  restored: method(restored).def_id, freshSpan: freshDecl.item_meta.span, todoSpan: originalDecl.item_meta.span };

// Audit the local loan in this specific straight-line caller. The checked
// method signature is the same in the separate, intentionally escaping caller.
function auditProbe(document, functionName) {
  const fn = named(document, functionName);
  assert.deepEqual(fn.signature.output, { Untagged: { Scalar: { Integer: { Unsigned: 'U32' } } } },
    'the checked local view requires an owned scalar return');
  const body = fn.body.Structured;
  const rows = body.body.statements.map(row => row.kind);
  const locate = id => rows.findIndex(row => row.Call?.call.func.Regular.kind.Fun === id);
  const as = locate(method(document).def_id);
  const consume = locate(named(document, 'observe').def_id);
  assert(as >= 0 && consume > as);
  const asCall = rows[as].Call;
  const consumeCall = rows[consume].Call;
  for (const {call} of [asCall, consumeCall]) {
    const [region] = call.func.Regular.generics.regions;
    assert(region.Body < body.bound_body_regions, 'borrow region is outside the body');
  }
  const receiver = asCall.call.args[0].Move.kind.Local;
  const view = asCall.dest.kind.Local;
  const alias = consumeCall.call.args[0].Move.kind.Local;
  const reborrow = local => rows.findIndex(row => row.Assign?.[0].kind.Local === local && row.Assign[1].Ref);
  const borrowed = reborrow(receiver);
  const aliased = reborrow(alias);
  const owner = rows[borrowed].Assign[1].Ref.place.kind.Projection[0].kind.Local;
  assert.equal(body.locals.locals.find(local => local.index === owner).name, 'owner');
  assert.equal(rows[borrowed].Assign[1].Ref.kind, 'Shared');
  const metadata = rows[borrowed].Assign[1].Ref.ptr_metadata.Const.Untagged;
  assert.equal(metadata.ty.Untagged.Adt.builtin, 'Tuple');
  assert.deepEqual(metadata.kind.Adt, [null, []]);
  const shared = rows[aliased].Assign[1].Ref;
  assert.equal(shared.kind, 'Shared');
  assert.deepEqual(shared.place.kind.Projection.map(part => part.kind?.Local ?? part), [view, 'Deref']);
  const fatPointer = shared.ptr_metadata.Read;
  assert.deepEqual(fatPointer.kind.Projection.map(part => part.kind?.Local ?? part), [view, 'PtrMetadata'],
    'the reborrow must retain the exact view metadata');
  assert.deepEqual(fatPointer.ty.Untagged.Scalar, { Integer: { Unsigned: 'Usize' } });
  assert(borrowed < as && as < aliased && aliased < consume);
  const events = (event, local) => rows.flatMap((row, index) => row[event] === local ? [index] : []);
  const storage = [receiver, view, alias, owner].map(local => {
    const ends = events('StorageDead', local);
    assert.equal(ends.length, 1, 'loan storage must end exactly once');
    const starts = events('StorageLive', local);
    assert.equal(starts.length, local === owner ? 0 : 1);
    return {local, start: starts[0], end: ends[0]};
  });
  const [receiverLife, viewLife, aliasLife, ownerLife] = storage;
  assert(receiverLife.start < borrowed && viewLife.start < as && aliasLife.start < aliased);
  assert(as < receiverLife.end && receiverLife.end < aliased);
  assert(consume < aliasLife.end && aliasLife.end < viewLife.end && viewLife.end < ownerLife.end,
    'the view must end before its owner');
  const ownerUnwind = [asCall, consumeCall].map(call => call.on_unwind.statements.map(row => row.kind));
  for (const path of ownerUnwind) {
    assert(path.some(row => row.StorageDead === owner));
    assert.equal(path.at(-1), 'UnwindResume');
  }
  return {as, consume, owner, view, aliased, storage};
}
const loan = auditProbe(fresh, 'probe');
const escaping = named(fresh, 'escaping').signature;
assert.deepEqual(escaping.output.Untagged.Ref[0], escaping.inputs[0].Untagged.Ref[0]);
assert.throws(() => auditProbe(fresh, 'escaping'), /requires an owned scalar return/);
const badLifetime = structuredClone(fresh);
const body = named(badLifetime, 'probe').body.Structured.body.statements;
const end = body.findIndex(row => row.kind.StorageDead === loan.owner);
body.splice(loan.consume, 0, ...body.splice(end, 1));
assert.throws(() => auditProbe(badLifetime, 'probe'), /view must end before its owner/);
const wrongMetadata = structuredClone(fresh);
const alias = named(wrongMetadata, 'probe').body.Structured.body.statements[loan.aliased].kind.Assign[1].Ref;
alias.ptr_metadata.Read.kind.Projection[0].kind.Local = loan.owner;
assert.throws(() => auditProbe(wrongMetadata, 'probe'), /retain the exact view metadata/);
report.loan = loan;

run('compile-genuine-source', lean, [...kernel, '-o', join(out, 'OwnedView.olean'), join(out, 'OwnedView.lean')]);
write('AeneasTodoOwnedView.lean', read(fixture));
const proof = invoke('conditional-source-callee-bytes', lean, [...kernel, join(out, 'AeneasTodoOwnedView.lean')]);
requireLeanSuccess(proof, 'conditional String view', 'Checked the exact fresh and unchanged callers of opaque String::as_str');
for (const claim of ['canonical_view_accepted', 'checked_view_exact_bytes', 'canonical_unicode_and_nul_bytes',
  'canonical_empty_bytes', 'dropping_nul_refuses', 'invalid_utf8_refuses', 'overwide_owner_refuses', 'probe_refines',
  'prefix_failure_skips_view', 'view_failure_skips_consumer', 'consumer_failure_skips_final_addition',
  'restore_first_title_failure', 'add_view_failure_skips_model_update'])
  assert.match(proof.stdout, new RegExp("^'AeneasTodoOwnedView." + claim + "' ", 'm'));

const changedBytes = read(fixture).replace('[195, 169, 0, 240, 159, 166, 128]', '[195, 169, 240, 159, 166, 128]');
assert.notEqual(changedBytes, read(fixture));
write('ForgedByteView.lean', changedBytes);
const wrongBytes = invoke('forged-nul-free-byte-proof', lean, [...kernel, join(out, 'ForgedByteView.lean')]);
assert.match(requireLeanRejection(wrongBytes, 'forged NUL-free view'), /error:[\s\S]*decide[\s\S]*canonical_unicode_and_nul_bytes/);

const base = ['--borrowed-text', '--vector-append', '--private-product-results'];
const shape = ['--private-vector-parameters', '--private-enum-parameters', '--private-optional-u32'];
const later = ['--private-enum-result', '--private-enum-match', '--private-str-literals', '--private-optional-record',
  '--private-optional-u32-match'];
for (const [label, module, sourceName, flags, blocked] of [
  ['probe', 'OwnedView', 'OwnedViewSource.probe', [...base, '--private-optional-record'], 'OwnedViewSource.alloc.string.String.as_str'],
  ['escaping', 'OwnedView', 'OwnedViewSource.escaping', [...base, '--private-optional-record'], 'OwnedViewSource.alloc.string.String.as_str'],
  ['restore', 'TodoDom', 'TodoMvcModel.todo.restore', ['--source-target64', target, llbc, leanSource, ...base, ...shape,
    '--private-vector-length', ...later, '--private-vector-index'], 'TodoMvcModel.alloc.string.String.as_str'],
  ['on_event', 'TodoDom', 'TodoMvcModel.on_event', [...base, ...shape, ...later], 'TodoMvcModel.alloc.string.String.as_str'],
]) {
  const file = label + '-probe.lean';
  const options = [module, sourceName, label + '.json', label + '.lean', label + '.json', '--closed-calls', ...flags];
  write(file, ['import ' + module, 'import ExportAeneasScalar', 'open Lean Elab Command', 'run_cmd do',
    '  let env ← getEnv', '  let code ← liftIO (AeneasExport.fromEnvironment env [' + options.map(s => JSON.stringify(s)).join(', ') + '])',
    '  unless code == 0 do throwError "unexpected exporter response"', ''].join('\n'));
  const rejection = invoke('export-' + label, lean, [...kernel, join(out, file)]);
  assert.equal(requireLeanRejection(rejection, label).trimEnd(),
    join(out, file) + ':4:0: error: source has no unfolding theorem: ' + blocked);
  assert(!existsSync(join(out, label + '.json')) && !existsSync(join(out, label + '.lean')));
}
report.complete = true;
save();
console.log('Conditional borrowed String view, checked bytes and loans, pinned body failure, and unchanged refusals passed.');
