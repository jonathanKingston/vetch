import { llbcDecls } from './llbc.mjs';
import assert from 'node:assert/strict';
import { spawnSync } from 'node:child_process';
import { createHash } from 'node:crypto';
import { existsSync, mkdtempSync, readFileSync, writeFileSync } from 'node:fs';
import { join } from 'node:path';
import { pathToFileURL } from 'node:url';
import { requireLeanRejection, requireProcessSuccess } from './lean_rejection.mjs';

const [emit, reference, input, native, parent] = process.argv.slice(2);
assert(parent, 'expected EMIT CORE_REFERENCE FIXTURE.llbc NATIVE STAGE');
const directory = mkdtempSync(join(parent, 'nested-loans-'));
const sha = path => createHash('sha256').update(readFileSync(path)).digest('hex');
const manifest = join(directory, 'unit.json');
writeFileSync(manifest, JSON.stringify({
  roots: ['run', 'run_owned'],
  exports: [{ name: 'run', function: 0 }, { name: 'run_owned', function: 1 }],
  boundary: 'checked_rust_scalars',
}));
const run = (file, args, options = {}) => spawnSync(file, args, { encoding: 'utf8', timeout: 30000, ...options });
const output = join(directory, 'unit.mjs');
const compiled = run(emit, ['llbc', input, manifest, output]);
requireProcessSuccess(compiled, 'nested source emission');
assert.equal(compiled.stdout, '');
assert.equal(compiled.stderr, '');
const declarations = output.replace(/\.mjs$/, '.d.mts');
assert.deepEqual(readFileSync(declarations, 'utf8').split('\n').filter(line => line.startsWith('export ')), [
  'export function run(p0: number, p1: number): number;',
  'export function run_owned(p0: number, p1: number): number;',
]);

const cases = [];
for (const a of [0, 1, 0xfffffffe, 0xffffffff]) {
  for (const b of [0, 1, 0xfffffffe, 0xffffffff]) cases.push([a, b]);
}
let seed = 0x4d223aa9;
const nextWord = () => (seed = (Math.imul(seed, 1664525) + 1013904223) >>> 0);
for (let i = 0; i < 64; i++) cases.push([nextWord(), nextWord()]);
const text = cases.map(row => row.join(' ')).join('\n') + '\n';

const nativeResult = run(native, [], { input: text });
const coreResult = run(reference, [input, manifest], { input: text });
requireProcessSuccess(nativeResult, 'native nested heap observer');
requireProcessSuccess(coreResult, 'Core nested heap observer');
assert.equal(nativeResult.stderr, '');
assert.equal(coreResult.stderr, '');
const expected = nativeResult.stdout.trim().split('\n').map(JSON.parse);
const core = coreResult.stdout.trim().split('\n').map(JSON.parse);
const { privateFunction, functionCount } = core.shift();
assert.equal(expected.length, cases.length);
assert.deepEqual(core, expected);

// The test adds an export for the trusted private representation only.
const code = readFileSync(output, 'utf8');
const kernels = [...code.matchAll(/function ([$\w]+_kernel)\(/g)].map(match => match[1]);
assert.equal(kernels.length, functionCount);
assert(kernels[privateFunction]);
const exposed = join(directory, 'unit-test-only.mjs');
writeFileSync(exposed, code + `\nexport { ${kernels[privateFunction]} as inspectTrusted };\n`);
const module = await import(pathToFileURL(exposed));
for (const [index, [count, delta]] of cases.entries()) {
  const child = [count, false];
  const app = [child, false];
  let outcome;
  let answer;
  try {
    answer = module.inspectTrusted(app, delta);
    outcome = 'ok';
  } catch (error) {
    assert.equal(error?.constructor, Error);
    assert.equal(error.message, 'Rust panic');
    outcome = 'panic';
  }
  assert.equal(app[0], child);
  const after = { outcome, ...(outcome === 'ok' ? { answer } : {}), count: child[0], started: child[1], sibling: app[1] };
  assert.deepEqual(after, expected[index]);
  if (outcome === 'panic') {
    assert.equal(child[0], count);
    assert.equal(child[1], true);
    for (const entry of [module.run, module.run_owned]) assert.throws(() => entry(count, delta), { name: 'Error', message: 'Rust panic' });
  } else {
    assert.equal(child[1], false);
    assert.equal(module.run(count, delta), answer);
    assert.equal(module.run_owned(count, delta), answer);
  }
}
for (const entry of [module.run, module.run_owned]) {
  for (const invalid of ['0', -1, 1.5, 2 ** 32]) {
    assert.throws(() => entry(invalid, 1), { name: 'RangeError', message: 'Expected a Rust u32' });
  }
}

const source = JSON.parse(readFileSync(input, 'utf8'));
function sites(doc) {
  const root = llbcDecls(doc.translated.fun_decls).find(decl => decl?.item_meta.name.Untagged.elem?.Ident?.[0] === 'run_owned');
  const body = root.body.Structured.body.statements;
  const loan = body.find(stmt => stmt.kind.Assign?.[1]?.Ref?.kind === 'Mut');
  const projected = loan.kind.Assign[1].Ref.place;
  const [owner, field] = projected.kind.Projection;
  const construct = body.find(stmt => stmt.kind.Assign?.[0]?.kind.Local === owner.kind.Local);
  const sourceMove = construct.kind.Assign[1].Aggregate[1][0].Move;
  const constructChild = body.find(stmt => stmt.kind.Assign?.[0]?.kind.Local === sourceMove.kind.Local);
  const callIndex = body.findIndex(stmt => stmt.kind.Call);
  return { body, loan, projected, owner, field, construct, constructChild, sourceMove, callIndex };
}
const controls = [
  ['unknown-child', 'unknown nominal field', ({ field }) => { field.Field[1] = 99; }],
  ['wrong-child-shape', 'storage-plan place annotation mismatch', ({ field }) => { field.Field[1] = 1; }],
  ['projected-shared-loan', 'projected storage borrow requires writable access', ({ loan }) => { loan.kind.Assign[1].Ref.kind = 'Shared'; }],
  ['missing-projection-metadata', 'borrow requires explicit unit pointer metadata', ({ loan }) => { delete loan.kind.Assign[1].Ref.ptr_metadata; }],
  ['move-out-of-projection', 'storage plan refuses whole-record moves or copies', ({ body, loan, projected, sourceMove }) => {
    const assignment = { kind: { Assign: [structuredClone(sourceMove), { Use: [{ Move: structuredClone(projected) }, 'Yes'] }] } };
    body.splice(body.indexOf(loan), 0, assignment);
  }],
  ['nested-copy', 'nested record construction requires a local record move', ({ construct, sourceMove }) => {
    construct.kind.Assign[1].Aggregate[1][0] = { Copy: [structuredClone(sourceMove), null] };
  }],
  ['reused-move', 'nested record move requires an initialized unborrowed temporary', ({ body, construct }) => {
    body.splice(body.indexOf(construct) + 1, 0, structuredClone(construct));
  }],
  ['projected-replacement', 'record replacement after borrow or during reservation', ({ body, loan, projected, constructChild }) => {
    const assign = structuredClone(constructChild);
    assign.kind.Assign[0] = structuredClone(projected);
    body.splice(body.indexOf(loan), 0, assign);
  }],
  ['dead-owner-through-child', 'storage reference outlives its owned local', ({ body, loan, owner, callIndex }) => {
    body.splice(callIndex + 1, 0, { kind: { StorageDead: owner.kind.Local } },
      { kind: { Borrowck: { FakeRead: structuredClone(loan.kind.Assign[0]) } } });
  }],
  ['recursive-layout', 'recursive storage record layout', ({ owner, projected }, doc) => {
    const model = llbcDecls(doc.translated.type_decls).find(decl => decl?.def_id === projected.ty.Untagged.Adt.id);
    model.kind.Struct[0].ty = structuredClone(owner.ty);
  }],
];
const refusals = [];
function expectRefusal(label, file, unit, reason) {
  const out = join(directory, label + '.mjs');
  const declarations = out.replace(/\.mjs$/, '.d.mts');
  assert(!existsSync(out) && !existsSync(declarations));
  const result = run(emit, ['llbc', file, unit, out]);
  writeFileSync(join(directory, label + '.stderr'), result.stderr ?? '');
  requireLeanRejection(result, label, 'scalar unit refused: ' + reason);
  assert.equal(result.stdout, '');
  assert.equal(result.stderr.trim(), 'scalar unit refused: ' + reason);
  assert(!existsSync(out) && !existsSync(declarations));
  refusals.push({ label, reason, inputSha256: sha(file), status: result.status, signal: result.signal, pairedAbsent: true });
}
for (const [label, reason, mutate] of controls) {
  const doc = structuredClone(source);
  mutate(sites(doc), doc);
  assert.notDeepEqual(doc, source);
  const file = join(directory, label + '.llbc');
  writeFileSync(file, JSON.stringify(doc));
  expectRefusal(label, file, manifest, reason);
}
const publicManifest = join(directory, 'public-loan.json');
writeFileSync(publicManifest, JSON.stringify({
  roots: ['via_parent'], exports: [{ name: 'via_parent', function: 0 }], boundary: 'checked_rust_scalars',
}));
expectRefusal('public-loan', input, publicManifest, 'storage plan refuses public or returned references');

const inputs = {
  emit, reference, input, native, manifest,
  fixture: new URL('./llbc_nested_loans_fixture.rs', import.meta.url),
  nativeSource: new URL('./llbc_nested_loans_native.rs', import.meta.url),
  referenceSource: new URL('../emitter/examples/nested-loans-reference.rs', import.meta.url),
  guard: new URL('./lean_rejection.mjs', import.meta.url),
};
writeFileSync(join(directory, 'report.json'), JSON.stringify({
  scope: 'Fresh native/Core/Oxc comparisons of closed private scalar-leaf projected record loans.',
  hashes: Object.fromEntries(Object.entries(inputs).map(([id, path]) => [id, sha(path)])),
  outputHashes: { js: sha(output), declarations: sha(declarations) },
  cases, expected, refusals,
}, null, 2) + '\n');
console.log(JSON.stringify({ directory, rows: cases.length, panics: expected.filter(row => row.outcome === 'panic').length, refusals: refusals.length }));
