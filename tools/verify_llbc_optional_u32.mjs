import { llbcDecls } from './llbc.mjs';
import assert from 'node:assert/strict';
import { spawnSync } from 'node:child_process';
import { existsSync, mkdtempSync, readFileSync, writeFileSync } from 'node:fs';
import { join } from 'node:path';
import { pathToFileURL } from 'node:url';
import { requireLeanRejection, requireProcessSuccess } from './lean_rejection.mjs';

const [emitter, check, llbc, native, stage, tsc] = process.argv.slice(2);
assert(tsc, 'expected OXC CORE-CHECK INPUT.llbc NATIVE STAGE TSC');
const directory = mkdtempSync(join(stage, 'optional-u32-'));
const roots = ['owned_editing', 'owned_zero', 'owned_max', 'owned_some'];
function manifest(label, names) {
  const path = join(directory, label + '.json');
  writeFileSync(path, JSON.stringify({
    roots: names, exports: names.map((name, index) => ({ name, function: index })),
    boundary: 'checked_rust_scalars',
  }));
  return path;
}
const unit = manifest('unit', roots);
const output = join(directory, 'unit.mjs');
const compile = (input, bindings, path) =>
  spawnSync(emitter, ['llbc', input, bindings, path], { encoding: 'utf8' });
const translation = compile(llbc, unit, output);
requireProcessSuccess(translation, 'Option<u32> owned field');
assert.equal(translation.stdout, '');
assert.equal(translation.stderr, '');
const module = await import(pathToFileURL(output));
const maximum = 4294967295;
const input = ['none', 'zero', 'max', '0', '13', String(maximum)].join('\n') + '\n';
const host = spawnSync(native, [], { encoding: 'utf8', input });
requireProcessSuccess(host, 'native Option<u32>');
assert.equal(host.stderr, '');
const reference = spawnSync(check, ['llbc', llbc, unit], {
  encoding: 'utf8', input: `0\n1\n2\n3 0\n3 13\n3 ${maximum}\n`,
});
requireProcessSuccess(reference, 'Core Option<u32>');
assert.equal(reference.stderr, '');
assert.equal(reference.stdout, host.stdout);
const values = [null, {value: 0}, {value: maximum}, {value: 0}, {value: 13}, {value: maximum}];
const expected = values.map(editing => ({ editing }));
assert.deepEqual(host.stdout.trim().split('\n').map(line => JSON.parse(line)), expected);
assert.deepEqual([
  module.owned_editing(), module.owned_zero(), module.owned_max(),
  module.owned_some(0), module.owned_some(13), module.owned_some(maximum),
], expected);
assert(Object.is(module.owned_some(-0).editing.value, -0));
assert.equal(Object.getPrototypeOf(module.owned_zero().editing), Object.prototype);
assert.notEqual(module.owned_zero().editing, module.owned_zero().editing);
assert.throws(() => module.owned_some(0n), {name: 'RangeError', message: 'Expected a Rust u32'});

const expectedDeclaration = [
  'type $Record0 = { "editing": null | { value: number } };',
  'export function owned_editing(): $Record0;',
  'export function owned_zero(): $Record0;',
  'export function owned_max(): $Record0;',
  'export function owned_some(p0: number): $Record0;',
  '',
].join('\n');
assert.equal(readFileSync(join(directory, 'unit.d.mts'), 'utf8'), expectedDeclaration);
const consumer = join(directory, 'consumer.mts');
writeFileSync(consumer, `
import { owned_editing, owned_zero, owned_max, owned_some } from './unit.mjs';
type Editing = { editing: null | { value: number } };
const none: Editing = owned_editing();
const zero: Editing = owned_zero();
const max: Editing = owned_max();
const supplied: Editing = owned_some(42);
const value: number | undefined = supplied.editing?.value;
// @ts-expect-error an optional output uses null for absence
const absent: undefined = none.editing;
// @ts-expect-error the u32 call expects Number
owned_some(0n);
`);
requireProcessSuccess(spawnSync(process.execPath, [
  tsc, '--strict', '--noEmit', '--target', 'ES2022', '--module', 'NodeNext', consumer,
], { encoding: 'utf8' }), 'typecheck Option<u32> declarations');

const source = JSON.parse(readFileSync(llbc, 'utf8'));
function constructor(document, root) {
  const option = llbcDecls(document.translated.type_decls).find(item => item?.item_meta.lang_item === 'Option');
  const selected = llbcDecls(document.translated.fun_decls).find(item => item?.item_meta.name.Untagged.elem?.Ident?.[0] === root);
  const aggregates = selected.body.Structured.body.statements
    .map(statement => statement.kind.Assign?.[1]?.Aggregate)
    .filter(Boolean);
  const aggregate = aggregates.find(value => value[0]?.Adt?.[0]?.id === option.def_id);
  const owner = aggregates.find(value => value[0]?.Adt?.[1] === null);
  assert(aggregate, `${root}: missing pinned Option constructor`);
  assert(owner, `${root}: missing pinned owned record constructor`);
  return { option, aggregate, owner };
}
function refuse(label, diagnostic, input = llbc, root = 'owned_zero') {
  const bindings = manifest(label, [root]);
  const path = join(directory, label + '.mjs');
  const result = compile(input, bindings, path);
  const stderr = `scalar unit refused: ${diagnostic}\n`;
  requireLeanRejection(result, label, stderr);
  assert.equal(result.stdout, '');
  assert.equal(result.stderr, stderr);
  assert(!existsSync(path));
  assert(!existsSync(join(directory, label + '.d.mts')));
}
// Main's generic Option output admits these scalar payloads.
const bare = ['bare_output', 'bare_bool', 'bare_usize'];
const bareOutput = join(directory, 'bare.mjs');
requireProcessSuccess(compile(llbc, manifest('bare', bare), bareOutput), 'bare scalar Option outputs');
const bareModule = await import(pathToFileURL(bareOutput));
assert.deepEqual(bare.map(name => bareModule[name]()), [null, null, null]);
assert.equal(readFileSync(join(directory, 'bare.d.mts'), 'utf8'), [
  'export function bare_output(): null | { value: number };',
  'export function bare_bool(): null | { value: boolean };',
  'export function bare_usize(): null | { value: number | bigint };',
  '',
].join('\n'));

// A copied scalar Option should materialize independent public wrappers.
const copyOutput = join(directory, 'copy.mjs');
requireProcessSuccess(compile(llbc, manifest('copy', ['copied']), copyOutput), 'copied scalar Option');
const copyModule = await import(pathToFileURL(copyOutput));
const pair = copyModule.copied(maximum);
assert.deepEqual(pair, { first: { value: maximum }, second: { value: maximum } });
assert.notEqual(pair.first, pair.second);
assert.equal(readFileSync(join(directory, 'copy.d.mts'), 'utf8'), [
  'type $Record0 = { "first": null | { value: number }; "second": null | { value: number } };',
  'export function copied(p0: number): $Record0;',
  '',
].join('\n'));

const boundary = [
  ['bare_input', 'UnsupportedSignature'],
  ['unsupported_ref', 'record/scalar frontend refuses reference or unsupported type'],
];
for (const [root, diagnostic] of boundary) {
  refuse(root, diagnostic, llbc, root);
}
const mutations = [
  ['some-no-payload', 'Option constructor variant or arity mismatch', ({aggregate}) => {
    aggregate[1].length = 0;
  }],
  ['none-with-payload', 'Option constructor variant or arity mismatch', ({aggregate}) => {
    aggregate[0].Adt[1] = 0;
  }],
  ['invalid-tag', 'Option constructor variant or arity mismatch', ({aggregate}) => {
    aggregate[0].Adt[1] = 19;
  }],
  ['invalid-option-identity', 'invalid standard Option declaration', ({option}) => {
    option.item_meta.diagnostic_item = null;
  }],
  ['unexpected-generic', 'invalid standard Option arguments', ({aggregate}) => {
    aggregate[0].Adt[0].generics.const_generics.push({});
  }],
  ['wrong-payload-type', 'Option constructor payload type mismatch', ({aggregate}) => {
    const constant = aggregate[1][0].Const.Untagged;
    assert.deepEqual(constant.ty.Untagged.Scalar.Integer, { Unsigned: 'U32' });
    constant.ty.Untagged.Scalar.Integer.Unsigned = 'U8';
    constant.kind.Integer.Unsigned[0] = 'U8';
  }],

];
for (const [label, reason, mutate] of mutations) {
  const document = structuredClone(source);
  mutate(constructor(document, 'owned_zero'));
  const input = join(directory, label + '.llbc');
  writeFileSync(input, JSON.stringify(document));
  refuse(label, reason, input);
}
console.log(`LLBC Option<u32>: ${expected.length} native/Core/Oxc comparisons, TypeScript, and ${boundary.length + mutations.length} exact refusals`);


const switchRoots = ['read_editing', 'read_editing_twice'];
const matchManifest = manifest('private-match', switchRoots);
const matchOutput = join(directory, 'private-match.mjs');
const matches = [[false, 0], [false, maximum], [true, 0], [true, 7], [true, maximum]];
const matched = [23, 23, 0, 7, maximum];
const nativeInput = ['read', 'twice'].flatMap(root =>
  matches.map(args => [root, ...args].join(':'))).join('\n') + '\n';
const referenceInput = switchRoots.flatMap((_, index) =>
  matches.map(args => [index, ...args].join(' '))).join('\n') + '\n';
const nativeMatch = spawnSync(native, [], { encoding: 'utf8', input: nativeInput });
requireProcessSuccess(nativeMatch, 'native private Option<u32> switch');
const referenceMatch = spawnSync(check, ['llbc', llbc, matchManifest], {
  encoding: 'utf8', input: referenceInput,
});
requireProcessSuccess(referenceMatch, 'Core private Option<u32> switch');
assert.equal(referenceMatch.stdout, nativeMatch.stdout);
assert.deepEqual(nativeMatch.stdout.trim().split('\n').map(Number), [...matched, ...matched]);
const matchTranslation = compile(llbc, matchManifest, matchOutput);
requireProcessSuccess(matchTranslation, 'Oxc private Option<u32> switch');
const matchModule = await import(pathToFileURL(matchOutput));
for (const name of switchRoots) {
  assert.deepEqual(matches.map(args => matchModule[name](...args)), matched);
  assert(Object.is(matchModule[name](true, -0), -0));
}
assert.equal(readFileSync(join(directory, 'private-match.d.mts'), 'utf8'), [
  'export function read_editing(p0: boolean, p1: number): number;',
  'export function read_editing_twice(p0: boolean, p1: number): number;',
  '',
].join('\n'));

function optionalSwitch(document) {
  const root = llbcDecls(document.translated.fun_decls).find(item => item?.item_meta.name.Untagged.elem?.Ident?.[0] === 'read_editing');
  const dispatch = root.body.Structured.body.statements
    .map(statement => statement.kind.Switch)
    .find(value => value?.data.scrutinee.Discriminant);
  assert(dispatch, 'missing pinned private Option switch');
  const some = dispatch.data.branches.find(([tag]) => tag.Untagged.kind.Discriminant[1] === 1)[1];
  const binding = dispatch.branches[some].statements[1].kind.Assign[1].Use;
  assert(binding[0].Copy, 'pinned Some payload must copy');
  return { dispatch, binding };
}
const badCopy = 'Some arm requires an immediate copy of its u32 payload';
const switchMutations = [
  ['unsupported-some-move', badCopy, ({binding}) => {
    binding[0] = { Move: binding[0].Copy[0] };
  }],
  ['wrong-some-field', badCopy, ({binding}) => {
    binding[0].Copy[0].kind.Projection[1].Field[1] = 1;
  }],
  ['wrong-some-assignment-mode', badCopy, ({binding}) => {
    binding[1] = 'No';
  }],
  ['forged-switch-tag', 'optional record discriminant identity or arm mismatch', ({dispatch}) => {
    dispatch.data.branches[0][0].Untagged.kind.Discriminant[0].id = 1000000;
  }],
];
for (const [label, reason, mutate] of switchMutations) {
  const document = structuredClone(source);
  mutate(optionalSwitch(document));
  const input = join(directory, label + '.llbc');
  writeFileSync(input, JSON.stringify(document));
  refuse(label, reason, input, 'read_editing');
}
console.log(`LLBC private Option<u32> switch: ${matches.length * switchRoots.length} native/Core/Oxc comparisons and ${switchMutations.length} exact refusals`);


const loopRoots = ['loop_editing', 'loop_nested'];
const loopManifest = manifest('loops', loopRoots);
const loopOutput = join(directory, 'loops.mjs');
const loopRows = [
  [false, 0, 0], [true, maximum, 0], [false, 0, 1], [false, maximum, 2],
  [true, 0, 1], [true, maximum, 1], [true, maximum, 2], [true, maximum, 3],
  [true, 13, 4], [false, 13, 5], [true, 13, 9], [false, maximum, 9],
];
const loopExpected = [
  [5, 5, 5, 17, 0, maximum, maximum, 17, 17, 17, 17, 17],
  [5, 5, 23, 23, 0, maximum, maximum, maximum, 13, 23, 9, 23],
];
const loopNative = spawnSync(native, [], {
  encoding: 'utf8',
  input: ['loop', 'nested'].flatMap(root =>
    loopRows.map(args => [root, ...args].join(':'))).join('\n') + '\n',
});
requireProcessSuccess(loopNative, 'native owned Option<u32> loops');
assert.deepEqual(loopNative.stdout.trim().split('\n').map(Number), loopExpected.flat());
const loopReference = spawnSync(check, ['llbc', llbc, loopManifest], {
  encoding: 'utf8',
  input: loopRoots.flatMap((_, index) =>
    loopRows.map(args => [index, ...args].join(' '))).join('\n') + '\n',
});
requireProcessSuccess(loopReference, 'Core owned Option<u32> loops');
assert.equal(loopReference.stdout, loopNative.stdout);
requireProcessSuccess(compile(llbc, loopManifest, loopOutput), 'Oxc owned Option<u32> loops');
const loopModule = await import(pathToFileURL(loopOutput));
for (const [index, name] of loopRoots.entries()) {
  assert.deepEqual(loopRows.map(args => loopModule[name](...args)), loopExpected[index]);
  assert(Object.is(loopModule[name](true, -0, 1), -0));
}
assert.equal(readFileSync(join(directory, 'loops.d.mts'), 'utf8'),
  loopRoots.map(root => `export function ${root}(p0: boolean, p1: number, p2: number): number;\n`).join(''));

function loopSwitch(document, name) {
  const root = llbcDecls(document.translated.fun_decls).find(item =>
    item?.item_meta.name.Untagged.elem?.Ident?.[0] === name);
  function find(block) {
    for (const [position, statement] of block.statements.entries()) {
      const dispatch = statement.kind.Switch;
      if (dispatch?.data.scrutinee.Discriminant) {
        return {block, position, dispatch};
      }
      const children = statement.kind.Loop ? [statement.kind.Loop] : dispatch?.branches ?? [];
      for (const child of children) {
        const match = find(child);
        if (match) return match;
      }
    }
    return undefined;
  }
  const {block, position, dispatch} = find(root.body.Structured.body);
  const arm = tag => dispatch.branches[dispatch.data.branches.find(([value]) =>
    value.Untagged.kind.Discriminant[1] === tag)[1]].statements;
  const some = arm(1);
  const none = arm(0);
  return {block, position, dispatch, some, none,
    subject: dispatch.data.scrutinee.Discriminant,
    payload: some[1].kind.Assign[0],
    binding: some[1].kind.Assign[1].Use};
}
const missing = 'uninitialized record/scalar local';
const marker = kind => ({id: 1000000, kind});
const fakeRead = place => marker({Borrowck: {FakeRead: place}});
const loopMutations = [
  ['loop-forged-tag', 'optional record discriminant identity or arm mismatch', ({dispatch}) => {
    dispatch.data.branches[0][0].Untagged.kind.Discriminant[0].id = 1000000;
  }],
  ['loop-moved-payload', badCopy, ({binding}) => {
    const [copy] = binding;
    binding[0] = {Move: copy.Copy[0]};
  }],
  ['loop-delayed-binding', badCopy, ({some}) => {
    some.unshift(marker({StorageDead: 2}));
  }],
  ['loop-nonlocal-subject', 'optional record matching requires a direct local', ({subject}) => {
    subject.kind = {Projection: [structuredClone(subject), 'Deref']};
  }],
  ['loop-uninitialized-subject', missing, ({block, position, subject}) => {
    block.statements.splice(position, 0, marker({StorageDead: subject.kind.Local}));
  }],
  ['loop-live-payload-destination', 'optional record payload requires a fresh destination',
    ({some, payload}) => {
      some[0].kind.StorageLive = 2;
      payload.kind.Local = 2;
    }],
  ['loop-none-reads-payload', missing, ({none, payload}) => {
    none.unshift(fakeRead(payload));
  }],
  ['loop-entry-reads-back-edge-payload', missing, ({block, position, some, payload}) => {
    const lifetime = some.findIndex(statement => statement.kind.StorageDead === payload.kind.Local);
    assert(lifetime >= 0);
    some.splice(lifetime, 1);
    block.statements.splice(position, 0, fakeRead(payload));
  }],
  ['loop-join-reads-some-only-payload', missing, ({block, position, some, payload}) => {
    const lifetime = some.findIndex(statement => statement.kind.StorageDead === payload.kind.Local);
    assert(lifetime >= 0);
    some.splice(lifetime, 1);
    block.statements.splice(position + 1, 0, fakeRead(payload));
  }, 'loop_nested'],
];
for (const [label, reason, mutate, root = 'loop_editing'] of loopMutations) {
  const document = structuredClone(source);
  mutate(loopSwitch(document, root));
  const input = join(directory, label + '.llbc');
  writeFileSync(input, JSON.stringify(document));
  refuse(label, reason, input, root);
}
console.log(`LLBC owned Option<u32> loops: ${loopRows.length * loopRoots.length} native/Core/Oxc comparisons and ${loopMutations.length} exact refusals`);
