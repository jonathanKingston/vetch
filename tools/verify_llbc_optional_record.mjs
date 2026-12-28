import { llbcDecls, llbcTables } from './llbc.mjs';
import assert from 'node:assert/strict';
import { spawnSync } from 'node:child_process';
import { existsSync, mkdtempSync, readFileSync, writeFileSync } from 'node:fs';
import { join } from 'node:path';
import { pathToFileURL } from 'node:url';
import { requireLeanRejection, requireProcessSuccess } from './lean_rejection.mjs';

const [emitter, check, llbc, native, stage] = process.argv.slice(2);
assert(stage, 'expected OXC-EMITTER CORE-CHECK INPUT.llbc NATIVE STAGE');
const directory = mkdtempSync(join(stage, 'optional-record-'));
const manifest = join(directory, 'unit.json');
writeFileSync(manifest, JSON.stringify({
  roots: ['read'], exports: [{ name: 'read', function: 0 }], boundary: 'checked_rust_scalars',
}));
const compile = (input, output, bindings = manifest) =>
  spawnSync(emitter, ['llbc', input, bindings, output], { encoding: 'utf8' });
const source = JSON.parse(readFileSync(llbc, 'utf8'));
const cases = [[false, 0], [false, 4294967295], [true, 0], [true, 1], [true, 4294967295]];
const tokens = cases.map(values => values.join(' '));
const host = spawnSync(native, [], { encoding: 'utf8', input: tokens.join('\n') + '\n' });
requireProcessSuccess(host, 'native Option<Count>');
const expected = host.stdout.trim().split('\n').map(Number);
assert.deepEqual(expected, [23, 23, 0, 1, 4294967295]);
const reference = spawnSync(check, ['llbc', llbc, manifest], {
  encoding: 'utf8', input: tokens.map(line => '0 ' + line).join('\n') + '\n',
});
requireProcessSuccess(reference, 'Core Option<Count>');
assert.equal(reference.stdout, host.stdout);

async function emitAndCompare(input, label) {
  const output = join(directory, label + '.mjs');
  const translation = compile(input, output);
  requireProcessSuccess(translation, label);
  assert.equal(translation.stderr, '');
  const module = await import(pathToFileURL(output));
  assert.deepEqual(cases.map(args => module.read(...args)), expected);
  assert(Object.is(module.read(true, -0), -0));
  assert.throws(() => module.read(1, 7), TypeError);
  assert.equal(readFileSync(join(directory, label + '.d.mts'), 'utf8'),
    'type $Record0 = { "stored": number };\nexport function read(p0: boolean, p1: number): number;\n');
}
await emitAndCompare(llbc, 'original');

function sourceNodes(document) {
  const name = entry => entry?.item_meta.name.Untagged.elem?.Ident?.[0];
  const {fun_decls: functions, type_decls: types} = llbcTables(document.translated);
  const option = types.find(entry => entry?.item_meta.lang_item === 'Option');
  const root = functions.find(entry => name(entry) === 'read');
  const load = functions.find(entry => name(entry) === 'load');
  const body = root.body.Structured.body.statements;
  const match = body.find(statement => statement.kind.Switch).kind.Switch;
  const some = match.branches[1].statements;
  const maker = load.body.Structured.body.statements
    .filter(statement => statement.kind.Assign)
    .map(statement => statement.kind.Assign[1].Aggregate)
    .find(value => value?.[0]?.Adt?.[0]?.id === option.def_id);
  assert(maker, 'Some constructor must be in the live suffix');
  return { option, match, some, maker };
}
function mutate(label, change) {
  const document = structuredClone(source);
  change(sourceNodes(document));
  const input = join(directory, label + '.llbc');
  writeFileSync(input, JSON.stringify(document));
  return input;
}

const reversed = mutate('reversed', ({match}) => {
  match.branches.reverse();
  for (const branch of match.data.branches) branch[1] = 1 - branch[1];
  match.data.branches.reverse();
});
await emitAndCompare(reversed, 'reversed-result');

const tagMismatch = 'optional record discriminant identity or arm mismatch';
const wrongMove = 'Some arm requires an immediate move of its nominal record payload';
const controls = [
  ['wrong-signed-width', 'optional record discriminant requires Isize', ({match}) => {
    match.data.branches[0][0].Untagged.ty.Untagged.Scalar.Integer.Signed = 'I32';
  }],
  ['duplicate-tag', tagMismatch, ({match}) => {
    match.data.branches[1][0].Untagged.kind.Discriminant[1] = 0;
  }],
  ['wrong-nominal-discriminant', tagMismatch, ({match}) => {
    match.data.branches[0][0].Untagged.kind.Discriminant[0].id = 1000000;
  }],
  ['same-arm', 'optional record switch requires distinct arms', ({match}) => {
    match.data.branches[0][1] = 1;
  }],
  ['implicit-fallback', 'optional record switch requires two explicit tags', ({match}) => {
    match.data.fallback = 0;
  }],
  ['wrong-variant-projection', wrongMove, ({some}) => {
    some[1].kind.Assign[1].Use[0].Move.kind.Projection[1].Field[0] = 0;
  }],
  ['non-moving-payload', wrongMove, ({some}) => {
    const use = some[1].kind.Assign[1].Use;
    use[0] = { Copy: [use[0].Move, null] };
  }],
  ['altered-move-mode', wrongMove, ({some}) => {
    some[1].kind.Assign[1].Use[1] = 'No';
  }],
  ['reuse-partially-moved-subject', 'uninitialized record/scalar local', ({some, match}) => {
    some.splice(2, 0, { kind: { Borrowck: { FakeRead: structuredClone(match.data.scrutinee.Discriminant) } } });
  }],
  ['construct-some-without-payload', 'optional record constructor variant or arity mismatch', ({maker}) => {
    maker[1].length = 0;
  }],
  ['forged-option-identity', 'invalid standard Option declaration', ({option}) => {
    option.item_meta.diagnostic_item = null;
  }],
  ['forged-option-discriminant', 'invalid standard Option declaration', ({option}) => {
    option.kind.Enum[1].discriminant.Signed[1] = '7';
  }],
];
for (const [label, reason, change] of controls) {
  const input = mutate(label, change);
  const output = join(directory, label + '.mjs');
  const result = compile(input, output);
  const expected = 'scalar unit refused: ' + reason;
  requireLeanRejection(result, label, expected);
  assert.equal(result.stderr.trimEnd(), expected);
  assert.equal(result.stdout, '');
  assert(!existsSync(output) && !existsSync(join(directory, label + '.d.mts')));
}
console.log(`LLBC Option<Record>: native/Core/Oxc equality, coherent arm reorder, ${controls.length} exact refusals`);


const loopRoots = ['loop_read', 'loop_none_revisits'];
const loopManifest = join(directory, 'loops.json');
writeFileSync(loopManifest, JSON.stringify({
  roots: loopRoots,
  exports: loopRoots.map((name, index) => ({ name, function: index })),
  boundary: 'checked_rust_scalars',
}));
const loopOutput = join(directory, 'loops.mjs');
const maximum = 4294967295;
const rows = [
  [false, 0, 0], [true, maximum, 0], [false, maximum, 1], [false, 0, 4],
  [true, 0, 1], [true, 1, 2], [true, maximum, 3], [true, 17, 4],
];
const loopExpected = [9, 9, 23, 23, 0, 1, maximum, 17];
const calls = (labels) => labels.flatMap(label => rows.map(values => [label, ...values].join(' '))).join('\n') + '\n';
const loopHost = spawnSync(native, [], { encoding: 'utf8', input: calls(['loop', 'revisit']) });
requireProcessSuccess(loopHost, 'native Option<Record> loops');
assert.deepEqual(loopHost.stdout.trim().split('\n').map(Number), [...loopExpected, ...loopExpected]);
const loopReference = spawnSync(check, ['llbc', llbc, loopManifest], {
  encoding: 'utf8', input: calls([0, 1]),
});
requireProcessSuccess(loopReference, 'Core Option<Record> loops');
assert.equal(loopReference.stdout, loopHost.stdout);
requireProcessSuccess(compile(llbc, loopOutput, loopManifest), 'Oxc Option<Record> loops');
const loopModule = await import(pathToFileURL(loopOutput));
for (const root of loopRoots) {
  assert.deepEqual(rows.map(args => loopModule[root](...args)), loopExpected);
  assert(Object.is(loopModule[root](true, -0, 3), -0));
}
const declarations = readFileSync(join(directory, 'loops.d.mts'), 'utf8').split('\n')
  .filter(line => line.startsWith('export'));
assert.deepEqual(declarations, loopRoots.map(root =>
  `export function ${root}(p0: boolean, p1: number, p2: number): number;`));

function loopNodes(document) {
  const named = (entry, name) => entry?.item_meta.name.Untagged.elem?.Ident?.[0] === name;
  const root = llbcDecls(document.translated.fun_decls).find(entry => named(entry, 'loop_read'));
  const other = llbcDecls(document.translated.type_decls).find(entry => named(entry, 'OtherCount'));
  function find(block) {
    for (const [position, statement] of block.statements.entries()) {
      const match = statement.kind.Switch;
      if (match?.data.scrutinee.Discriminant) return {loop: block, position, match};
      const nested = statement.kind.Loop ? [statement.kind.Loop] : match?.branches ?? [];
      for (const child of nested) {
        const found = find(child);
        if (found) return found;
      }
    }
  }
  const found = find(root.body.Structured.body);
  assert(found, 'missing pinned record match in a loop');
  const {loop, position, match} = found;
  const arm = tag => match.branches[match.data.branches.find(([tagValue]) =>
    tagValue.Untagged.kind.Discriminant[1] === tag)[1]].statements;
  const some = arm(1);
  return {
    loop, position, match, some, none: arm(0), subject: match.data.scrutinee.Discriminant,
    destination: some[1].kind.Assign[0], binding: some[1].kind.Assign[1].Use, other,
  };
}
function mutantWrite(expectation, mutator) {
  const document = structuredClone(source);
  mutator(loopNodes(document));
  const file = join(directory, expectation + '.llbc');
  writeFileSync(file, JSON.stringify(document));
  return file;
}
const reorderedLoop = mutantWrite('loop-reordered', ({match}) => {
  match.branches.reverse();
  for (const arm of match.data.branches) arm[1] = 1 - arm[1];
  match.data.branches.reverse();
});
const reorderedOutput = join(directory, 'loop-reordered.mjs');
requireProcessSuccess(compile(reorderedLoop, reorderedOutput, loopManifest), 'Oxc reordered record match');
const reorderedModule = await import(pathToFileURL(reorderedOutput));
assert.deepEqual(rows.map(args => reorderedModule.loop_read(...args)), loopExpected);

const missing = 'uninitialized record/scalar local';
const fakeRead = place => ({ id: 1000000, kind: { Borrowck: { FakeRead: structuredClone(place) } } });
const loopControls = [
  ['loop-some-reads-retired-owner', missing, ({some, subject}) => {
    some.splice(2, 0, fakeRead(subject));
  }],
  ['loop-joined-owner-is-not-definitely-initialized', missing, ({loop, position, subject}) => {
    loop.statements.splice(position + 1, 0, fakeRead(subject));
  }],
  ['loop-none-cannot-read-payload', missing, ({none, destination}) => {
    none.unshift(fakeRead(destination));
  }],
  ['loop-retained-payload-is-not-fresh', 'optional record payload requires a fresh destination',
    ({some, destination}) => {
      const end = some.findIndex(statement => statement.kind.StorageDead === destination.kind.Local);
      assert(end >= 0);
      some.splice(end, 1);
    }],
  ['loop-wrong-nominal-payload', wrongMove, ({binding, other}) => {
    binding[0].Move.ty.Untagged.Adt.id = other.def_id;
  }],
  ['loop-copied-record-payload', wrongMove, ({binding}) => {
    binding[0] = { Copy: [binding[0].Move, null] };
  }],
  ['loop-missing-immediate-storage-live', wrongMove, ({some, destination}) => {
    some[0].kind = { StorageDead: destination.kind.Local };
  }],
  ['loop-wrong-discriminant-type', tagMismatch, ({match, other}) => {
    match.data.branches[0][0].Untagged.kind.Discriminant[0].generics.types[0].Untagged.Adt.id = other.def_id;
  }],
  ['loop-unproved-option-cleanup', 'scalar Core refuses statement/effect', ({some, subject}) => {
    some.splice(2, 0, { id: 1000000, kind: { Drop: {
      place: structuredClone(subject), kind: 'Conditional', fn_ptr: {},
      on_unwind: {statements:[{ kind: 'UnwindResume' }]},
    } } });
  }],
];
for (const [label, reason, change] of loopControls) {
  const input = mutantWrite(label, change);
  const output = join(directory, label + '.mjs');
  const result = compile(input, output, loopManifest);
  const expectedError = 'scalar unit refused: ' + reason + '\n';
  requireLeanRejection(result, label, expectedError);
  assert.equal(result.stderr, expectedError);
  assert.equal(result.stdout, '');
  assert(!existsSync(output) && !existsSync(join(directory, label + '.d.mts')));
}
console.log(`LLBC owned Option<Record> loops: ${rows.length * loopRoots.length} native/Core/Oxc comparisons, reordered arms, and ${loopControls.length} exact refusals`);

const moveRoots = ['relay_read', 'loop_reassign', 'loop_read'];
const moveManifest = join(directory, 'local-moves.json');
writeFileSync(moveManifest, JSON.stringify({
  roots: moveRoots,
  exports: moveRoots.map((name, index) => ({name, function: index})),
  boundary: 'checked_rust_scalars',
}));
const moveCalls = [
  ...cases.map(args => ({root:'relay_read', index:0, native:'relay', args})),
  ...rows.map(args => ({root:'loop_reassign', index:1, native:'reassign', args})),
];
const callLines = key => moveCalls.map(call => [call[key], ...call.args].join(' ')).join('\n') + '\n';
const localNative = spawnSync(native, [], {encoding:'utf8', input:callLines('native')});
requireProcessSuccess(localNative, 'native private Option moves');
const localExpected = localNative.stdout.trim().split('\n').map(Number);
assert.deepEqual(localExpected, [23,23,0,1,maximum,19,maximum,19,19,1,1,1,1]);
const localCore = spawnSync(check, ['llbc', llbc, moveManifest], {encoding:'utf8', input:callLines('index')});
requireProcessSuccess(localCore, 'Core private Option moves');
assert.equal(localCore.stdout, localNative.stdout);
const moveOutput = join(directory, 'local-moves.mjs');
requireProcessSuccess(compile(llbc, moveOutput, moveManifest), 'Oxc private Option moves');
const moveModule = await import(pathToFileURL(moveOutput));
assert.deepEqual(moveCalls.map(({root, args}) => moveModule[root](...args)), localExpected);
assert(Object.is(moveModule.relay_read(true, -0), -0));
assert(Object.is(moveModule.loop_reassign(true, -0, 0), -0));
assert.deepEqual(readFileSync(join(directory, 'local-moves.d.mts'), 'utf8').split('\n')
  .filter(line => line.startsWith('export')), [
  'export function relay_read(p0: boolean, p1: number): number;',
  'export function loop_reassign(p0: boolean, p1: number, p2: number): number;',
  'export function loop_read(p0: boolean, p1: number, p2: number): number;',
]);

function localMoveNodes(document) {
  const named = (entry, name) => entry?.item_meta.name.Untagged.elem?.Ident?.[0] === name;
  const root = llbcDecls(document.translated.fun_decls).find(entry => named(entry, 'loop_reassign'));
  const other = llbcDecls(document.translated.type_decls).find(entry => named(entry, 'OtherCount'));
  const body = root.body.Structured;
  const loop = body.body.statements.find(statement => statement.kind.Loop).kind.Loop;
  const match = loop.statements.find(statement => statement.kind.Switch?.data.scrutinee.Discriminant).kind.Switch;
  const subject = match.data.scrutinee.Discriminant;
  const some = match.branches[match.data.branches.find(([tag]) => tag.Untagged.kind.Discriminant[1] === 1)[1]].statements;
  const index = some.findIndex(statement => {
    const [destination, rvalue] = statement.kind.Assign ?? [];
    return destination?.kind.Local === subject.kind.Local && rvalue.Use?.[0].Move;
  });
  assert(index >= 2, 'missing direct candidate rebinding after the Some move');
  const [destination, {Use:transfer}] = some[index].kind.Assign;
  const src = transfer[0].Move;
  assert.deepEqual(src.ty, subject.ty);
  const flag = body.locals.locals.find(local => local.index > 0 && local.index <= body.locals.arg_count
    && local.ty.Untagged.Scalar === 'Bool');
  assert(flag, 'expected a runtime Boolean in the fresh fixture');
  return {some, index, destination, src, transfer, other, flag};
}
const initializedNone = ({destination}) => ({
  id:1000001,
  kind:{Assign:[structuredClone(destination), {Aggregate:[{Adt:[
    structuredClone(destination.ty.Untagged.Adt), 0, null,
  ]}, []]}]},
});
const liveDestination = 'private Option record move requires a definitely vacant destination';
const localControls = [
  ['option-move-copy', 'private Option record assignment requires a direct local Move', ({transfer,src}) => {
    transfer[0] = {Copy:[src,null]};
  }],
  ['option-move-wrong-nominal-payload', 'private Option record move requires the same nominal type', ({src,other}) => {
    src.ty.Untagged.Adt.generics.types[0].Untagged.Adt.id = other.def_id;
  }],
  ['option-move-raw-mode', 'private Option record move requires distinct checked locals', ({transfer}) => {
    transfer[1] = 'No';
  }],
  ['option-move-self', 'private Option record move requires distinct checked locals', ({src,destination}) => {
    src.kind.Local = destination.kind.Local;
  }],
  ['option-move-read-retired-source', missing, ({some,index,src}) => {
    some.splice(index+1, 0, fakeRead(src));
  }],
  ['option-move-dead-source', 'private Option record move requires a live source', ({some,index,src}) => {
    some.splice(index, 0, {id:1000002,kind:{StorageDead:src.kind.Local}});
  }],
  ['option-move-definitely-live-destination', liveDestination, node => {
    node.some.splice(node.index, 0, initializedNone(node));
  }],
  ['option-move-maybe-live-destination', liveDestination, node => {
    const flag = {kind:{Local:node.flag.index},ty:node.flag.ty};
    const falseTag = {Untagged:{kind:{Bool:false},ty:node.flag.ty}};
    node.some.splice(node.index, 0, {id:1000002, kind:{Switch:{
      data:{scrutinee:{Value:{Copy:[flag,null]}},branches:[[falseTag,0]],fallback:1},
      branches:[{statements:[]},{statements:[initializedNone(node)]}],
    }}});
  }],
];
for (const [label, reason, change] of localControls) {
  const document = structuredClone(source);
  change(localMoveNodes(document));
  const input = join(directory, label + '.llbc');
  const output = join(directory, label + '.mjs');
  writeFileSync(input, JSON.stringify(document));
  const result = compile(input, output, moveManifest);
  const expectedError = 'scalar unit refused: ' + reason + '\n';
  requireLeanRejection(result, label, expectedError);
  assert.equal(result.stderr, expectedError);
  assert.equal(result.stdout, '');
  assert(!existsSync(output) && !existsSync(join(directory, label + '.d.mts')));
}
console.log(`LLBC private Option moves: ${moveCalls.length} native/Core/Oxc comparisons and ${localControls.length} exact refusals`);


const callRoots = ['call_consume', 'loop_call_consume'];
const callManifest = join(directory, 'call-moves.json');
writeFileSync(callManifest, JSON.stringify({
  roots: callRoots,
  exports: callRoots.map((name, index) => ({name, function: index})),
  boundary: 'checked_rust_scalars',
}));
const transferCases = [
  ...cases.map(args => ({root: callRoots[0], index: 0, native: 'consume', args})),
  ...[...rows, [true, 0, 4]].map(args => ({root: callRoots[1], index: 1, native: 'consume-loop', args})),
];
const transferInputs = key =>
  transferCases.map(test => [test[key], ...test.args].join(' ')).join('\n') + '\n';
const transferNative = spawnSync(native, [], {encoding: 'utf8', input: transferInputs('native')});
requireProcessSuccess(transferNative, 'native private Option call moves');
const transferExpected = transferNative.stdout.trim().split('\n').map(Number);
assert.deepEqual(transferExpected, [17, 17, 0, 1, maximum, 23, maximum, 23, 3, 23, 1, maximum, 17, 2]);
const transferCore = spawnSync(check, ['llbc', llbc, callManifest], {
  encoding: 'utf8', input: transferInputs('index'),
});
requireProcessSuccess(transferCore, 'Core private Option call moves');
assert.equal(transferCore.stdout, transferNative.stdout);

async function verifyCallOutput(input, label) {
  if (input !== llbc) {
    const reference = spawnSync(check, ['llbc', input, callManifest], {
      encoding: 'utf8', input: transferInputs('index'),
    });
    requireProcessSuccess(reference, label + ' Core');
    assert.equal(reference.stdout, transferNative.stdout);
  }
  const output = join(directory, label + '.mjs');
  requireProcessSuccess(compile(input, output, callManifest), label);
  const module = await import(pathToFileURL(output));
  assert.deepEqual(transferCases.map(({root, args}) => module[root](...args)), transferExpected);
  assert(Object.is(module.call_consume(true, -0), -0));
  assert(Object.is(module.loop_call_consume(true, -0, 0), -0));
  assert.deepEqual(readFileSync(join(directory, label + '.d.mts'), 'utf8').split('\n')
    .filter(line => line.startsWith('export')), [
    'export function call_consume(p0: boolean, p1: number): number;',
    'export function loop_call_consume(p0: boolean, p1: number, p2: number): number;',
  ]);
}
await verifyCallOutput(llbc, 'call-moves');

function findPrivateCall(statements, target) {
  for (const [index, statement] of statements.entries()) {
    const kind = statement.kind;
    const call = kind.Call;
    if (call?.call.func.Regular.kind.Fun === target)
      return {call, statements, index};
    for (const block of kind.Switch?.branches ?? (kind.Loop ? [kind.Loop] : [])) {
      const found = findPrivateCall(block.statements, target);
      if (found) return found;
    }
  }
}

function callMoveNodes(document, caller, target) {
  const named = (entry, name) => entry?.item_meta.name.Untagged.elem?.Ident?.[0] === name;
  const root = llbcDecls(document.translated.fun_decls).find(entry => named(entry, caller));
  const functionId = llbcDecls(document.translated.fun_decls).find(entry => named(entry, target)).def_id;
  const {call, statements, index} = findPrivateCall(root.body.Structured.body.statements, functionId);
  const flag = root.signature.inputs[0];
  const other = llbcDecls(document.translated.type_decls).find(entry => named(entry, 'OtherCount')).def_id;
  assert.equal(flag.Untagged.Scalar, 'Bool');
  const sources = call.call.args;
  assert(Number.isInteger(sources[0].Move.kind.Local));
  return {call, statements, index, sources, flag, other, destination: call.dest};
}

const emptyDestination = ({destination}) => ({
  id: 1000001,
  kind: {Assign: [structuredClone(destination), {Aggregate: [{Adt: [
    structuredClone(destination.ty.Untagged.Adt), 0, null,
  ]}, []]}]},
});
const conditional = (flag, whenTrue) => ({
  id: 1000002,
  kind: {Switch: {
    data: {
      scrutinee: {Value: {Copy: [{kind: {Local: 1}, ty: flag}, null]}},
      branches: [[{Untagged: {kind: {Bool: false}, ty: flag}}, 0]], fallback: 1,
    },
    branches: [{statements: []}, {statements: whenTrue}],
  }},
});
const callModes = ['call_consume', 'consume'];
const advanceModes = ['loop_call_consume', 'advance'];

// A normal return can reinitialize the very slot consumed by the call.
const sameSlot = structuredClone(source);
const moved = callMoveNodes(sameSlot, ...advanceModes);
const oldSource = moved.sources[0].Move;
const oldResult = moved.destination.kind.Local;
let foundRelay = false;
for (const statement of moved.statements.slice(moved.index + 1)) {
  const source = statement.kind.Assign?.[1].Use?.[0].Move;
  if (source?.kind.Local === oldResult) {
    source.kind.Local = oldSource.kind.Local;
    foundRelay = true;
  } else if (statement.kind.StorageDead === oldResult) {
    statement.kind.StorageDead = oldSource.kind.Local;
  } else if (statement.kind.StorageDead === oldSource.kind.Local) {
    statement.kind.StorageDead = oldResult;
  }
}
assert(foundRelay);
moved.call.dest = structuredClone(oldSource);
const sameSlotInput = join(directory, 'call-move-same-slot.llbc');
writeFileSync(sameSlotInput, JSON.stringify(sameSlot));
await verifyCallOutput(sameSlotInput, 'call-move-same-slot');

const transferControls = [
  ['call-move-copy', callModes, 'private Option record call requires a direct local Move', ({sources}) => {
    sources[0] = {Copy: [sources[0].Move, null]};
  }],
  ['call-move-wrong-nominal', callModes, 'private Option record call requires the same nominal type', ({sources, other}) => {
    sources[0].Move.ty.Untagged.Adt.generics.types[0].Untagged.Adt.id = other;
  }],
  ['call-move-argument-twice', callModes, 'private Option record call moves the same source twice', ({sources}) => {
    sources[1] = structuredClone(sources[0]);
  }],
  ['call-move-projects-storage', callModes, 'private Option record call requires a direct owned local', ({sources}) => {
    const place = sources[0].Move;
    place.kind = {Projection: [structuredClone(place), 'Deref']};
  }],
  ['call-move-read-in-same-block', callModes, missing, ({statements, index, sources}) => {
    statements.splice(index + 1, 0, fakeRead(sources[0].Move));
  }],
  ['call-move-read-after-cfg-join', advanceModes, missing, ({statements, index, sources, flag}) => {
    statements.splice(index + 1, 0, conditional(flag, []), fakeRead(sources[0].Move));
  }],
  ['call-move-live-result', advanceModes, liveDestination, nodes => {
    nodes.statements.splice(nodes.index, 0, emptyDestination(nodes));
  }],
  ['call-move-maybe-live-result', advanceModes, liveDestination, nodes => {
    nodes.statements.splice(nodes.index, 0, conditional(nodes.flag, [emptyDestination(nodes)]));
  }],
  ['call-move-unsafe-override', callModes, 'private Option record call requires inherited Rust safety', ({call}) => {
    call.call.safety = 'Unsafe';
  }],
  ['call-move-effectful-unwind', callModes, 'scalar Core refuses call unwind effects', ({call}) => {
    call.on_unwind.statements.unshift(fakeRead(call.call.args[0].Move));
  }],
];

function assertPrivateCallRefusal(input, label, reason, manifest = callManifest) {
  const output = join(directory, label + '.mjs');
  const result = compile(input, output, manifest);
  const expectedError = 'scalar unit refused: ' + reason + '\n';
  requireLeanRejection(result, label, expectedError);
  assert.equal(result.stderr, expectedError);
  assert.equal(result.stdout, '');
  assert(!existsSync(output) && !existsSync(join(directory, label + '.d.mts')));
}

for (const [label, [caller, target], reason, change] of transferControls) {
  const document = structuredClone(source);
  change(callMoveNodes(document, caller, target));
  const input = join(directory, label + '.llbc');
  writeFileSync(input, JSON.stringify(document));
  assertPrivateCallRefusal(input, label, reason);
}

const dropManifest = join(directory, 'observed-drop.json');
writeFileSync(dropManifest, JSON.stringify({
  roots: ['consume_drop'],
  exports: [{name: 'consume_drop', function: 0}],
  boundary: 'checked_rust_scalars',
}));
const nonzeroDrop = spawnSync(native, [], {encoding: 'utf8', input: 'consume-drop 7\n'});
requireProcessSuccess(nonzeroDrop, 'native private Option with destructor');
assert.equal(nonzeroDrop.stdout, '7\n');
const zeroDrop = spawnSync(native, [], {encoding: 'utf8', input: 'consume-drop 0\n'});
assert.equal(zeroDrop.error, undefined);
assert.equal(zeroDrop.signal, null);
assert.equal(zeroDrop.status, 101);
assert.match(zeroDrop.stderr, /fixture destructor reached/);
assertPrivateCallRefusal(llbc, 'observed-drop', 'scalar Core refuses call unwind effects', dropManifest);

console.log(`LLBC private Option call moves: ${transferCases.length} native/Core/Oxc comparisons and ${transferControls.length + 1} exact refusals`);


const publicOption = join(directory, 'public-option.json');
writeFileSync(publicOption, JSON.stringify({
  roots: ['load'], exports: [{ name: 'load', function: 0 }], boundary: 'checked_rust_scalars',
}));
const publicOutput = join(directory, 'public-option.mjs');
const publicResult = compile(llbc, publicOutput, publicOption);
requireLeanRejection(publicResult, 'private Option cannot escape the public ABI', 'scalar unit refused: UnsupportedSignature\n');
assert.equal(publicResult.stderr, 'scalar unit refused: UnsupportedSignature\n');
assert.equal(publicResult.stdout, '');
assert(!existsSync(publicOutput) && !existsSync(join(directory, 'public-option.d.mts')));
