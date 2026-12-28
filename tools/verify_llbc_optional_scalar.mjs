// LLBC Option<u32>/Option<bool>: native Rust, the Core reference and the
// generated Oxc module agree, using the default emitter's null | { value }.
import { llbcDecls } from './llbc.mjs';
import assert from 'node:assert/strict';
import { spawnSync } from 'node:child_process';
import { existsSync, mkdtempSync, readFileSync, writeFileSync } from 'node:fs';
import { join } from 'node:path';
import { pathToFileURL } from 'node:url';
import { requireLeanRejection, requireProcessSuccess } from './lean_rejection.mjs';

const [emitter, check, llbc, native, stage] = process.argv.slice(2);
assert(stage, 'expected OXC-EMITTER CORE-CHECK INPUT.llbc NATIVE STAGE');
const directory = mkdtempSync(join(stage, 'optional-scalar-'));
const manifest = join(directory, 'unit.json');
const names = ['read', 'wrap', 'either'];
writeFileSync(manifest, JSON.stringify({
  roots: names,
  exports: names.map((name, function_) => ({ name, function: function_ })),
  boundary: 'checked_rust_scalars',
}));
const compile = (input, output) =>
  spawnSync(emitter, ['llbc', input, manifest, output], { encoding: 'utf8' });

const words = [0, 1, 23, 4294967295];
const cases = [];
for (const root of [0, 1]) {
  for (const flag of [false, true]) for (const word of words) cases.push([root, flag, word]);
}
for (const left of [false, true]) for (const right of [false, true]) cases.push([2, left, right]);
const tokens = cases.map(values => values.join(' '));
const host = spawnSync(native, [], { encoding: 'utf8', input: tokens.join('\n') + '\n' });
requireProcessSuccess(host, 'native Option<u32>/Option<bool>');
const expected = host.stdout.trim().split('\n').map(line => JSON.parse(line));
const reference = spawnSync(check, ['llbc', llbc, manifest], {
  encoding: 'utf8', input: tokens.join('\n') + '\n',
});
requireProcessSuccess(reference, 'Core Option<u32>/Option<bool>');
assert.deepEqual(reference.stdout.trim().split('\n').map(line => JSON.parse(line)), expected);

const output = join(directory, 'original.mjs');
const translation = compile(llbc, output);
requireProcessSuccess(translation, 'original');
assert.equal(translation.stderr, '');
const module = await import(pathToFileURL(output));
assert.deepEqual(cases.map(([root, ...args]) => module[names[root]](...args)), expected);
// Every public Option is a fresh wrapper.
assert.notEqual(module.wrap(true, 1), module.wrap(true, 1));
assert.throws(() => module.read(1, 7), TypeError);
assert.throws(() => module.wrap(true, -1), RangeError);
assert.equal(readFileSync(join(directory, 'original.d.mts'), 'utf8'), [
  'export function read(p0: boolean, p1: number): number;',
  'export function wrap(p0: boolean, p1: number): null | { value: number };',
  'export function either(p0: boolean, p1: boolean): null | { value: boolean };',
  '',
].join('\n'));

const source = JSON.parse(readFileSync(llbc, 'utf8'));
function mutate(label, change) {
  const document = structuredClone(source);
  const name = entry => entry?.item_meta.name.Untagged.elem?.Ident?.[0];
  const read = llbcDecls(document.translated.fun_decls).find(entry => name(entry) === 'read');
  const match = read.body.Structured.body.statements.find(statement => statement.kind.Switch).kind.Switch;
  change({ match, some: match.branches[1].statements });
  const input = join(directory, label + '.llbc');
  writeFileSync(input, JSON.stringify(document));
  return input;
}
const wrongBinding = 'Some arm requires an immediate copy of its u32 payload';
const controls = [
  ['wrong-variant-projection', wrongBinding, ({some}) => {
    some[1].kind.Assign[1].Use[0].Copy[0].kind.Projection[1].Field[0] = 0;
  }],
  ['altered-copy-mode', wrongBinding, ({some}) => {
    some[1].kind.Assign[1].Use[1] = 'No';
  }],
  ['same-arm', 'optional record switch requires distinct arms', ({match}) => {
    match.data.branches[0][1] = 1;
  }],
];
for (const [label, reason, change] of controls) {
  const input = mutate(label, change);
  const result = compile(input, join(directory, label + '.mjs'));
  const message = 'scalar unit refused: ' + reason;
  requireLeanRejection(result, label, message);
  assert.equal(result.stderr.trimEnd(), message);
  assert(!existsSync(join(directory, label + '.mjs')));
}
console.log(`LLBC Option<u32>/Option<bool>: ${cases.length} native/Core/Oxc cases, ${controls.length} exact refusals`);
