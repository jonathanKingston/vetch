// Fresh Charon source admission, JS publication, and causal input refusals.
import { llbcDecls } from './llbc.mjs';
import assert from 'node:assert/strict';
import { spawnSync } from 'node:child_process';
import { existsSync, mkdtempSync, readFileSync, writeFileSync } from 'node:fs';
import { join } from 'node:path';
import { pathToFileURL } from 'node:url';
import { requireLeanRejection } from './lean_rejection.mjs';

const [emitter, llbc, stage] = process.argv.slice(2);
assert(emitter && llbc && stage, 'expected EMITTER INPUT.llbc STAGE');
const directory = mkdtempSync(join(stage, 'promoted-str-'));
const manifest = join(directory, 'manifest.json');
writeFileSync(manifest, JSON.stringify({
  roots: ['run'],
  exports: [{ name: 'run', function: 0 }],
  boundary: 'checked_rust_scalars',
}));
const invoke = (input, output) => spawnSync(emitter, ['llbc', input, manifest, output], {
  encoding: 'utf8',
});
const source = JSON.parse(readFileSync(llbc, 'utf8'));
const output = join(directory, 'run.mjs');
const compiled = invoke(llbc, output);
assert.equal(compiled.error, undefined);
assert.equal(compiled.signal, null);
assert.equal(compiled.status, 0, compiled.stderr);
assert.equal(readFileSync(join(directory, 'run.d.mts'), 'utf8'),
  'export function run(p0: boolean): number;\n');
const module = await import(pathToFileURL(output));
assert.deepEqual(Object.keys(module), ['run']);
assert.equal(module.run(false), 42);
assert.equal(module.run(true), 42);
assert.throws(() => module.run('true'), { name: 'TypeError', message: 'Expected a Rust bool' });

function borrows(value) {
  if (value === null || typeof value !== 'object') return [];
  if (value.Ref?.place) return [value.Ref];
  return Object.values(value).flatMap(borrows);
}
function exactlyOne(values) {
  assert.equal(values.length, 1);
  return values[0];
}
function inputs(document) {
  const root = exactlyOne(llbcDecls(document.translated.fun_decls).filter(fn =>
    fn?.item_meta.name.Untagged.elem?.Ident?.[0] === 'run'));
  const refs = borrows(root.body);
  const global = exactlyOne(llbcDecls(document.translated.global_decls).filter(decl =>
    decl?.value?.Untagged?.kind?.Str?.includes('😀')));
  const literal = exactlyOne(refs.filter(ref => ref.place.kind.Global?.id === global.def_id));
  const reborrow = exactlyOne(root.body.Structured.body.statements
    .map(statement => statement.kind.Assign?.[1]?.Ref)
    .filter(ref => ref?.ptr_metadata.Read));
  return { global, literal, reborrow };
}
const { global } = inputs(source);
assert.equal(global.value.Untagged.kind.Str, 'a\0"\\\né😀');
assert.equal(Buffer.byteLength(global.value.Untagged.kind.Str), 11);
const mutations = [
  ['borrow-length', 'promoted string UTF-8 byte length metadata mismatch',
    ({ literal }) => { literal.ptr_metadata.Const.Untagged.kind.Integer.Unsigned[1] = '8'; }],
  ['declaration-length', 'promoted string UTF-8 byte length metadata mismatch',
    ({ global }) => { global.ptr_metadata.Untagged.kind.Integer.Unsigned[1] = '8'; }],
  ['both-lengths', 'promoted string UTF-8 byte length metadata mismatch',
    ({ literal, global }) => {
      literal.ptr_metadata.Const.Untagged.kind.Integer.Unsigned[1] = '8';
      global.ptr_metadata.Untagged.kind.Integer.Unsigned[1] = '8';
    }],
  ['wrong-usize', 'promoted string UTF-8 byte length metadata mismatch',
    ({ literal }) => { literal.ptr_metadata.Const.Untagged.ty.Untagged.Scalar.Integer.Unsigned = 'U32'; }],
  ['wrong-global', 'unknown promoted string global',
    ({ literal }) => { literal.place.kind.Global.id = 1000000; }],
  ['not-promoted', 'promoted string requires a local nongeneric anonymous constant',
    ({ global }) => { global.item_meta.name.Untagged.elem.Builtin[0] = 'DropGlue'; }],
  ['mutable', 'promoted string requires a shared Str borrow',
    ({ literal }) => { literal.kind = 'Mut'; }],
  ['different-str-type', 'promoted string declaration type mismatch',
    ({ global }) => { global.ty.Untagged.Adt.id += 1; }],
  ['different-metadata-base', 'string reborrow pointer metadata base/type mismatch',
    ({ reborrow }) => { reborrow.ptr_metadata.Read.kind.Projection[0].kind.Local = 1000000; }],
];
for (const [name, diagnostic, mutate] of mutations) {
  const document = structuredClone(source);
  mutate(inputs(document));
  const input = join(directory, name + '.llbc');
  const out = join(directory, name + '.mjs');
  writeFileSync(input, JSON.stringify(document));
  const rejected = invoke(input, out);
  requireLeanRejection(rejected, name, 'scalar unit refused: ' + diagnostic);
  assert.equal(rejected.stderr.trimEnd(), 'scalar unit refused: ' + diagnostic);
  assert.equal(rejected.stdout, '');
  assert(!existsSync(out) && !existsSync(join(directory, name + '.d.mts')));
}
console.log('LLBC promoted strings: fresh fixture, both JS branches, boundary, and nine exact refusals');
