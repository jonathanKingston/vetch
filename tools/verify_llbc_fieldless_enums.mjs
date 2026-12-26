// Fresh Charon enum layouts, causal refusals, and native-versus-Oxc tags.
import { llbcDecls } from './llbc.mjs';
import assert from 'node:assert/strict';
import { spawnSync } from 'node:child_process';
import { existsSync, mkdtempSync, readFileSync, writeFileSync } from 'node:fs';
import { join } from 'node:path';
import { pathToFileURL } from 'node:url';
import { requireLeanRejection, requireProcessSuccess } from './lean_rejection.mjs';

const [emitter, llbc, native, stage] = process.argv.slice(2);
assert(emitter && llbc && native && stage, 'expected EMITTER INPUT.llbc NATIVE STAGE');
const directory = mkdtempSync(join(stage, 'fieldless-enum-'));
const manifest = join(directory, 'unit.json');
function select(roots) {
  writeFileSync(manifest, JSON.stringify({
    roots, exports: roots.map((name, index) => ({ name, function: index })),
    boundary: 'checked_rust_scalars',
  }));
}
const compile = (input, output) => spawnSync(
  emitter, ['llbc', input, manifest, output], { encoding: 'utf8' },
);
function refuse(label, input, diagnostic) {
  const output = join(directory, label + '.mjs');
  const result = compile(input, output);
  const stderr = 'scalar unit refused: ' + diagnostic;
  requireLeanRejection(result, label, stderr);
  assert.equal(result.stderr.trimEnd(), stderr);
  assert.equal(result.stdout, '');
  assert(!existsSync(output) && !existsSync(join(directory, label + '.d.mts')));
}

select(['code', 'zero']);
const output = join(directory, 'unit.mjs');
const js = compile(llbc, output);
const rust = spawnSync(native, [], { encoding: 'utf8' });
for (const result of [js, rust]) {
  assert.equal(result.error, undefined);
  assert.equal(result.signal, null);
  assert.equal(result.status, 0, result.stderr);
}
assert.equal(rust.stdout, '4294967295 8 0\n');
const module = await import(pathToFileURL(output));
assert.deepEqual([module.code(false), module.code(true), module.zero()], rust.stdout.trim().split(' ').map(Number));
assert.throws(() => module.code(1), { name: 'TypeError', message: 'Expected a Rust bool' });
assert.equal(readFileSync(join(directory, 'unit.d.mts'), 'utf8'),
  'export function code(p0: boolean): number;\nexport function zero(): number;\n');
select(['empty_filter']);
const returned = join(directory, 'enum-result.mjs');
const publicEnum = compile(llbc, returned);
assert.equal(publicEnum.error, undefined);
assert.equal(publicEnum.signal, null);
assert.equal(publicEnum.status, 0, publicEnum.stderr);
assert.equal((await import(pathToFileURL(returned))).empty_filter(), 0);
assert.equal(readFileSync(join(directory, 'enum-result.d.mts'), 'utf8'),
  'export function empty_filter(): 0 | 8 | 4294967295;\n');
select(['accepts_filter']);
refuse('public-enum-parameter', llbc, 'UnsupportedSignature');
select(['code', 'zero']);

const source = JSON.parse(readFileSync(llbc, 'utf8'));
function selected(document) {
  const t = document.translated;
  const name = declaration => declaration?.item_meta.name.Untagged.elem?.Ident?.[0];
  const layout = llbcDecls(t.type_decls).find(declaration => name(declaration) === 'Filter');
  const copy = llbcDecls(t.trait_decls).find(declaration => declaration?.item_meta.lang_item === 'Copy');
  const code = llbcDecls(t.fun_decls).find(declaration => name(declaration) === 'code');
  const selector = code.body.Structured.body.statements.find(statement => statement.kind.Switch);
  const constructor = selector.kind.Switch.branches.flatMap(branch => branch.statements)
    .map(statement => statement.kind.Assign?.[1]?.Aggregate)
    .find(value => value?.[0]?.Adt);
  assert(constructor, 'missing source enum constructor in the branch');
  return { layout, copy, constructor };
}
const controls = [
  ['missing-copy', 'fieldless enum requires the core Copy trait',
    ({ copy }) => { copy.item_meta.lang_item = null; }],
  ['contradictory-tag', 'fieldless enum discriminator does not match its declared tag',
    ({ layout }) => { layout.kind.Enum[0].discriminant.Unsigned[1] = '3'; }],
  ['wrong-width', 'only local fieldless #[repr(u32)] enums are supported',
    ({ layout }) => { layout.kind.Enum[0].discriminant.Unsigned[0] = 'U8'; }],
  ['unknown-variant', 'unknown fieldless enum variant',
    ({ constructor }) => { constructor[0].Adt[1] = 1000000; }],
  ['malformed-layout', 'fieldless enum layout is not a direct u32 tag',
    ({ layout }) => { layout.layout[0].value.discriminator.Branch.fallback = { Known: 0 }; }],
  ['target-layout', 'fieldless enum target layout mismatch',
    ({ layout }) => { layout.layout[0].key = 'unused-target'; }],
];
for (const [label, reason, mutate] of controls) {
  const document = structuredClone(source);
  mutate(selected(document));
  const input = join(directory, label + '.llbc');
  writeFileSync(input, JSON.stringify(document));
  refuse(label, input, reason);
}
console.log('LLBC fieldless enums: fresh Rust/Oxc parity and seven exact refusals');


select(['dispatch']);
const dispatchFile = join(directory, 'dispatch.mjs');
requireProcessSuccess(compile(llbc, dispatchFile), 'nominal enum dispatch');
const nativeDispatch = spawnSync(native, ['dispatch'], {encoding: 'utf8'});
requireProcessSuccess(nativeDispatch, 'native enum dispatch');
const {dispatch} = await import(pathToFileURL(dispatchFile));
assert.deepEqual([dispatch(0), dispatch(1), dispatch(0xffffffff)],
  nativeDispatch.stdout.trim().split(' ').map(Number));

for (const [label, reason, mutate] of [
  ['foreign-discriminant', 'fieldless switch tag disagrees with its nominal subject',
    data => { data.branches[0][0].Untagged.kind.Discriminant[0].id = 1000000; }],
  ['bad-discriminant', 'unknown fieldless enum variant',
    data => { data.branches[0][0].Untagged.kind.Discriminant[1] = 1000000; }],
  ['missing-discriminant', 'fieldless switch fallback disagrees with its admitted tags',
    data => { data.branches.pop(); data.fallback = null; }],
]) {
  const changed = structuredClone(source);
  const declaration = llbcDecls(changed.translated.fun_decls).find(function_ =>
    function_?.item_meta.name.Untagged.elem?.Ident?.[0] === 'dispatch');
  const data = declaration.body.Structured.body.statements.find(statement =>
    statement.kind.Switch?.data?.scrutinee?.Discriminant).kind.Switch.data;
  assert(data.branches.length >= 2);
  mutate(data);
  const input = join(directory, label + '.llbc');
  writeFileSync(input, JSON.stringify(changed));
  refuse(label, input, reason);
}
console.log('LLBC nominal fieldless dispatch: grouped native/Oxc arms and three refusals');
