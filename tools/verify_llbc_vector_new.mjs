// Check actual pinned Charon metadata and the private vector publication contract.
import { llbcDecls, llbcPath } from './llbc.mjs';
import assert from 'node:assert/strict';
import { spawnSync } from 'node:child_process';
import { existsSync, mkdtempSync, readFileSync, writeFileSync } from 'node:fs';
import { join } from 'node:path';
import { pathToFileURL } from 'node:url';
import { requireLeanRejection } from './lean_rejection.mjs';

const [emitter, llbc, stage] = process.argv.slice(2);
assert(emitter && llbc && stage, 'expected EMITTER INPUT.llbc STAGE');
const directory = mkdtempSync(join(stage, 'new-vector-'));
const manifest = join(directory, 'unit.json');
const roots = ['empty_words', 'empty_tasks', 'status'];
function exportsFor(name, index) {
  writeFileSync(manifest, JSON.stringify({
    roots, exports: [{ name, function: index }], boundary: 'checked_rust_scalars',
  }));
}
function compile(input, output) {
  return spawnSync(emitter, ['llbc', input, manifest, output], { encoding: 'utf8' });
}
function refuse(label, input, diagnostic) {
  const output = join(directory, label + '.mjs');
  const result = compile(input, output);
  const stderr = 'scalar unit refused: ' + diagnostic;
  requireLeanRejection(result, label, stderr);
  assert.equal(result.stderr.trimEnd(), stderr);
  assert.equal(result.stdout, '');
  assert(!existsSync(output) && !existsSync(join(directory, label + '.d.mts')));
}
const output = join(directory, 'unit.mjs');
exportsFor('status', 2);
const positive = compile(llbc, output);
assert.equal(positive.error, undefined);
assert.equal(positive.signal, null);
assert.equal(positive.status, 0, positive.stderr);
const module = await import(pathToFileURL(output));
assert.deepEqual(Object.keys(module), ['status']);
assert.equal(module.status(), 7);
assert.equal(readFileSync(output, 'utf8').match(/const \$s\d+_value = \[\];/g)?.length, 2);
assert.match(readFileSync(join(directory, 'unit.d.mts'), 'utf8'),
  /^type \$Record0 = \{ "title": string \};\nexport function status\(\): number;\n$/);
for (const [name, index, element] of [['empty_words', 0, 'number'], ['empty_tasks', 1, '$Record0']]) {
  exportsFor(name, index);
  const out = join(directory, name + '.mjs');
  const published = compile(llbc, out);
  assert.equal(published.error, undefined);
  assert.equal(published.signal, null);
  assert.equal(published.status, 0, published.stderr);
  const { [name]: empty } = await import(pathToFileURL(out));
  const first = empty();
  assert.deepEqual(first, []);
  assert.notStrictEqual(first, empty());
  assert.equal(readFileSync(join(directory, name + '.d.mts'), 'utf8'),
    'type $Record0 = { "title": string };\nexport function ' + name + '(): Array<' + element + '>;\n');
}
exportsFor('status', 2);

const source = JSON.parse(readFileSync(llbc, 'utf8'));
function resolve(document) {
  const declarations = llbcDecls(document.translated.fun_decls);
  const ctor = declarations.find(item => item?.item_meta.diagnostic_item === 'vec_new');
  const name = item => item?.item_meta.name.Untagged.elem?.Ident?.[0];
  const rootCall = root => declarations.find(item => name(item) === root).body.Structured.body
    .statements.find(statement => statement.kind.Call?.call.func.Regular?.kind.Fun === ctor.def_id)
    .kind.Call;
  return { ctor, word: rootCall('empty_words'), record: rootCall('empty_tasks') };
}
const mutations = [
  ['different-element', 'Vec::new call metadata mismatch',
    ({ word, record }) => { word.call.func.Regular.generics.types = record.call.func.Regular.generics.types; }],
  ['unsafe-declaration', 'Vec::new declaration signature or identity mismatch',
    ({ ctor }) => { ctor.signature.is_unsafe = true; }],
  ['foreign-identity', 'Vec::new declaration signature or identity mismatch',
    ({ ctor }) => { llbcPath(ctor.item_meta.name)[0].Ident[0] = 'other_alloc'; }],
  ['wrong-self', 'Vec::new declaration signature or identity mismatch',
    ({ ctor }) => { ctor.src.InherentImpl.self_ty.Untagged.Adt.id = 1000000; }],
  ['extra-region', 'Vec::new call metadata mismatch',
    ({ word }) => { word.call.func.Regular.generics.regions = [{ Body: 0 }]; }],
  ['cleanup', 'scalar Core refuses call unwind effects',
    ({ word }) => { word.on_unwind.statements.at(-1).kind = 'UndefinedBehavior'; }],
];
for (const [label, reason, mutate] of mutations) {
  const document = structuredClone(source);
  mutate(resolve(document));
  const input = join(directory, label + '.llbc');
  writeFileSync(input, JSON.stringify(document));
  refuse(label, input, reason);
}
console.log('LLBC Vec::new: fresh scalar and record constructors, owned returns and six exact refusals');
