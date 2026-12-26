// Fresh LLBC source metadata and native-versus-Oxc owned-text parity.
import { llbcDecls } from './llbc.mjs';
import assert from 'node:assert/strict';
import { spawnSync } from 'node:child_process';
import { existsSync, mkdtempSync, readFileSync, writeFileSync } from 'node:fs';
import { join } from 'node:path';
import { pathToFileURL } from 'node:url';
import { requireLeanRejection } from './lean_rejection.mjs';

const [emitter, llbc, native, stage] = process.argv.slice(2);
assert(emitter && llbc && native && stage, 'expected EMITTER INPUT.llbc NATIVE STAGE');
const directory = mkdtempSync(join(stage, 'owned-text-'));
const manifest = name => {
  const file = join(directory, name + '.json');
  writeFileSync(file, JSON.stringify({
    roots: [name],
    exports: [{ name, function: 0 }],
    boundary: 'checked_rust_scalars',
  }));
  return file;
};
const positive = manifest('make');
const invoke = (input, output, config = positive) => spawnSync(
  emitter, ['llbc', input, config, output], { encoding: 'utf8' },
);
const output = join(directory, 'make.mjs');
const emitted = invoke(llbc, output);
const reference = spawnSync(native, [], { encoding: 'utf8' });
for (const result of [emitted, reference]) {
  assert.equal(result.error, undefined);
  assert.equal(result.signal, null);
  assert.equal(result.status, 0, result.stderr);
}
assert.equal(reference.stdout, 'a\0"\né😀');
const module = await import(pathToFileURL(output));
assert.deepEqual(Object.keys(module), ['make']);
assert.equal(module.make(), reference.stdout);
assert.equal(readFileSync(join(directory, 'make.d.mts'), 'utf8'),
  'export function make(): string;\n');

function refuse(name, input, diagnostic, config) {
  const output = join(directory, name + '.mjs');
  const result = invoke(input, output, config);
  const stderr = 'scalar unit refused: ' + diagnostic;
  requireLeanRejection(result, name, stderr);
  assert.equal(result.stderr.trimEnd(), stderr);
  assert.equal(result.stdout, '');
  assert(!existsSync(output) && !existsSync(join(directory, name + '.d.mts')));
}
// Whole owned record moves/drops require separate source-preservation checks.
refuse('conditional-drop', llbc, 'scalar Core refuses statement/effect', manifest('into_record'));

const source = JSON.parse(readFileSync(llbc, 'utf8'));
function ownedCall(document) {
  const table = document.translated;
  const root = llbcDecls(table.fun_decls).find(fn => fn?.item_meta.name.Untagged.elem?.Ident?.[0] === 'make');
  const call = root.body.Structured.body.statements.find(statement => statement.kind.Call).kind.Call;
  const declaration = llbcDecls(table.fun_decls).find(fn => fn?.def_id === call.call.func.Regular.kind.Fun);
  const { trait_ref, impl_ref } = declaration.src.TraitImpl;
  const impl = llbcDecls(table.trait_impls).find(entry => entry?.def_id === impl_ref.id);
  const trait = llbcDecls(table.trait_decls).find(entry => entry?.def_id === trait_ref.id);
  return { call, declaration, impl, trait, table };
}

const controls = [
  ['mutable-input', 'String::from declaration signature mismatch',
    ({ declaration }) => { declaration.signature.inputs[0].Untagged.Ref[2] = 'Mut'; }],
  ['unsafe-declaration', 'String::from declaration signature mismatch',
    ({ declaration }) => { declaration.signature.is_unsafe = true; }],
  ['wrong-core-trait', 'String::from requires the unique core From method',
    ({ trait }) => { trait.item_meta.name.Untagged.elem.Ident[0] = 'OtherFrom'; }],
  ['wrong-impl-method', 'String::from impl does not bind the selected method and types',
    ({ impl }) => { impl.methods[0].skip_binder.id = 1000000; }],
  ['wrong-impl-self', 'String::from impl does not bind the selected method and types',
    ({ impl }) => { impl.impl_trait.generics.types[0].Untagged.Adt.id = 1000000; }],
  ['wrong-instantiation', 'String::from call metadata mismatch',
    ({ call }) => { call.call.func.Regular.generics.regions = [{ Body: 1 }, { Body: 2 }]; }],
  ['wrong-safety', 'String::from call metadata mismatch',
    ({ call }) => { call.call.safety = 'Unsafe'; }],
  ['wrong-cleanup', 'scalar Core refuses call unwind effects',
    ({ call }) => { call.on_unwind.statements.at(-1).kind = 'UndefinedBehavior'; }],
  ['duplicate-trait', 'String::from requires the unique core From method',
    ({ trait, table }) => { table.trait_decls.push({Ok: structuredClone(trait)}); }],
];
for (const [name, reason, mutate] of controls) {
  const document = structuredClone(source);
  mutate(ownedCall(document));
  const file = join(directory, name + '.llbc');
  writeFileSync(file, JSON.stringify(document));
  refuse(name, file, reason);
}
console.log('LLBC owned text: native/Oxc parity, declaration and ten exact refusals');
