import { llbcDecls } from './llbc.mjs';
import assert from 'node:assert/strict';
import { spawnSync } from 'node:child_process';
import { mkdtempSync, readFileSync, writeFileSync } from 'node:fs';
import { join } from 'node:path';
import { pathToFileURL } from 'node:url';
import { requireLeanRejection, requireProcessSuccess } from './lean_rejection.mjs';

const [check, emitter, fixture, todo, native, stage, tsc] = process.argv.slice(2);
assert(tsc, 'expected CORE-CHECK OXC-EMITTER FIXTURE.llbc TODO.llbc NATIVE STAGE TSC');
const directory = mkdtempSync(join(stage, 'moved-vector-'));
const manifest = join(directory, 'unit.json');
writeFileSync(manifest, JSON.stringify({
  roots: ['new_model'],
  exports: [{ name: 'new_model', function: 0 }],
  boundary: 'checked_rust_scalars',
}));
const run = input => spawnSync(check, ['llbc', input, manifest], { input: '0\n', encoding: 'utf8' });
const nativeProcess = spawnSync(native, [], { encoding: 'utf8' });
requireProcessSuccess(nativeProcess, 'native Rust model roots');
const [fixtureResult, todoResult] = nativeProcess.stdout.trim().split('\n').map(JSON.parse);
assert.deepEqual(fixtureResult, { tasks: [] });
assert.deepEqual(todoResult, { tasks: [], next_id: 1, filter: 0 });
for (const [path, value] of [[fixture, fixtureResult], [todo, todoResult]]) {
  const result = run(path);
  requireProcessSuccess(result, 'Core reference new_model');
  assert.deepEqual(JSON.parse(result.stdout), value);
  assert.equal(result.stderr, '');
}

// Exercise the same native model root through the emitted Oxc public wrapper.
// Shared JS is output-only at this checkpoint; later roots use model borrows.
const file = join(directory, 'model.mjs');
const compilation = spawnSync(emitter, ['llbc', todo, manifest, file], { encoding: 'utf8' });
requireProcessSuccess(compilation, 'compile unchanged Todo model via Oxc');
assert.equal(compilation.stderr, '');
const emitted = await import(pathToFileURL(file));
assert.deepEqual(Object.keys(emitted), ['new_model']);
const first = emitted.new_model();
const second = emitted.new_model();
assert.deepEqual(first, todoResult);
assert.deepEqual(second, todoResult);
assert.notEqual(first, second);
assert.notEqual(first.tasks, second.tasks);
first.tasks.push({ id: 7, done: false, title: 'only in caller output' });
assert.deepEqual(emitted.new_model(), todoResult);
assert.deepEqual(second, todoResult);

const example = join(directory, 'model-types.mts');
writeFileSync(example, `import { new_model } from './model.mjs';
const model = new_model();
const tag: 0 | 1 | 2 = model.filter;
const tasks: Array<{ id: number; done: boolean; title: string }> = model.tasks;
const next: number = model.next_id;
// @ts-expect-error the returned enum never has tag 3
const badTag: 3 = model.filter;
// @ts-expect-error a Task title is a string
tasks.push({ id: 7, done: true, title: 42 });
export { tag, next, tasks, badTag };
`);
const typecheck = spawnSync(process.execPath,
  [tsc, '--strict', '--noEmit', '--module', 'nodenext', '--target', 'es2024', example],
  { encoding: 'utf8' });
requireProcessSuccess(typecheck, 'typecheck emitted Todo Model declarations');

const invalidHistory = 'conditional Vec drop is not proved vacuous after one record move';
const controls = [
  ['drop-before-move', invalidHistory, ({ statements, move, drop, dropIndex }) => {
    statements.splice(dropIndex, 1);
    statements.splice(statements.indexOf(move), 0, drop);
  }],
  ['copy-instead', invalidHistory, ({ field }) => {
    field.Copy = [field.Move, null];
    delete field.Move;
  }],
  ['alias-read', invalidHistory, ({ statements, dropIndex, drop }) => {
    statements.splice(dropIndex, 0, {
      kind: { Borrowck: { FakeRead: structuredClone(drop.kind.Drop.place) } },
    });
  }],
  ['destination-in-use', 'owned Vec move requires a fresh record destination', ({ statements, move }) => {
    statements.splice(statements.indexOf(move), 0, {
      kind: { Borrowck: { FakeRead: structuredClone(move.kind.Assign[0]) } },
    });
  }],
  ['unconditional', 'only conditional Vec drops can be proved vacuous', ({ drop }) => {
    drop.kind.Drop.kind = 'Unconditional';
  }],
  ['wrong-function', 'unknown conditional Vec drop glue', ({ drop }) => {
    drop.kind.Drop.fn_ptr.kind.Fun = 1000000;
  }],
  ['wrong-element', 'conditional Vec drop instantiation mismatch', ({ drop }) => {
    const types = drop.kind.Drop.fn_ptr.generics.types;
    types[0] = types[1];
  }],
  ['wrong-allocator', 'conditional Vec drop instantiation mismatch', ({ drop }) => {
    const types = drop.kind.Drop.fn_ptr.generics.types;
    types[1] = types[0];
  }],
  ['out-of-scope-region', 'conditional Vec drop region is out of scope', ({ drop }) => {
    drop.kind.Drop.fn_ptr.generics.regions[0].Body = 999;
  }],
  ['extra-cleanup', 'conditional Vec drop requires an exact unwind resume', ({ drop }) => {
    const statements = drop.kind.Drop.on_unwind.statements;
    statements.push(structuredClone(statements[0]));
  }],
];
const source = JSON.parse(readFileSync(fixture, 'utf8'));
for (const [label, diagnostic, modify] of controls) {
  const document = structuredClone(source);
  const root = llbcDecls(document.translated.fun_decls).find(item =>
    item?.item_meta.name.Untagged.elem?.Ident?.[0] === 'new_model');
  const statements = root.body.Structured.body.statements;
  const dropIndex = statements.findIndex(statement => statement.kind.Drop);
  const drop = statements[dropIndex];
  const move = statements.find(statement => statement.kind.Assign);
  const [field] = move.kind.Assign[1].Aggregate[1];
  modify({ statements, drop, dropIndex, move, field });
  const path = join(directory, label + '.llbc');
  writeFileSync(path, JSON.stringify(document));
  const result = run(path);
  const expected = 'scalar unit check: ' + diagnostic;
  requireLeanRejection(result, label, expected);
  assert.equal(result.stderr.trimEnd(), expected);
  assert.equal(result.stdout, '');
}
console.log(`LLBC fresh vector move: Core/native parity for both roots, Oxc and strict TypeScript for unchanged Todo model, ${controls.length} exact refusals`);
