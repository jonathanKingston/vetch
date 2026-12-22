// Re-run the full role derivation, independent assembly, and public surface checks.
import assert from 'node:assert/strict';
import {copyFileSync, mkdirSync, readFileSync} from 'node:fs';
import {join, resolve} from 'node:path';
import {deriveBrowserRoles} from './aeneas_todo_witness.mjs';

const args = process.argv.slice(2);
assert.equal(args.length, 6, 'usage: verify_aeneas_todo_clean.mjs STAGE ORIGINAL BUNDLE LEAN TARGET NEW_OUTPUT');
const [stage, original, bundle, lean, cargo, out] = args.map(arg => resolve(arg));
const {application, exactMount, pins, replayEnv, report, root, run, save, sourceTarget, stamp, work, write} =
  await deriveBrowserRoles(stage, original, bundle, lean, cargo, out);
run('assemble-all-exports', 'bash', [join(root, 'tools/verify_aeneas_todo_retained.sh'), cargo, application],
  {cwd:root, extra:replayEnv});

const emitted = join(application, 'application');
for (const extension of ['mjs', 'd.mts'])
  assert.deepEqual(readFileSync(join(emitted, 'todo-dom.' + extension)), readFileSync(join(emitted, 'repeat.' + extension)),
    'Aeneas repeat emission differs for ' + extension);
report.application = {javascript:stamp(join(emitted, 'todo-dom.mjs')), declarations:stamp(join(emitted, 'todo-dom.d.mts'))};
const generated = join(original, 'todo-shared-aeneas');
mkdirSync(generated);
write(join(generated, 'roots.json'), {frontend:'aeneas', exports:['mount', 'on_event', 'unmount'],
  sourceProof:stamp(exactMount), sourceTarget:stamp(sourceTarget)});
for (const [directory, stem] of [['first', 'todo-dom'], ['repeat', 'repeat']]) {
  mkdirSync(join(generated, directory));
  for (const extension of ['mjs', 'd.mts'])
    copyFileSync(join(emitted, stem + '.' + extension), join(generated, directory, 'todo-dom.' + extension));
}
const types = work('typescript');
copyFileSync(join(pins, 'public-api.mts'), join(types, 'public-api.mts'));
copyFileSync(join(emitted, 'todo-dom.d.mts'), join(types, 'candidate.d.mts'));
copyFileSync(join(original, 'todo-shared-llbc/first/todo-dom.d.mts'), join(types, 'llbc.d.mts'));
copyFileSync(join(original, 'dist/todo-dom-legacy.d.mts'), join(types, 'legacy.d.mts'));
run('public-declarations', process.execPath, [join(root, 'node_modules/typescript/bin/tsc'),
  '--noEmit', '--strict', '--target', 'es2024', '--module', 'NodeNext', join(types, 'public-api.mts')]);
report.complete = true;
save();
