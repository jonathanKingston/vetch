// Conditional source proof and replay against the retained legacy Apply and checked host.
import assert from 'node:assert/strict';
import { spawnSync } from 'node:child_process';
import { createHash } from 'node:crypto';
import { copyFileSync, existsSync, mkdtempSync, readFileSync, writeFileSync } from 'node:fs';
import { tmpdir } from 'node:os';
import { delimiter, dirname, join, resolve } from 'node:path';
import { fileURLToPath, pathToFileURL } from 'node:url';
import { requireKernelFalseClaim, requireLeanSuccess } from './lean_rejection.mjs';

assert.equal(process.argv.length, 7,
  'usage: node tools/aeneas_todo_apply_write.mjs LEAN LEAN_PATH_FILE CHECKED_TODODOM SHARED_HANDOFF LEGACY_RECEIPT');
const [lean, importsFile, checked, handoffFile, legacyReceiptFile] = process.argv.slice(2).map(path => resolve(path));
const read = path => readFileSync(path, 'utf8');
const json = path => JSON.parse(read(path));
const sha = path => createHash('sha256').update(readFileSync(path)).digest('hex');
const out = mkdtempSync(join(tmpdir(), 'aeneas-todo-apply-write-'));
console.log(out);
const save = (name, data) => writeFileSync(join(out, name), data);
const fixture = name => fileURLToPath(new URL(`./fixtures/${name}.lean`, import.meta.url));
const replayFixture = new URL('./fixtures/aeneas_todo_apply_write_replay.mjs', import.meta.url);

const acceptedPath = join(checked, 'accepted.json');
const manifestPath = join(checked, 'input-manifest.json');
const accepted = json(acceptedPath);
const manifest = json(manifestPath);
assert.equal(accepted.complete, true);
assert.equal(sha(manifestPath), accepted.manifest);
assert.equal(sha(join(checked, 'TodoDom.lean')), accepted.generated);
assert.equal(manifest.generated, accepted.generated);
assert.equal(sha(join(checked, 'Completion.lean')), manifest.completion);
for (const name of ['TodoDom', 'Completion']) assert.equal(sha(join(checked, name + '.olean')), accepted.objects[name]);

const handoff = json(handoffFile);
assert.equal(handoff.fullAppLlbc.sha256, manifest.input);
assert.equal(sha(handoff.generatedArtifacts['todo-dom.mjs'].path), handoff.generatedArtifacts['todo-dom.mjs'].sha256);
const browserResults = json(handoff.browserResults);
assert(browserResults.passed && browserResults.unchangedDuringRun);
const bindingsFile = handoff.approvedBindings.path;
const host = join(dirname(handoff.browserResults), 'web/dist/dom-checked.mjs');
assert.equal(sha(bindingsFile), handoff.approvedBindings.sha256);
assert.equal(sha(host), handoff.hostModule.sha256);

function requireWrite(bindings) {
  const snapshot = '{version:u32,next_id:u32,tasks:[{id:u32,completed:bool,title:text}]}';
  assert.deepEqual(bindings.imports.dom_write_json, ['./dom-checked.mjs', 'dom_write_json']);
  assert.deepEqual(bindings.host_signatures.dom_write_json, [['text', snapshot], 'unit']);
}
const bindings = json(bindingsFile);
requireWrite(bindings);
const bindingMutations = {
  'substituted host export': forged => { forged.imports.dom_write_json = forged.imports.dom_read_json; },
  'optional Snapshot': forged => { forged.host_signatures.dom_write_json[0][1] = '?' + forged.host_signatures.dom_write_json[0][1]; },
  'non-text key': forged => { forged.host_signatures.dom_write_json[0][0] = 'u32'; },
  'exposed return': forged => { forged.host_signatures.dom_write_json[1] = 'bool'; },
};
for (const mutate of Object.values(bindingMutations)) {
  const forged = structuredClone(bindings);
  mutate(forged);
  assert.throws(() => requireWrite(forged), { code: 'ERR_ASSERTION' });
}

const imports = [out, checked, ...read(importsFile).trim().split(delimiter).filter(Boolean)];
const modelInputs = ['BrowserBoundary', 'CoreHostCall', 'AeneasBorrowedText', 'AeneasPrivateDecoders'].map(name => {
  const path = imports.map(base => join(base, name + '.olean')).find(existsSync);
  assert(path, 'missing retained ' + name + ' object');
  return path;
});
const fixtures = ['AeneasTodoMountRead', 'AeneasTodoSnapshotCodec', 'AeneasTodoApplyWrite'];
const paths = [lean, importsFile, acceptedPath, manifestPath, join(checked, 'TodoDom.lean'),
  join(checked, 'TodoDom.olean'), bindingsFile, host, handoffFile, handoff.browserResults,
  legacyReceiptFile, fileURLToPath(import.meta.url), fileURLToPath(replayFixture),
  ...modelInputs, ...fixtures.map(fixture)];
const report = {
  complete: false,
  scope: 'Kernel-checked extracted apply and conditional live order; Node replay of retained legacy Apply with the authorized checked host',
  inputs: paths.map(path => ({ path, sha256: sha(path) })),
  bindingRefusals: Object.keys(bindingMutations),
  nodeVersion: process.version,
  kernel: [],
};
const record = () => save('report.json', JSON.stringify(report, null, 2) + '\n');
const env = { ...process.env, LEAN_PATH: imports.join(delimiter) };
function check(name, source, output = []) {
  const filename = name + '.lean';
  save(filename, source);
  const args = ['-j1', '-M4096', '-DElab.async=false', '-DwarningAsError=true', '--root=' + out, ...output, filename];
  const result = spawnSync(lean, args, { cwd: out, env, encoding: 'utf8', timeout: 30_000 });
  save(name + '.stdout', result.stdout ?? '');
  save(name + '.stderr', result.stderr ?? '');
  report.kernel.push({ name, args, status: result.status, signal: result.signal, error: result.error?.message });
  record();
  return result;
}
const completions = ['Checked the original mount storage read and exact key bytes',
  'Checked the snapshot codec against the retained mount storage result type',
  'Checked original apply and authorized storage write signature'];
for (const [index, name] of fixtures.entries()) {
  const source = read(fixture(name));
  const stdout = requireLeanSuccess(check(name, source, ['-o', name + '.olean']), name, completions[index]);
  for (const [, claim] of source.matchAll(/^#print axioms (\w+)$/gm)) {
    assert(stdout.includes(`'${name}.${claim}'`), `missing axiom ledger for ${name}.${claim}`);
  }
}
const prelude = 'import AeneasTodoApplyWrite\nopen AeneasTodoApplyWrite Aeneas.Std TodoMvcModel\n';
const falseClaims = {
  WrongStorageKey: 'example : storageKey = "todos-rust-aeneas" := by rfl',
  ForgedSnapshot: 'def forged : Str → todo.SavedTask → Result Unit := TodoMvcModel.dom_write_json',
  RenderWithStaleModel: [
    'example : liveApply true (fun (n : Nat) => (.ok n, n))',
    '    (fun n => (.ok (), n)) (fun before n => (.ok before, n))',
    '    (fun _ _ n => (.ok (), n + 1)) (fun model _ _ => (.ok (), model))',
    '    3 = (Except.ok (ε := Unit) (), 3) := by rfl',
  ].join('\n'),
};
for (const [name, claim] of Object.entries(falseClaims)) {
  requireKernelFalseClaim(check(name, prelude + claim + '\n'), name);
}

const legacyReceipt = json(legacyReceiptFile);
const legacy = legacyReceipt.unaliased_legacy;
assert.equal(sha(legacy.path), legacy.sha256);
const { artifact } = legacyReceipt;
const scoped = artifact.find(entry => entry.path.endsWith('/legacy.mjs'));
const legacyHost = artifact.find(entry => entry.path.endsWith('/dom-checked.mjs'));
assert.equal(sha(scoped.path), scoped.sha256);
assert.equal(legacyHost.sha256, sha(host));
assert.equal(read(scoped.path), read(legacy.path) + '\nexport { $f_apply as scopedApply };\n');
const scalar = artifact.find(entry => entry.path.endsWith('/scalar.mjs'));
assert.equal(sha(scalar.path), scalar.sha256);
for (const [path, name] of [[scoped.path, 'legacy.mjs'], [host, 'dom-checked.mjs'], [scalar.path, 'scalar.mjs']]) {
  copyFileSync(path, join(out, name));
  report.inputs.push({ path, sha256: sha(path) });
}
const { scopedApply } = await import(pathToFileURL(join(out, 'legacy.mjs')));
const { replay } = await import(replayFixture);
report.replay = replay(scopedApply);
report.objects = Object.fromEntries(fixtures.map(name => [name, sha(join(out, name + '.olean'))]));
report.complete = true;
record();
console.log('Checked original Aeneas apply, ordered write premises, and focused legacy Apply replay.');
