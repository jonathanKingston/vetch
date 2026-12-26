// Check the functional HashChange arm and replay its separately witnessed live order.
import { llbcPath, llbcTables } from './llbc.mjs';
import assert from 'node:assert/strict';
import { spawnSync } from 'node:child_process';
import { createHash } from 'node:crypto';
import { copyFileSync, existsSync, mkdtempSync, readFileSync, writeFileSync } from 'node:fs';
import { tmpdir } from 'node:os';
import { delimiter, dirname, join, resolve } from 'node:path';
import { fileURLToPath, pathToFileURL } from 'node:url';
import { requireKernelFalseClaim, requireLeanSuccess } from './lean_rejection.mjs';
import { compareHashChange } from './fixtures/aeneas_todo_hash_change_replay.mjs';

assert.equal(process.argv.length, 10,
  'usage: node tools/aeneas_todo_hash_change.mjs LEAN LEAN_PATH_FILE ORIGINAL_TODODOM LINKED_TODODOM LLBC PREFIX_REPORT SHARED_HANDOFF LEGACY_RECEIPT');
const [lean, imports, original, linked, llbc, prefixReportFile, handoffFile, legacyReceiptFile] =
  process.argv.slice(2).map(path => resolve(path));
const root = fileURLToPath(new URL('..', import.meta.url));
const fixture = name => join(root, 'tools/fixtures', name);
const out = mkdtempSync(join(tmpdir(), 'aeneas-todo-hash-change-'));
console.log(out);
const read = path => readFileSync(path, 'utf8');
const json = path => JSON.parse(read(path));
function stamp(path) {
  const content = readFileSync(path);
  return { bytes: content.length, sha256: createHash('sha256').update(content).digest('hex') };
}
const save = (name, content) => writeFileSync(join(out, name), content);
const linkedSource = join(linked, 'TodoDomLinked.lean');
const linkedObject = join(linked, 'TodoDomLinked.olean');
const sourceTarget = join(linked, 'source-target.json');
const originalSource = join(original, 'TodoDom.lean');
const acceptance = join(original, 'accepted.json');
const originalManifest = join(original, 'input-manifest.json');
const accepted = json(acceptance);
assert.equal(accepted.complete, true);
assert.equal(stamp(originalManifest).sha256, accepted.manifest);
assert.equal(stamp(originalSource).sha256, accepted.generated);
assert.equal(json(originalManifest).input, stamp(llbc).sha256);
const target = json(sourceTarget);
assert.equal(target.module_name, 'TodoDomLinked');
assert.deepEqual(stamp(linkedSource), { bytes: target.lean_bytes, sha256: target.lean_sha256 });
assert.deepEqual(stamp(llbc), { bytes: target.llbc_bytes, sha256: target.llbc_sha256 });
for (const name of ['on_event', 'route', 'apply', 'view.render', 'todo.set_filter']) {
  const block = source => {
    const label = '\ndef ' + name;
    const start = [label + ' (', label + '\n'].map(prefix => source.indexOf(prefix)).find(index => index >= 0);
    const end = source.indexOf('\n/--', start + 1);
    assert(start >= 0 && end > start, name);
    return source.slice(start, end);
  };
  assert.equal(block(read(linkedSource)), block(read(originalSource)), name);
}

const prefix = json(prefixReportFile);
assert.equal(prefix.complete, true);
assert.deepEqual(prefix.artifacts, { lean: stamp(linkedSource), leanObject: stamp(linkedObject), llbc: stamp(llbc) });
const { path: rolesFile, ...expectedRoles } = prefix.witness;
assert.deepEqual(stamp(rolesFile), expectedRoles);
const { artifacts, ...roles } = json(rolesFile);
assert.deepEqual(artifacts, prefix.artifacts);
const hashRole = roles.arms.find(arm => arm.constructor === 'TodoMvcModel.Action.HashChange');
assert.deepEqual(hashRole, {
  constructor: 'TodoMvcModel.Action.HashChange',
  tag: 6, role: { kind: 'inline', calls: ['TodoMvcModel.route', 'TodoMvcModel.apply'] },
});

const handoff = json(handoffFile);
assert.deepEqual(handoff.fullAppLlbc, stamp(llbc));
const browserResults = json(handoff.browserResults);
assert(browserResults.passed && browserResults.unchangedDuringRun);
const provenance = json(handoff.sourceProvenance);
assert.equal(provenance.extractedArtifact.sha256, stamp(llbc).sha256);
const rustNames = ['browser-rust/todomvc/src/lib.rs', 'browser-rust/todomvc/src/view.rs',
  'browser-rust/js-dom/src/lib.rs', 'src/todo.rs'];
for (const rust of rustNames) {
  assert.equal(provenance.unchangedVsProductionAd0[rust], true);
  assert.equal(stamp(join(root, rust)).sha256, provenance.componentHashes[rust]);
}

// Record the exact original Rust side of the two schedules. The compiler's
// dedicated HashChange witness owns the more general source admission checks.
const { fun_decls: declarations } = llbcTables(json(llbc).translated);
const byName = name => declarations.find(decl => llbcPath(decl?.item_meta.name).map(piece => piece.Ident?.[0]).join('::') === name);
const statements = byName('todomvc::on_event').body.Structured.body.statements;
const dispatch = statements.find(({ kind }) => kind.Switch?.data.scrutinee.Discriminant?.ty.Untagged.Adt.id === 18).kind.Switch;
const [, armIndex] = dispatch.data.branches.find(([key]) =>
  key.Untagged.kind.Discriminant[0].id === 18 && key.Untagged.kind.Discriminant[1] === hashRole.tag);
const arm = dispatch.branches[armIndex].statements;
const markers = Object.fromEntries([1831, 1832, 1837, 1845, 1858].map(id => [id, arm.findIndex(item => item.id === id)]));
assert(Object.values(markers).every((position, i, ordered) => position >= 0 && (!i || ordered[i - 1] < position)));
const [none, write, capture, route, apply] = Object.keys(markers).map(id => arm[markers[id]].kind);
assert.deepEqual(none.Assign[1].Aggregate[0].Adt[1], 0);
assert.deepEqual(write.Assign[0].kind.Projection[1].Field, [null, 1]);
assert.deepEqual(capture.Assign[1].Ref.place.kind.Projection[1].Field, [null, 0]);
assert.equal(capture.Assign[1].Ref.kind, 'Mut');
assert.equal(route.Call.call.func.Regular.kind.Fun, byName('todomvc::route').def_id);
assert.equal(apply.Call.call.func.Regular.kind.Fun, byName('todomvc::apply').def_id);
assert.equal(apply.Call.call.args[1].Const.Untagged.kind.Bool, false);

const bindingPath = handoff.approvedBindings.path;
const shared = handoff.generatedArtifacts['todo-dom.mjs'];
const webDist = join(dirname(handoff.browserResults), 'web/dist');
const host = join(webDist, 'dom-checked.mjs');
const scopedLegacy = json(legacyReceiptFile);
const legacy = scopedLegacy.unaliased_legacy;
const scalar = scopedLegacy.artifact.find(entry => entry.path.endsWith('/scalar.mjs'));
for (const { path, bytes, sha256 } of [handoff.approvedBindings, shared, legacy, scalar]) {
  assert.deepEqual(stamp(path), { bytes, sha256 });
}
assert.deepEqual(stamp(join(webDist, 'todo-dom.mjs')), stamp(shared.path));
assert.deepEqual(stamp(host), handoff.hostModule);
assert.equal(scopedLegacy.artifact.find(entry => entry.path.endsWith('/dom-checked.mjs')).sha256, stamp(host).sha256);
const bindings = json(bindingPath);
for (const [name, signature] of Object.entries({
  dom_hash: [[], 'text'], dom_text_eq: [['text', 'text'], 'bool'], dom_query: [['u32', 'text'], 'u32'],
})) {
  assert.deepEqual(bindings.imports[name], ['./dom-checked.mjs', name]);
  assert.deepEqual(bindings.host_signatures[name], signature);
}

const prefixDir = dirname(prefixReportFile);
const leanDependencies = ['AeneasVectorRemoveBinding', 'AeneasDrainWitness', 'AeneasDrainLayout',
  'CoreDispatchPrefix'].map(name => join(prefixDir, name + '.olean'));
const leanFixtures = ['AeneasTodoEventPrefix', 'AeneasTodoHashChange'];
const paths = [lean, imports, originalSource, originalManifest, acceptance, linkedSource, linkedObject, sourceTarget, llbc,
  prefixReportFile, rolesFile, handoffFile, handoff.sourceProvenance, handoff.browserResults, legacyReceiptFile,
  bindingPath, shared.path, legacy.path, scalar.path, host, fileURLToPath(import.meta.url),
  fixture('aeneas_todo_hash_change_replay.mjs'), ...leanDependencies, ...rustNames.map(path => join(root, path)),
  ...leanFixtures.map(name => fixture(name + '.lean'))];
const report = {
  complete: false,
  scope: 'Exact functional source equality, conditional live schedule, and legacy/shared LLBC public replay through the first checked render query. No Aeneas-generated JavaScript.',
  inputs: paths.map(path => ({ path, ...stamp(path) })),
  sourceRoles: { hashRole, editingStore: 1832, modelCapture: 1837, route: 1845, applyWithoutSave: 1858 },
  kernel: [], nodeVersion: process.version,
};
const record = () => save('report.json', JSON.stringify(report, null, 2) + '\n');
const env = { ...process.env, LEAN_PATH: [out, linked, prefixDir, read(imports).trim()].join(delimiter) };
function invoke(name, contents, output = []) {
  const source = name + '.lean';
  save(source, contents);
  const args = ['-j1', '-M4096', '-DElab.async=false', '-DwarningAsError=true', '--root=' + out, ...output, source];
  const result = spawnSync(lean, args, { cwd: out, env, timeout: 30_000, encoding: 'utf8' });
  save(name + '.stdout', result.stdout ?? '');
  save(name + '.stderr', result.stderr ?? '');
  report.kernel.push({ name, args, status: result.status, signal: result.signal, error: result.error?.message });
  record();
  return result;
}
const completion = ['Checked the original Aeneas event conversion, dispatch, and nominal roles',
  'Checked exact HashChange functional result and conditional live effect order'];
for (const [index, name] of leanFixtures.entries()) {
  const source = read(fixture(name + '.lean'));
  const output = requireLeanSuccess(invoke(name, source, ['-o', name + '.olean']), name, completion[index]);
  for (const [, claim] of source.matchAll(/^#print axioms (\w+)$/gm)) {
    assert(output.includes(`'${name}.${claim}'`), 'missing axiom ledger for ' + claim);
  }
}
assert.deepEqual(json(join(out, 'dispatch-roles.json')), roles);
const prelude = 'import AeneasTodoHashChange\nopen AeneasTodoHashChange Aeneas.Std TodoMvcModel\n';
const negatives = {
  WrongHashTag: 'example : (Discriminant.read_discriminant Action.HashChange : U32) = 5#u32 := by rfl',
  LostClearOnCaptureError: [
    'example : liveHashChange (Model := Unit) (fun (_ : Bool) => (.ok (), true))',
    '    (fun state => (.error (17 : Nat), state)) (fun _ state => (.ok (), state))',
    '    (fun _ state => (.ok (), state)) false = (.error 17, false) := by rfl',
  ].join('\n'),
};
for (const [name, falseClaim] of Object.entries(negatives)) {
  const diagnostic = requireKernelFalseClaim(invoke(name, prelude + falseClaim + '\n', ['-o', name + '.olean']), name);
  assert.deepEqual(diagnostic.match(/: error[^\n]*/g), [': error: Tactic `rfl` failed: The left-hand side']);
  assert(!existsSync(join(out, name + '.olean')));
}

for (const [path, name] of [[shared.path, 'shared.mjs'], [legacy.path, 'legacy.mjs'],
  [host, 'dom-checked.mjs'], [scalar.path, 'scalar.mjs']]) {
  copyFileSync(path, join(out, name));
  assert.deepEqual(stamp(join(out, name)), stamp(path));
}
const { on_event: legacyEvent } = await import(pathToFileURL(join(out, 'legacy.mjs')));
const { on_event: sharedEvent } = await import(pathToFileURL(join(out, 'shared.mjs')));
report.replay = compareHashChange(legacyEvent, sharedEvent);
report.objects = Object.fromEntries(leanFixtures.map(name => [name, stamp(join(out, name + '.olean'))]));
report.complete = true;
record();
console.log('Checked original HashChange, live clear and capture order, and exact LLBC/legacy error observations.');
