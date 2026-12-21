// Compare an actual linked application with the immutable public command.
// Keep the role checks separate from the browser's live-host observations.
import assert from 'node:assert/strict';
import {copyFileSync, mkdirSync} from 'node:fs';
import {join} from 'node:path';
import {artifacts, hash, load, matchPair, pair, read, root, run, save, success}
  from '../../cli_parity/checks.mjs';
import {requireKernelFalseClaim} from '../../lean_rejection.mjs';

export function stageBrowser(work, out) {
  const dist = join(work, 'equivalence/revised/legacy/dist');
  for (const asset of ['dom-checked.mjs', 'dom-idl.mjs']) {
    const src = join(dist, asset);
    assert.equal(hash(src), hash(join(work, 'equivalence/revised/shared/dist', asset)));
    for (const dir of ['reference', 'candidate', 'repeat']) copyFileSync(src, join(out, dir, asset));
  }
}

export function verifyBrowser(dir, receipt, row) {
  const file = name => join(dir, name);
  assert.equal(receipt.policy, 'registered-browser');
  assert.equal(hash(file('Probe.llbc')), row.input);
  const names = ['mount', 'unmount'];
  assert.deepEqual(receipt.names, names);
  const plan = load(file('plan.json')), doc = load(file('witness.json'));
  assert.equal(plan.authority, row.bindings);
  assert.equal(plan.source, row.input);
  assert.deepEqual(receipt.declarations, [...names, ...plan.callbacks.sites.map(s => s.name.at(-1))]);
  assert.equal(new Set(receipt.declarations).size, 9);
  const paths = {source:'TodoDom.lean', module:'TodoDom.olean', plan:'plan.json', document:'witness.json',
    named:'AeneasNamedCallbacks.olean', sites:'sites.json', projection:'todo-dom.llbc',
    roles:'roles.json', schedule:'schedule.json'};
  assert.deepEqual(receipt.hashes, Object.fromEntries(Object.entries(paths).map(([k, n]) => [k, hash(file(n))])));
  assert.deepEqual(doc, {input: row.input, authority: row.bindings, plan: receipt.hashes.plan,
    mount: load(file('roles.json')), ordered: load(file('schedule.json'))});
  assert.deepEqual(receipt.declarationSelection, load(file('declaration-selection.json')));
  assert.deepEqual(receipt.declarationSelection.roots, receipt.declarations);
  assert.equal(hash(file('first/Todo-dom.lean')), hash(file('repeat/Todo-dom.lean')));
  const expected = ['version','first','repeat','compiled','control','selection','json','storage',
    'mount','actions','extract-roles','roles','wrong-focus','role-space','unmount','schedule',
    'compile-mutant','reject-mutant'];
  assert.deepEqual(receipt.commands.map(c => c.label), expected);
  for (const c of receipt.commands) {
    assert.equal(c.signal, null);
    assert.equal(c.error, undefined);
    if (['wrong-focus', 'role-space', 'reject-mutant'].includes(c.label)) {
      const failure = requireKernelFalseClaim({...c, stdout:read(file(c.label + '.stdout')),
        stderr:read(file(c.label + '.stderr'))}, c.label);
      assert.match(failure, c.label === 'reject-mutant' ? /json\.decode_escapes_loop0_loop0\.body/
        : /AeneasBrowserRoles\.lean:\d+:\d+: error:.*rfl/);
    } else assert.equal(c.status, 0);
  }
  return {proof: hash(file('report.json')), document: receipt.hashes.document, declarations: receipt.declarations};
}

export function checkBrowser(work, out, files) {
  const {legacy, candidate} = files.revised;
  const reference = join(work, 'equivalence/revised/legacy/dist');
  const checked = join(work, 'equivalence/revised/shared/dist/todo-dom.mjs');
  matchPair(legacy, join(reference, 'todo-dom.mjs'));
  matchPair(candidate, checked);
  const producer = join(out, 'verified');
  mkdirSync(producer);
  const name = 'todo-dom.mjs';
  for (const [dir, source] of [['first-app', candidate], ['repeat-app', join(out, 'repeat/revised.mjs')]]) {
    mkdirSync(join(producer, dir));
    const dest = join(producer, dir, name);
    for (const [i, path] of pair(source).entries()) copyFileSync(path, pair(dest)[i]);
    matchPair(dest, source);
  }
  const dir = join(out, 'evidence/revised-first');
  const first = load(join(dir, 'report.json')), second = load(join(out, 'evidence/revised-second/report.json'));
  for (const key of ['roles', 'schedule', 'sites', 'projection', 'source', 'document', 'plan'])
    assert.equal(first.hashes[key], second.hashes[key]);
  for (const file of ['roles.json','schedule.json']) copyFileSync(join(dir,file), join(producer,file));
  const browser = join(out, 'app'), bindings = join(work, 'inputs/revised/dom-bindings.json');
  assert.equal(success(run(process.execPath, [join(root, 'tools/verify_revised_app.mjs'),
    '--checked-functional', producer, join(dir, 'TodoDom.lean'), bindings, reference,
    browser, join(root, 'node_modules')]), 'browser package').includes('passed repeat bytes and strict TS'), true);
  const inputs = load(join(dir, 'plan.json'));
  const hashes = {'todo-dom.mjs': hash(candidate), 'todo-dom.d.mts': hash(pair(candidate)[1])};
  save(join(browser, 'receipt.json'), {original: first.identity.input, bindings: inputs.authority,
    source: first.hashes.source, projection: first.hashes.projection, roles: first.hashes.roles,
    teardown: first.hashes.schedule, callbacks: first.hashes.sites, namedObject: first.hashes.named,
    declarationSelection: first.declarationSelection, hashes});
  matchPair(join(browser, 'dist', name), candidate);
  return {outputs: artifacts(candidate), browser: hash(join(browser, 'build.json')), declarations:first.declarations};
}
