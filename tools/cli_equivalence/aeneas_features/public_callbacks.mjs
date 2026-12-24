// The factory projection and Charon callback identity are explicit.
// Pair each original three-argument command with the same host behavior.
import assert from 'node:assert/strict';
import {copyFileSync} from 'node:fs';
import {join} from 'node:path';
import {replay} from '../../aeneas_named_factory_cases.mjs';
import {parseChecked, project} from '../../aeneas_callback_projection.mjs';
import {readSource, certificate} from '../../aeneas_named_factory_source.mjs';
import {hash, load, moduleAt, read, root, run, save, success} from '../../cli_parity/checks.mjs';
import {trace} from '../callbacks/trace.mjs';
import {verifyFactoryLedger} from './checked_factories.mjs';

const platform = 'host-callbacks-platform.mjs';
const fixture = join(root, 'tools/cli_equivalence/callbacks');
export function stageCallbacks(out, packaged) {
  assert.equal(packaged.callbackHost, hash(join(root, 'emitter/NAMED-CALLBACK-HOSTS.json')));
  for (const dir of ['reference', 'candidate', 'repeat']) {
    const dest = join(out, dir, platform);
    copyFileSync(join(fixture, platform), dest);
    assert.equal(hash(dest), hash(join(fixture, platform)));
  }
}

export function verifyCallbacks(dir, receipt, row) {
  const file = name => join(dir, name);
  assert.equal(receipt.policy, 'named-factories');
  const {hashes, names, declarations} = receipt;
  assert.deepEqual(receipt.hosts, ['host_event_function', 'host_timer_function']);
  assert.deepEqual(names, ['Named.mount', 'Named.handle']);
  assert.deepEqual(names.map(n => n.slice(6)).sort(), row.exports);
  assert.deepEqual(receipt.commands.map(c => [c.label, c.status, c.signal, c.error]),
    ['version','first','second','source','width','certificate'].map(label => [label, 0, null, undefined]));
  for (const [k, name] of Object.entries({plan:'plan.json', projection:'Projection.llbc', original:'Named.llbc',
    source:'Named.lean', module:'Named.olean', certificate:'Claims.lean', document:'unit.json',
    first:'first/Projection.lean', second:'second/Projection.lean'}))
    assert.equal(hash(file(name)), hashes[k]);
  assert.equal(hashes.first, hashes.source);
  assert.equal(hashes.second, hashes.source);
  assert.equal(hash(file('Probe.llbc')), row.input);
  assert.equal(hashes.original, row.input);
  const original = parseChecked(read(file('Probe.llbc')));
  const {edits, sites} = load(file('plan.json'));
  assert.equal(sites.length, 2);
  assert.equal(project(original, edits), read(file('Projection.llbc')));
  const model = readSource(read(file('Named.lean')), original, sites, ['mount','handle']);
  assert(model.helper);
  assert.deepEqual(declarations, [...names, ...model.program.steps.map(s => s.handler), model.helper]);
  const header = load(file('header.json'));
  assert.equal(header.llbc_sha256, row.input);
  assert.equal(header.lean_sha256, hashes.source);
  assert.equal(header.pointer_bytes, 8);
  const {data, proof} = certificate(model, header);
  assert.equal(JSON.stringify(data), read(file('unit.json')));
  assert.equal(proof, read(file('Claims.lean')));
  assert.deepEqual(receipt.claims, verifyFactoryLedger({...receipt.commands.at(-1),
    stdout:read(file('certificate.stdout')), stderr:read(file('certificate.stderr'))}, model));
  return {proof:hash(file('report.json')), document:hashes.document, declarations};
}

export async function checkCallbacks(_work, out, files) {
  const native = join(out, 'native');
  success(run('rustc', ['--edition=2024', '-C', 'overflow-checks=on', join(fixture, 'native.rs'), '-o', native]), 'native callback build');
  const expected = success(run(native, []), 'native transitions').trim().split('\n');
  assert.equal(expected.length, 64);
  save(join(out, 'transitions.json'), expected);
  const traces = {};
  for (const [id, {legacy, candidate}] of Object.entries(files)) {
    const exercise = async (key, js, shared) => {
      const api = await moduleAt(js), host = await moduleAt(join(out, key, platform));
      const observations = trace(api, host, expected, shared);
      replay(api, host, false);
      return observations;
    };
    const reference = await exercise('reference', legacy, false);
    assert.deepEqual(await exercise('candidate', candidate, true), reference);
    traces[id] = reference;
  }
  return {native:expected.length, traces};
}
