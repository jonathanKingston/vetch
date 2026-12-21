// Exercise the actual positional command against a frozen production binary.
// Every request starts a fresh compiler and gets its own Lean certificate.
import assert from 'node:assert/strict';
import {spawnSync} from 'node:child_process';
import {createHash} from 'node:crypto';
import {copyFileSync, cpSync, mkdirSync, readFileSync} from 'node:fs';
import {join, resolve} from 'node:path';
import {requireClosedCompletion} from '../../aeneas_completion.mjs';
import {Contracts, artifacts, hash, load, matchPair, read, root, run, save, success}
  from '../../cli_parity/checks.mjs';
import {requireGuard} from './audit_methods.mjs';
import {bindWordNegations} from '../../aeneas_wrapping_neg_binding.mjs';
import {checkPayloads, verifyPayloadGroup} from './public_payloads.mjs';
import {checkResults, verifyResultGroup} from './public_results.mjs';
import {checkModels, checkCodecs, verifyModel} from './public_models.mjs';
import {checkCallbacks, stageCallbacks, verifyCallbacks} from './public_callbacks.mjs';
import {checkHostLedger, checkHosts, stageHosts} from './public_hosts.mjs';
import {challengeEnvelope, verifyEnvelope} from './assignment_envelopes.mjs';
import {checkDispatch, stageDispatch, verifyDispatch} from './public_dispatch.mjs';
import {checkBrowser, stageBrowser, verifyBrowser} from './public_browser.mjs';
import {checkCycles, verifyCycle} from './public_cycles.mjs';
import {checkGenerics} from './public_generics.mjs';
import {checkWords} from './public_words.mjs';
import {checkBytes} from './public_bytes.mjs';
import {checkCounter} from './public_counter.mjs';
import {checkRecords} from './public_records.mjs';
import {checkValues} from './public_values.mjs';
import {checkObservers} from './public_observers.mjs';
import {checkEnumKernel} from './audit_enums.mjs';

const groups = {
  scalars: [40, /^(?:counter|core|host|checked_add|add-[0-7]|adjust|calls|sequence|branching|generated-.+)$/, checkValues],
  records: [6, /^(?:snapshot|rewrite|record-pair|empty-records|record_keyword|loop-proof)$/, checkRecords],
  observers: [6, /^(?:bridge-(?:host|wasm32)|numeric_enum(?:-compact)?|try_from_enum(?:_compact)?)$/, checkObservers],
  bytes: [26, /^(?:index-(?:host|wasm32)|byte_index|scanner-.+|guard-(?:[0-7]|all|default|readable|compact)|comparison-write|guard-body-use)$/, checkBytes],
  words: [2, /^(?:bit_ops|wrapping_checked)$/, checkWords],
  codecs: [5, /^todo_json_fixture(?:-[0-3])?$/, checkCodecs],
  models: [5, /^todo(?:-[0-3])?$/, checkModels],
  callbacks: [2, /^host_callbacks-(?:false|true)$/, checkCallbacks],
  hosts: [2, /^typed_host-(?:false|true)$/, checkHosts],
  dispatch: [1, /^original$/, checkDispatch],
  application: [1, /^revised$/, checkBrowser],
  cycles: [1, /^loops$/, checkCycles],
  generics: [1, /^generics$/, checkGenerics],
  results: [1, /^result_try$/, checkResults],
  payloads: [1, /^payload_enum$/, checkPayloads],
};
const group = process.argv[2]?.startsWith('--') ? process.argv.splice(2, 1)[0].slice(2) : 'scalars';
assert(Object.hasOwn(groups, group), 'unknown command comparison');
assert.equal(process.argv.length, 5, 'expected [--GROUP] AENEAS_PACKAGE CLI_WORK NEW_DIRECTORY');
const [size, pattern, exercise] = groups[group];
const bounded = group === 'bytes', words = group === 'words';
const records = group === 'records', generics = group === 'generics';
const [pkg, work, out] = process.argv.slice(2).map(p => resolve(p));
const exe = join(pkg, 'aeneas-emit-js'), packaged = load(join(pkg, 'package.json'));
const before = join(work, 'target-reference/debug/llbc-emit-js');
const prior = load(join(work, 'equivalence/report.json'));
assert.equal(prior.reference, '3769bd9cf01e5d05ab036a0cef144ded7c1ea92b');
assert.equal(hash(before), prior.legacy);
assert.equal(hash(exe), packaged.sha256);
const admitted = load(join(work, 'reviewed/report.json')).paired;
assert.deepEqual(prior.invalidLegacy.map(r => r.id), ['keywords', 'partial']);
const inventory = Object.keys(admitted).filter(id => !prior.invalidLegacy.some(r => r.id === id))
  .map(id => [id, prior.cases[id].bindings, prior.cases[id].reference.artifacts]);
assert.equal(inventory.length, 101);
const fingerprint = createHash('sha256').update(JSON.stringify(inventory)).digest('hex');
assert.equal(fingerprint, '156744041dbc2a0d987ef5f89b84b34a58f24b6093a66d19b97fdba738b9e787');
const selected = inventory.map(([id]) => id).filter(id => pattern.test(id));
assert.equal(selected.length, size);
const pending = inventory.map(([id]) => id).filter(id => !selected.includes(id));

function expand(p) {
  assert.match(p, /^(repo|run)\//);
  return resolve(p.startsWith('repo/') ? root : work, p.slice(p.indexOf('/') + 1));
}
const file = name => join(out, name);
mkdirSync(out);
for (const dir of ['reference', 'candidate', 'repeat', 'evidence']) mkdirSync(file(dir));
const ordered = group === 'hosts';
if (group === 'callbacks') stageCallbacks(out, packaged);
if (group === 'application') stageBrowser(work, out);
if (group === 'dispatch') stageDispatch(work, out);
if (ordered) stageHosts(out, packaged);
const runtime = {};
for (const name of ['scalar', 'scalar-add']) {
  const original = join(work, 'inputs', name + '.mjs');
  runtime[name] = hash(original);
  copyFileSync(original, file('reference/' + name + '.mjs'));
  assert.equal(hash(original), hash(join(work, 'equivalence/legacy/dist', name + '.mjs')));
}
mkdirSync(file('browser'));
copyFileSync(join(root, 'browser/host.mjs'), file('browser/host.mjs'));
cpSync(join(root, 'node_modules/d3-format'), file('node_modules/d3-format'), {recursive: true});
const types = new Contracts(out), cases = {}, files = {};
function invoke(id, label, row, input, bindings, js) {
  const dir = file('evidence/' + id + '-' + label);
  // A complete application invokes the full source and role checker,
  // including its mutation controls, on each of the two invocations.
  const result = ['application','dispatch'].includes(group) ? spawnSync(exe, [input, js, bindings],
    {cwd: root, encoding:'utf8', timeout: group === 'dispatch' ? 5400000 : 900000, env:{...process.env, VETCH_AENEAS_EVIDENCE:dir}}) :
    run(exe, [input, js, bindings], {VETCH_AENEAS_EVIDENCE: dir});
  assert.equal(success(result, id), '');
  assert.equal(result.stderr, '');
  const path = join(dir, 'report.json'), receipt = load(path);
  assert.equal(receipt.complete, true);
  assert.equal(receipt.identity.input, row.input);
  for (const name of ['exporter', 'lean', 'translator', 'driver', 'worker', 'negation', 'factoryWorker', 'projection', 'factories']) {
    assert.equal(receipt.identity[name], packaged[name]);
  }
  assert.deepEqual(receipt.identity.cycle, packaged.cycle);
  assert.deepEqual(receipt.identity.browser, packaged.browser);
  assert.equal(receipt.identity.envelopes, packaged.envelopes);
  if (id === 'guard-body-use') {
    challengeEnvelope(readFileSync(input));
    assert.deepEqual(receipt.envelopes, verifyEnvelope(dir, readFileSync(input)));
    assert.equal(load(join(dir, 'envelopes.json')).length, 2);
  } else assert.equal(receipt.envelopes, undefined);
  assert.deepEqual(receipt.identity.dispatch, packaged.dispatch);
  if (group === 'dispatch') return verifyDispatch(dir,receipt,row);
  if (group === 'application') return verifyBrowser(dir, receipt, row);
  assert.deepEqual(receipt.identity.collection, packaged.collection);
  assert.equal(receipt.identity.collectionWorker, packaged.collectionWorker);
  assert.deepEqual(receipt.identity.codec, packaged.codec);
  assert.equal(receipt.identity.storageLaw, packaged.storageLaw);
  if (group === 'models' || group === 'codecs') return verifyModel(dir, receipt, row, group === 'codecs');
  if (group === 'callbacks') return verifyCallbacks(dir, receipt, row);
  if (group === 'results') return verifyResultGroup(dir, receipt, row);
  if (group === 'payloads') return verifyPayloadGroup(dir, receipt, row);
  const hosted = ordered || id === 'host';
  const methods = id === 'wrapping_checked';
  const cyclic = group === 'cycles';
  const moduleName = cyclic ? 'Cycle' : methods ? 'Linked' : 'Probe';
  const fixed32 = id === 'bridge-wasm32';
  const profile = id === 'guard-body-use' ? 'byte-envelopes' : cyclic ? 'silent-cycle' : ordered ? 'hosted-values' : generics ? 'generic-module' : methods ? 'word-methods' : fixed32 ? 'fixed32' : words ? 'word-bits' : bounded ? (id.includes('wasm32') ? 'bytes32' : 'bytes64') :
    records ? 'records' : id.startsWith('numeric_enum') ? 'enum-helpers' :
    id.startsWith('try_from_enum') ? 'enum-results' : 'scalar';
  assert.equal(receipt.policy, profile);
  if (records) assert.equal(hash(join(dir, 'translation.json')), receipt.translation);
  if (ordered || bounded || fixed32 || methods) {
    const doc = load(join(dir, 'unit.json')), header = load(join(dir, 'header.json'));
    assert.deepEqual((methods ? doc.guarded_word_methods : doc).source_target, header);
    assert.equal(header.module_name, moduleName);
    assert.equal(header.pointer_bytes, fixed32 || profile === 'bytes32' ? 4 : 8);
    assert.equal(header.lean_pointer_bits, 64);
    assert.equal(header.target_key, load(input).translated.target_information[0].key);
    assert.equal(header.llbc_sha256, row.input);
    assert.equal(header.lean_sha256, receipt.hashes.source);
  }
  assert.deepEqual(receipt.hosts, ordered ? ['mark', 'query_value'] : hosted ? ['format_count', 'set_element_text'] : []);
  assert.deepEqual(receipt.commands.map(c => [c.label, c.status, c.signal, c.error]),
    ['version', 'extract', 'source', ...(hosted || bounded || fixed32 || methods ? ['width'] : []), 'export', 'certificate', ...(cyclic ? ['routing', 'silent'] : [])].map(tag => [tag, 0, null, undefined]));
  assert.equal(hash(join(dir, 'Probe.llbc')), row.input);
  assert.equal(hash(join(dir, cyclic ? 'Cycle.lean' : 'Probe.lean')), receipt.extractedHash);
  if (cyclic) verifyCycle(dir, receipt, input);
  if (methods) {
    assert.equal(hash(join(dir, 'Linked.llbc')), row.input);
    assert.equal(read(join(dir, 'Linked.lean')),
      bindWordNegations(read(join(dir, 'Probe.lean')), load(join(dir, 'Probe.llbc'))));
  }
  for (const [k, name] of Object.entries({document: 'unit.json', source: moduleName + '.lean',
    module: moduleName + '.olean', certificate: 'Claims.lean'})) {
    assert.equal(hash(join(dir, name)), receipt.hashes[k]);
  }
  const document = load(join(dir, 'unit.json'));
  const unit = methods ? document.guarded_word_methods : profile === 'enum-results' ? document.aeneas_enum_results : document;
  const declarations = unit.functions.map(f => f.name);
  assert.deepEqual(declarations, receipt.declarations);
  if (generics) {
    assert.equal(declarations.length, 22);
    assert.deepEqual(receipt.names.map(n => n.replace(/^AuditSource\./, '')).sort(), row.exports);
    assert.deepEqual(unit.records[2], {name: 'AuditSource.Pair',
      fields: [{name: 'left', ty: 'i32'}, {name: 'right', ty: 'i32'}]});
  }
  if (words) {
    assert.deepEqual(declarations, methods ?
      [...receipt.names, 'AuditSource.or_zero', 'AuditSource.found'] : receipt.names);
    assert.deepEqual(receipt.names.map(n => n.replace(/^AuditSource\./, '')).sort(), row.exports);
  }
  assert.deepEqual(declarations.slice(0, row.exports.length), receipt.names);
  if (id === 'counter' || id === 'core')
    assert.deepEqual(declarations, ['AuditSource.update_count', 'AuditSource.update_mut', 'AuditSource.Counter.update']);
  const ledger = receipt.commands.find(c => c.label === 'certificate');
  const resultLog = {...ledger, stdout: read(join(dir, 'certificate.stdout')),
    stderr: read(join(dir, 'certificate.stderr'))};
  const certificate = read(join(dir, 'Claims.lean'));
  const ledgerText = requireClosedCompletion(resultLog, certificate, id, declarations.length);
  if (ordered) checkHostLedger(ledgerText, receipt, row);
  if (methods) requireGuard(certificate, ledgerText, receipt.names.map(n => n.slice('AuditSource.'.length)));
  if (profile.startsWith('enum-')) checkEnumKernel(resultLog, certificate, unit,
    profile === 'enum-results' ? 'try_from_enum' : 'numeric_enum', 'module');
  return {proof: hash(path), document: receipt.hashes.document, declarations};
}
for (const id of selected) {
  const row = prior.cases[id], argv = row.reference.argv;
  assert.equal(argv.length, 3);
  const input = expand(argv[0]), bindings = expand(argv[2]);
  const check = () => {
    assert.equal(hash(input), row.input);
    assert.equal(hash(bindings), row.bindings);
  };
  check();
  const legacy = file('reference/' + id + '.mjs'), candidate = file('candidate/' + id + '.mjs');
  const result = run(before, [input, legacy, bindings], {PATH: ''});
  assert.equal(success(result, id), '');
  assert.equal(result.stderr, '');
  assert.deepEqual(artifacts(legacy), row.reference.artifacts);
  check();
  const evidence = invoke(id, 'first', row, input, bindings, candidate);
  check();
  const repeated = file('repeat/' + id + '.mjs');
  const again = invoke(id, 'second', row, input, bindings, repeated);
  check();
  assert.equal(evidence.document, again.document);
  assert.deepEqual(evidence.declarations, again.declarations);
  matchPair(candidate, repeated);
  types.compare(await types.surface(legacy, row.exports), await types.surface(candidate, row.exports),
    Object.fromEntries(row.exports.map(n => [n, n])));
  files[id] = {legacy, candidate};
  cases[id] = {bindings: row.bindings, input: row.input, reference: artifacts(legacy),
    output: artifacts(candidate), evidence, again};
  console.log('Checked', id, evidence.declarations.length, 'declarations');
}
types.check();
const observations = await exercise(work, out, files);
if (group === 'scalars') observations.browserPackage = await checkCounter(out, files);
assert.equal(hash(before), prior.legacy);
assert.equal(hash(exe), packaged.sha256);
save(file('report.json'), {complete: true, fingerprint, reference: prior.legacy,
  command: packaged.sha256, runtime, cases, pending, observations});
console.log('Stock Aeneas positional commands', selected.length, observations);
