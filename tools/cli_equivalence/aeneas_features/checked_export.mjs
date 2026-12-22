// Private worker for aeneas-emit-js. The parent supplies one immutable
// Charon input on stdin. Only a freshly kernel-checked document goes back.
import assert from 'node:assert/strict';
import {mkdirSync, mkdtempSync, readFileSync, rmSync, writeFileSync} from 'node:fs';
import {tmpdir} from 'node:os';
import {join, resolve} from 'node:path';
import {bindWordNegations} from '../../aeneas_wrapping_neg_binding.mjs';
import {requireProcessSuccess} from '../../lean_rejection.mjs';
import {boundedBytes32, decisions32, target64} from '../../aeneas_target64_fixture.mjs';
import {functionalFixture} from '../../aeneas_functional_fixture.mjs';
import {requireEnumCompletion} from '../../aeneas_enum_checks.mjs';
import {requireClosedCompletion} from '../../aeneas_completion.mjs';
import {hash, load, read, root, save} from '../../cli_parity/checks.mjs';

import {writeEnvelope, verifyEnvelope} from './assignment_envelopes.mjs';
import {checkedDispatch, dispatchPins} from './checked_dispatch.mjs';
import {checkedBrowser, browserPins} from './checked_browser.mjs';
import {checkedCycle, cyclePins} from './checked_cycle.mjs';
import {checkedCollection} from './checked_collection.mjs';
import {checkedFactories} from './checked_factories.mjs';

const request = readFileSync(0);
const [bundle, stage, lean, expected, imports, policy, ...names] = process.argv.slice(2);
const hosts = imports === '' ? [] : imports.split(',');
const codec = policy === 'collection-codec';
const collection = codec || policy === 'collection-actions';
const envelopes = policy === 'byte-envelopes';
const cyclic = policy === 'silent-cycle';
const dispatch = policy === 'dispatched-browser';
const browser = policy === 'registered-browser';
const named = policy === 'named-factories';
const split = dispatch || browser || named || codec ? request.indexOf(10) : -1;
if (dispatch || browser || named || codec) assert(split > 0);
const input = request.subarray(split + 1);
const ordered = policy === 'hosted-values';
const results = /^result-module:[0-9]+(?:,[0-9]+)*$/.test(policy);
const payloads = policy.startsWith('payload-module:');
const byteControls = policy === 'byte-controls32' || policy === 'byte-controls64';
assert(dispatch || envelopes || byteControls || browser || cyclic || collection || named || ordered || results || payloads || ['scalar', 'bytes32', 'bytes64', 'records', 'enum-helpers', 'enum-results', 'word-bits', 'fixed32', 'word-methods', 'generic-module'].includes(policy));
const nominal = policy === 'records';
const methods = policy === 'word-methods';
const moduleName = cyclic ? 'Cycle' : methods ? 'Linked' : 'Probe';
const fixed32 = policy === 'fixed32';
const bounded = envelopes || policy === 'bytes32' || policy === 'bytes64';
if (named) assert.deepEqual(hosts, ['host_event_function', 'host_timer_function']);
else if (ordered) assert.deepEqual(hosts, ['mark', 'query_value']);
else assert(policy === 'scalar' || hosts.length === 0);
const grants = hosts.map(symbol => ({name: 'AuditSource.' + symbol, symbol}));
assert(hosts.every(name => /^[a-zA-Z_][a-zA-Z0-9_]*$/.test(name)));
assert.equal(new Set(hosts).size, hosts.length);
assert(names.length > 0 && names.length <= 256);
if (dispatch) assert.deepEqual(names, ['mount', 'on_event', 'unmount']);
else if (browser) assert.deepEqual(names, ['mount', 'unmount']);
else if (named) assert(names.length === 2 && names.every(name => /^Named\.[a-zA-Z_][a-zA-Z0-9_]*$/.test(name)));
else if (codec) assert(names.length === 10 && names.every(name => /^Probe\.[a-zA-Z_][a-zA-Z0-9_]*\.[a-zA-Z_][a-zA-Z0-9_]*$/.test(name)));
else if (collection) assert(names.length === 8 && names.every(name => /^Probe\.[a-zA-Z_][a-zA-Z0-9_]*$/.test(name)));
else assert(names.every(name => /^AuditSource\.[a-zA-Z_][a-zA-Z0-9_]*$/.test(name)));
assert.equal(new Set(names).size, names.length);
const evidence = process.env.VETCH_AENEAS_EVIDENCE;
const out = evidence === undefined ? mkdtempSync(join(tmpdir(), 'vetch-export-')) : resolve(evidence);
if (evidence !== undefined) mkdirSync(out);
const file = name => join(out, name);
const translator = join(bundle, 'aeneas');
const exporter = join(stage, 'ExportAeneasScalar.olean');
const driver = join(root, 'proof/RunAeneasScalar.lean');
const llbc = file('Probe.llbc'), raw = file(cyclic ? 'Cycle.lean' : 'Probe.lean');
const source = file(moduleName + '.lean'), compiled = file(moduleName + '.olean');
const document = file('unit.json'), cert = file('Claims.lean');
const pins = () => ({
  dispatch:dispatchPins(JSON.parse(expected).dispatch?.source),
  envelopes: hash(join(root,'tools/cli_equivalence/aeneas_features/assignment_envelopes.mjs')),
  browser: browserPins(),
  cycle: cyclePins(),
  codec: Object.fromEntries(['aeneas_text_specialization','aeneas_loop_exits','aeneas_borrowed_text_externals',
      'cli_equivalence/aeneas_features/checked_codec','cli_equivalence/aeneas_features/storage_witness']
      .map(name => [name, hash(join(root,'tools',name + '.mjs'))])),
    storageLaw:hash(join(root,'proof/AeneasStorageWitness.lean')),
    collectionWorker: hash(join(root,'tools/cli_equivalence/aeneas_features/checked_collection.mjs')),
    collection: Object.fromEntries(['source','writes','views','restore','format','ledger'].map(name =>
      [name, hash(join(root,'tools/aeneas_collection_' + name + '.mjs'))])),
    projection: hash(join(root,'tools/aeneas_callback_projection.mjs')),
  factories: hash(join(root,'tools/aeneas_named_factory_source.mjs')),
  factoryWorker: hash(join(root,'tools/cli_equivalence/aeneas_features/checked_factories.mjs')),
  negation: hash(join(root, 'tools/aeneas_wrapping_neg_binding.mjs')),
  worker: hash(import.meta.filename), translator: hash(translator), exporter: hash(exporter), driver: hash(driver),
  input: hash(llbc), lean: hash(lean)});

// Extract once, then check every closed section and its complete ledger
// independently. Only a fully checked list can reach the assembler.
function plan() {
  if (results) {
    const indices = policy.slice('result-module:'.length).split(',').map(Number);
    assert.equal(policy, 'result-module:' + indices.join(','));
    assert(indices.length && indices.length < names.length);
    assert(indices.every((v, i) => Number.isSafeInteger(v) && v >= 0 && v < names.length && (!i || indices[i - 1] < v)));
    return {grouped: {tagged_indices: indices}, parts: [
      {key: 'tagged', role: 'tagged-results', roots: names.filter((_, i) => indices.includes(i))},
      {key: 'scalar', role: 'bound-scalar-results', roots: names.filter((_, i) => !indices.includes(i))},
    ]};
  }
  const roles = policy.slice('payload-module:'.length).split(',');
  assert.equal(roles.length, names.length);
  const parts = roles.map((role, i) => {
    assert(['payload-outputs', 'nested-payload-outputs', 'payload-records', 'payload-reads',
      'payload-maps', 'payload-pairs', 'nested-payload-reads'].includes(role));
    return {key: 'part' + i, role, roots: [names[i]]};
  });
  return {grouped: [], parts};
}

function checkedGroup({identity, extractedHash, code, original, kernel, run, f}) {
  const {grouped, parts} = plan();
  const target = target64({kernel: f.kernel, run: (label, _tool, argv) => f.run(label, lean, argv)}, file, moduleName);
  assert.equal(target.header.llbc_sha256, identity.input);
  const moduleHash = hash(compiled);
  const requests = parts.map(({key, role, roots}) =>
    [moduleName, roots.join(','), file(key + '.json'), file(key + '.lean'), key + '.json',
      '--closed-calls', ...target.flags, '--' + role]);
  const answers = file('outcomes.json');
  requireProcessSuccess(run('export', lean, ['-j1', '-DwarningAsError=true', '--run', driver,
    '--batch', moduleName, save(file('requests.json'), requests), answers]), 'section export');
  assert.deepEqual(load(answers), requests.map(() => ({exit_code: 0, error: ''})));
  const section = {};
  for (const {key, role, roots} of parts) {
    const data = file(key + '.json'), path = file(key + '.lean');
    const raw = read(data), cert = read(path);
    const layout = role === 'nested-payload-reads' ? 'nested_reads'
      : role === 'nested-payload-outputs' ? 'nested_payloads' : role.replaceAll('-', '_');
    const envelope = 'aeneas_' + layout;
    const document = JSON.parse(raw);
    assert.deepEqual(Object.keys(document), [envelope]);
    const unit = document[envelope];
    assert.deepEqual(unit.source_target, target.header);
    const declarations = unit.functions.map(fn => fn.name);
    assert.deepEqual(declarations.slice(0, roots.length), roots);
    const proof = kernel(key + '-certificate', [path]);
    const ledger = requireClosedCompletion(proof, cert, key + ' section', declarations.length);
    for (const [, list] of ledger.matchAll(/depends on axioms: \[([^\]]*)\]/g))
      assert(list.split(',').every(name => ['propext', 'Classical.choice', 'Quot.sound'].includes(name.trim())));
    assert.equal(read(data), raw);
    assert.equal(read(path), cert);
    if (results) grouped[key] = raw;
    else grouped.push(raw);
    section[key] = {roots, declarations, document: hash(data), certificate: hash(path)};
  }
  const document = save(file('unit.json'), grouped);
  const hashes = {document: hash(document), source: hash(source), module: hash(compiled)};
  assert.equal(original, hashes.source);
  assert.equal(moduleHash, hashes.module);
  assert.deepEqual(identity, pins());
  assert.equal(hash(raw), extractedHash);
  const declarations = Object.values(section).flatMap(s => s.declarations);
  Object.assign(f.receipt, {identity, policy, hosts, names, declarations, section, extractedHash, hashes, complete: true});
  f.save();
  return JSON.stringify({document: read(document), source: code});
}

async function checked() {
  // The fixture constructs the search path from the fresh directory, the
  // pinned stage and the pinned bundle. Never inherit an extra module root.
  delete process.env.LEAN_PATH;
  if (dispatch) {
    for (const key of Object.keys(process.env)) {
      if (key.startsWith('AENEAS_') || key.startsWith('LLBC_')) delete process.env[key];
    }
  }
  if (browser) {
    for (const name of ['ORDERED_REMOVAL_WITNESS', 'AENEAS_APP_ROLES', 'AENEAS_NAMED_SITES'])
      delete process.env[name];
  }
  process.env.LEAN_NUM_THREADS = '1';
  const f = functionalFixture({root, stage, bundle, out, lean});
  writeFileSync(llbc, input, {flag: 'wx'});
  const identity = pins();
  assert.deepEqual(identity, {...JSON.parse(expected), input: identity.input}, 'checked worker or toolchain changed after linking');
  const run = (label, tool, args) => {
    const result = f.invoke(label, tool, args, undefined, out, 240000);
    if (result.status !== 0 || result.error || result.signal) {
      process.stderr.write(result.stdout ?? '');
      process.stderr.write(result.stderr ?? '');
    }
    return result;
  };
  const kernel = (label, args) => run(label, lean, [...f.kernel, ...args]);
  assert.equal(f.run('version', translator, ['-version']).trim(), 'aeneas nightly-2026.12.06-7d2dc39');
  if (dispatch) {
    const plan = request.subarray(0, split).toString('utf8');
    const result = await checkedDispatch({input, plan, file, identity, names, policy, f, stage, bundle, lean});
    assert.deepEqual(identity, pins());
    f.save();
    return result;
  }
  if (browser) {
    const plan = request.subarray(0, split).toString('utf8');
    const result = checkedBrowser({input, plan, file, identity, names, policy, f, out, bundle, lean});
    assert.deepEqual(identity, pins());
    f.save();
    return result;
  }
  if (collection) {
    const plan = codec ? request.subarray(0, split).toString('utf8') : undefined;
    const result = checkedCollection({plan, file, identity, policy, names, translator, lean, f, kernel, run});
    assert.deepEqual(identity, pins());
    f.save();
    return result;
  }
  if (named) {
    const plan = request.subarray(0, split).toString('utf8');
    const result = checkedFactories({file, identity, policy, plan, names, hosts, translator, lean, f, kernel, run});
    assert.deepEqual(identity, pins());
    f.save();
    return result;
  }
  const cycle = cyclic ? checkedCycle({input, file, names, kernel}) : undefined;
  if (envelopes) mkdirSync(file('metadata'));
  const extraction = envelopes ? writeEnvelope(out, input) : cycle?.path ?? llbc;
  const extracted = run('extract', translator, ['-backend', 'lean', ...(nominal ? ['-emit-json'] : []), extraction, '-dest', out, '-namespace', 'AuditSource']);
  requireProcessSuccess(extracted, 'Aeneas translation');
  assert.doesNotMatch(extracted.stdout + extracted.stderr, /partial file|could not translate|ignoring the body/i);
  const extractedHash = hash(raw);
  if (methods) {
    // Keep the translator's output untouched. Only the linked module can
    // provide a checked functional body, with no opaque negation axioms.
    const linked = bindWordNegations(read(raw), load(llbc));
    assert.notEqual(linked, read(raw));
    writeFileSync(file('Linked.llbc'), input, {flag: 'wx'});
    writeFileSync(source, linked, {flag: 'wx'});
  }
  const code = read(source);
  assert.doesNotMatch(code, /^\s*opaque\s|\b(?:sorry|sorryAx|admit)\b/m);
  const assumed = [...code.matchAll(/^\s*axiom\s+(\S+)/gm)].map(match => match[1]);
  assert.deepEqual(assumed.toSorted(), hosts.toSorted());
  const original = hash(source);
  requireProcessSuccess(kernel('source', ['-o', compiled, source]), 'Aeneas module');
  if (results || payloads) return checkedGroup({identity, extractedHash, code, original, kernel, run, f});
  const requests = ['--run', driver, moduleName, names.join(','), document, cert, 'unit.json', '--closed-calls'];
  const metadata = file('translation.json');
  const translation = nominal ? hash(metadata) : undefined;
  const enums = policy === 'enum-helpers' || policy === 'enum-results';
  if (enums || policy === 'word-bits' || policy === 'generic-module') requests.push('--' + policy);
  if (nominal) requests.push('--nominal-types', metadata, llbc);
  if (bounded || fixed32 || byteControls || methods || hosts.length) {
    const target = fixed32 || policy === 'byte-controls32' ? decisions32 : policy === 'bytes32' ? boundedBytes32 : target64;
    const width = target({kernel: f.kernel, run: (label, _tool, args) => f.run(label, lean, args)}, file, moduleName);
    if (byteControls) {
      assert.equal(width.header.llbc_sha256, identity.input);
      requests.push('--' + policy, ...width.flags.slice(1));
    } else requests.push(...width.flags);
    if (methods) {
      assert.equal(width.header.llbc_sha256, identity.input);
      requests.push('--word-methods');
    }
    if (hosts.length) requests.push(ordered ? '--hosted-values' : '--static-text-host', '--host-declarations', save(file('grants.json'), grants));
  }
  requireProcessSuccess(run('export', lean, ['-j1', '-DwarningAsError=true', ...requests]), 'functional export');
  const doc = load(document);
  const unit = methods ? doc.guarded_word_methods : policy === 'enum-results' ? doc.aeneas_enum_results : doc;
  const declarations = unit.functions.map(f => f.name);
  assert.deepEqual(declarations.slice(0, names.length), names);
  const hashes = () => ({source: hash(source), module: hash(compiled),
    document: hash(document), certificate: hash(cert)});
  const before = hashes(), bytes = readFileSync(document);
  const proof = kernel('certificate', cyclic ? ['-o', file('Claims.olean'), cert] : [cert]);
  const ledger = enums
    ? requireEnumCompletion(proof, read(cert), unit, 'functional enum CLI')
    : requireClosedCompletion(proof, read(cert), 'functional CLI', declarations.length);
  if (methods) {
    // Aeneas alone misses MIN % -1. Require a separate checked equation
    // on the actual remainder entry in addition to all ordinary claims.
    const expected = unit.functions.flatMap((fn, i) =>
      fn.body[0] === 'bind' && fn.body[2][0] === 'try_signed_rem' ? ['checked_eq' + i] : []);
    assert.equal(expected.length, 1);
    for (const matches of [read(cert).matchAll(/^theorem (checked_eq\d+)\b/gm),
      read(cert).matchAll(/^#print axioms (checked_eq\d+)$/gm),
      ledger.matchAll(/^'AeneasCallsArtifact\.(checked_eq\d+)' depends on axioms:/gm)])
      assert.deepEqual([...matches].map(m => m[1]), expected);
    assert.equal(hash(file('Linked.llbc')), identity.input);
  }
  const standard = ['propext', 'Classical.choice', 'Quot.sound'];
  if (hosts.length) {
    if (!ordered) assert.deepEqual(declarations, names);
    const entries = [...ledger.matchAll(/'AeneasCallsArtifact\.(\w+)' depends on axioms: \[([^\]]+)\]/g)];
    assert.equal(entries.length, declarations.length * 2 + 1);
    for (const [, key, list] of entries) {
      const allowed = key === 'json_matches' ? standard : [...standard, ...grants.map(g => g.name)];
      assert.deepEqual(list.split(/,\s*/).sort(), allowed.toSorted(), key);
    }
  } else {
    for (const [, list] of ledger.matchAll(/depends on axioms: \[([^\]]*)\]/g))
      assert(list.split(',').every(name => standard.includes(name.trim())));
  }
  assert.deepEqual(identity, pins());
  if (cycle) {
    f.receipt.cycle = cycle.certify();
    assert.deepEqual(identity, pins());
  }
  if (envelopes) f.receipt.envelopes = verifyEnvelope(out, input);
  if (nominal) assert.equal(hash(metadata), translation);
  assert.equal(extractedHash, hash(raw));
  assert.equal(original, before.source);
  assert.deepEqual(before, hashes());
  assert.deepEqual(bytes, readFileSync(document));
  Object.assign(f.receipt, {identity, policy, translation, hosts, names, declarations, extractedHash, hashes: before, complete: true});
  f.save();
  if (bounded || fixed32 || byteControls || methods || hosts.length) return JSON.stringify({document: bytes.toString('utf8'), source: code});
  return bytes;
}

try {
  process.stdout.write(await checked());
} finally {
  if (evidence === undefined) rmSync(out, {recursive: true, force: true});
}
