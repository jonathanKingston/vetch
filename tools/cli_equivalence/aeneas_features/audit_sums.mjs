// Replay the whole and single-root declarations on one extraction.
// A combined module consumes the very documents checked here, preserving
// their exact byte representations and their original source identity.
import assert from 'node:assert/strict';
import {join, resolve} from 'node:path';
import {fixture} from './audit_fixture.mjs';
import {target64} from '../../aeneas_target64_fixture.mjs';
import {requireClosedCompletion} from '../../aeneas_completion.mjs';
import * as results from '../../aeneas_tagged_results_cases.mjs';
import * as payload from '../../aeneas_payload_module_cases.mjs';
import * as size from '../../aeneas_payload_observers_cases.mjs';
import {absent, hash, load, matchPair, pair, read, refusal, root, run, save, success}
  from '../../cli_parity/checks.mjs';

assert.equal(process.argv.length, 7, 'expected INPUT BUNDLE CLEAN_BUILD CLI_WORK NEW_DIRECTORY');
const id = process.argv[2];
assert(['payload_enum', 'result_try'].includes(id));
const [bundle, build, work, out] = process.argv.slice(3).map(p => resolve(p));
const {f, file, emitter, rust, proofs, compare} = fixture(id, bundle, build, work, out);
const result = id === 'result_try';
const names = result ? results.allNames : payload.names;
const moduleName = result ? 'Probe' : 'Payload';
const ns = 'AuditSource';
f.receipt.extraction = f.extract(moduleName, ns, rust, false, id);
assert.doesNotMatch(read(file(moduleName + '.lean')), /\b(?:sorry|sorryAx|admit)\b|^\s*(?:axiom|opaque)\s/m);
const {artifacts, flags, header, llbc} = target64(f, file, moduleName);
const targets = new Map();
const roots = selected => selected.map(n => ns + '.' + n);
const manifest = (selected, bound) => ({roots: roots(selected),
  exports: selected.map((name, index) => ({name, function: index})), boundary: 'checked_rust_scalars',
  ...(bound ? {source_artifacts: artifacts} : {})});

const selections = [];
function add(stem, selected, role, count, mode = role) {
  const bound = role !== 'scalar_results';
  selections.push({stem, selected, role: 'aeneas_' + role, count, bound, flag: '--' + mode.replaceAll('_', '-')});
}
if (result) {
  const tagged = results.names;
  const plain = names.filter(n => !tagged.includes(n));
  const counts = [1, 2, 2, 4, 2, 3, 2, 3];
  for (const [i, name] of names.entries())
    add(name, [name], tagged.includes(name) ? 'tagged_results' : 'scalar_results', counts[i]);
  add('tagged', tagged, 'tagged_results', 5);
  add('plain', plain, 'bound_scalar_results', 6);
} else {
  add('shape', ['shape'], 'payload_outputs', 1);
  add('event', ['event'], 'nested_payloads', 3, 'nested_payload_outputs');
  add('perimeter', ['perimeter'], 'payload_reads', 2);
  add('pair', ['pair'], 'payload_pairs', 1);
  add('score', ['score'], 'nested_reads', 2, 'nested_payload_reads');
  add('tag', ['tag'], 'payload_records', 2);
  add('tagged_size', ['tagged_size'], 'payload_records', 4);
  add('reshape', ['reshape'], 'payload_maps', 1);
}
assert.deepEqual(selections.slice(0, names.length).map(s => s.stem), names);
const requests = selections.map(({stem, selected, bound, flag}) =>
  f.exportArgs(moduleName, roots(selected), stem, [...(bound ? flags : []), flag]).slice(3));
f.run('export', 'lean', ['-j1', '-DwarningAsError=true', '--run', join(root, 'proof/RunAeneasScalar.lean'),
  '--batch', moduleName, save(file('requests.json'), requests), file('outcomes.json')], undefined, out, 240000);
assert.deepEqual(load(file('outcomes.json')), selections.map(() => ({exit_code: 0, error: ''})));

function produce(stem, doc, selected, bound, flag) {
  const selection = manifest(selected, bound);
  const spec = save(file(stem + '-selection.json'), selection);
  const js = file(stem + '.mjs'), repeat = file(stem + '-repeat.mjs');
  for (const dest of [js, repeat]) {
    absent(pair(dest));
    success(run(emitter, ['aeneas', doc, spec, dest, flag], {PATH: ''}), stem);
  }
  matchPair(js, repeat);
  targets.set(stem, js);
  if (!bound) return;
  const wrong = structuredClone(selection);
  wrong.source_artifacts.lean_module += ' ';
  const bad = file(stem + '-stale.mjs');
  absent(pair(bad));
  const args = ['aeneas', doc, save(file(stem + '-stale.json'), wrong), bad, flag];
  refusal(f.invoke(stem + '-stale', emitter, args), stem,
    'scalar unit refused: Aeneas source artifact byte binding mismatch', pair(bad));
}

for (const {stem, selected, role, count, bound, flag} of selections) {
  const cert = file(stem + '.lean'), doc = file(stem + '.json');
  const raw = load(doc);
  assert.deepEqual(Object.keys(raw), [role]);
  const unit = raw[role];
  if (bound) assert.deepEqual(unit.source_target, header);
  const declarations = unit.functions.map(fn => fn.name);
  assert.deepEqual(declarations.slice(0, selected.length), roots(selected));
  assert.equal(declarations.length, count, stem);
  const kernel = f.invoke(stem + '-kernel', 'lean', [...f.kernel, cert], undefined, out, 240000);
  const ledger = requireClosedCompletion(kernel, read(cert), stem, count);
  for (const [, list] of ledger.matchAll(/depends on axioms: \[([^\]]*)\]/g))
    assert(list.split(',').every(a => ['propext', 'Classical.choice', 'Quot.sound'].includes(a.trim())));
  proofs[stem] = {document: hash(doc), certificate: hash(cert), declarations};
  if (selected.length === 1) produce(stem, doc, selected, bound, flag);
}
function document(stem) {
  const path = file(stem + '.json');
  assert.equal(hash(path), proofs[stem].document);
  return read(path);
}
const combined = result ? {tagged_indices: results.names.map(n => names.indexOf(n)),
  tagged: document('tagged'), scalar: document('plain')} : names.map(document);
const doc = save(file('module.json'), combined);
f.receipt.module = hash(doc);
produce('module', doc, names, true, result ? '--result-module' : '--payload-module');

const driver = join(root, 'tools', id + '_native.rs');
f.run('rustc', 'rustc', ['--edition=2024', '-C', 'overflow-checks=on', driver, '-o', file('native')]);
const input = result ? results.commands : payload.commands.join('\n') + '\n';
const native = f.run('rows', file('native'), [], input);
f.receipt.native = {driver: hash(driver), answers: hash(file('rows.stdout')), count: native.trimEnd().split('\n').length};
if (!result) f.receipt.stricterLateRefusals = 12;
await compare(llbc, names, targets, (api, legacy) => {
  if (result) assert.deepEqual(results.checkAll(api, native), results.expected);
  else if (Object.keys(api).length === 1) {
    // Only tagged_size has an additional successful owned command.
    assert.deepEqual(Object.keys(api), size.names);
    const lines = native.trimEnd().split('\n');
    const answers = lines.filter((_, i) => payload.commands[i].startsWith('tagged_size '));
    assert.deepEqual(size.check(api, answers.join('\n') + '\n'), size.expected);
  } else {
    assert.deepEqual(payload.check(api, native), payload.expected);
    payload.lateInvalid(api, legacy);
  }
});
