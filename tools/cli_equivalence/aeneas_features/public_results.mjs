// A mixed module has two disjoint certificates. Reopen both checked
// documents, bind each to the same extraction and account for every root.
import assert from 'node:assert/strict';
import {spawnSync} from 'node:child_process';
import {join} from 'node:path';
import {allNames, checkAll, commands, expected, names} from '../../aeneas_tagged_results_cases.mjs';
import {requireClosedCompletion} from '../../aeneas_completion.mjs';
import {hash, load, moduleAt, read, root, run, save, success} from '../../cli_parity/checks.mjs';

export function verifyResultGroup(dir, receipt, row) {
  const file = name => join(dir, name);
  const tagged = names.map(n => allNames.indexOf(n));
  const roots = allNames.map(n => 'AuditSource.' + n);
  assert.deepEqual(receipt.names, roots);
  assert.deepEqual([...allNames].sort(), row.exports);
  assert.equal(receipt.policy, 'result-module:' + tagged.join(','));
  assert.deepEqual(receipt.hosts, []);
  assert.equal(hash(file('Probe.llbc')), row.input);
  assert.equal(hash(file('Probe.lean')), receipt.extractedHash);
  assert.equal(receipt.hashes.source, receipt.extractedHash);
  assert.equal(hash(file('Probe.olean')), receipt.hashes.module);
  assert.equal(hash(file('unit.json')), receipt.hashes.document);
  const header = load(file('header.json')), combined = load(file('unit.json'));
  assert.equal(header.pointer_bytes, 8);
  assert.equal(header.lean_pointer_bits, 64);
  assert.equal(header.llbc_sha256, row.input);
  assert.equal(header.lean_sha256, receipt.hashes.source);
  assert.deepEqual(combined.tagged_indices, tagged);
  assert.deepEqual(receipt.commands.map(c => [c.label, c.status, c.signal, c.error]),
    ['version', 'extract', 'source', 'width', 'export', 'tagged-certificate', 'scalar-certificate'].map(label => [label, 0, null, undefined]));
  const declarations = [];
  for (const [key, role, count] of [['tagged', 'aeneas_tagged_results', 5], ['scalar', 'aeneas_bound_scalar_results', 6]]) {
    const section = receipt.section[key];
    const selection = roots.filter((_, i) => tagged.includes(i) === (key === 'tagged'));
    assert.deepEqual(section.roots, selection);
    assert.equal(hash(file(key + '.json')), section.document);
    assert.equal(hash(file(key + '.lean')), section.certificate);
    assert.equal(read(file(key + '.json')), combined[key]);
    const unit = JSON.parse(combined[key])[role];
    assert.deepEqual(unit.source_target, header);
    assert.deepEqual(unit.functions.map(f => f.name), section.declarations);
    assert.deepEqual(section.declarations.slice(0, selection.length), selection);
    assert.equal(section.declarations.length, count);
    declarations.push(...section.declarations);
    const label = key + '-certificate';
    const log = {...receipt.commands.find(c => c.label === label),
      stdout: read(file(label + '.stdout')), stderr: read(file(label + '.stderr'))};
    requireClosedCompletion(log, read(file(key + '.lean')), label, count);
  }
  assert.deepEqual(receipt.declarations, declarations);
  return {proof: hash(file('report.json')), document: receipt.hashes.document, declarations};
}

export async function checkResults(work, out, {result_try: {legacy, candidate}}) {
  const source = read(join(root, 'tools/result_try.rs'));
  assert.equal(read(join(work, 'reference/tools/result_try.rs')), source);
  assert.equal(load(join(work, 'inputs/result_try.llbc')).translated.files[0].contents, source);
  const bin = join(out, 'result-native');
  success(run('rustc', ['--edition=2024', '-C', 'overflow-checks=on', join(root, 'tools/result_try_native.rs'), '-o', bin]),
    'Result native oracle');
  const rows = success(spawnSync(bin, [], {input: commands, encoding: 'utf8'}), 'Result cases');
  const path = save(join(out, 'answers.txt'), rows);
  for (const js of [legacy, candidate]) assert.deepEqual(checkAll(await moduleAt(js), rows), expected);
  return {...expected, answers: hash(path)};
}
