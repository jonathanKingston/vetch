// Read each individual certificate again, in the original root order.
// The CLI uses one extraction, even for constructors with shared helpers.
import assert from 'node:assert/strict';
import {spawnSync} from 'node:child_process';
import {join} from 'node:path';
import {check, lateInvalid, commands, expected, names} from '../../aeneas_payload_module_cases.mjs';
import {requireClosedCompletion} from '../../aeneas_completion.mjs';
import {hash, load, moduleAt, read, root, run, save, success} from '../../cli_parity/checks.mjs';

const descriptors = [
  ['payload-outputs', 'payload_outputs', 1],
  ['nested-payload-outputs', 'nested_payloads', 3],
  ['payload-reads', 'payload_reads', 2],
  ['payload-pairs', 'payload_pairs', 1],
  ['nested-payload-reads', 'nested_reads', 2],
  ['payload-records', 'payload_records', 2],
  ['payload-records', 'payload_records', 4],
  ['payload-maps', 'payload_maps', 1],
];
export function verifyPayloadGroup(dir, receipt, row) {
  const file = name => join(dir, name);
  const roles = descriptors.map(([role]) => role);
  assert.equal(receipt.policy, 'payload-module:' + roles.join(','));
  assert.deepEqual(receipt.names, names.map(n => 'AuditSource.' + n));
  assert.deepEqual([...names].sort(), row.exports);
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
  assert.equal(combined.length, names.length);
  const parts = names.map((_, i) => 'part' + i);
  assert.deepEqual(Object.keys(receipt.section), parts);
  assert.deepEqual(receipt.commands.map(c => [c.label, c.status, c.signal, c.error]),
    ['version', 'extract', 'source', 'width', 'export', ...parts.map(p => p + '-certificate')]
      .map(label => [label, 0, null, undefined]));
  assert.deepEqual(load(file('outcomes.json')), parts.map(() => ({exit_code: 0, error: ''})));
  const declarations = [];
  for (const [i, key] of parts.entries()) {
    const section = receipt.section[key], [, envelope, count] = descriptors[i];
    assert.deepEqual(section.roots, [receipt.names[i]]);
    assert.equal(hash(file(key + '.json')), section.document);
    assert.equal(hash(file(key + '.lean')), section.certificate);
    assert.equal(read(file(key + '.json')), combined[i]);
    const unit = JSON.parse(combined[i])['aeneas_' + envelope];
    assert.deepEqual(unit.source_target, header);
    assert.deepEqual(unit.functions.map(f => f.name), section.declarations);
    assert.equal(section.declarations[0], receipt.names[i]);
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

export async function checkPayloads(work, out, {payload_enum: {legacy, candidate}}) {
  const source = read(join(root, 'tools/payload_enum.rs'));
  assert.equal(read(join(work, 'reference/tools/payload_enum.rs')), source);
  assert.equal(load(join(work, 'inputs/payload_enum.llbc')).translated.files[0].contents, source);
  const bin = join(out, 'payload-native');
  success(run('rustc', ['--edition=2024', '-C', 'overflow-checks=on', join(root, 'tools/payload_enum_native.rs'), '-o', bin]),
    'payload native oracle');
  const rows = success(spawnSync(bin, [], {input: commands.join('\n') + '\n', encoding: 'utf8'}), 'payload cases');
  const path = save(join(out, 'answers.txt'), rows);
  for (const js of [legacy, candidate]) {
    const api = await moduleAt(js);
    assert.deepEqual(check(api, rows), expected);
    lateInvalid(api, js === legacy);
  }
  return {...expected, stricterLateRefusals: 12, answers: hash(path)};
}
