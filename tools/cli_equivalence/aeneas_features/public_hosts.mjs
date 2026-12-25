// Exercise the immutable source with a test-only host. Neither emitter
// changes its imports to accommodate the test platform.
import assert from 'node:assert/strict';
import {copyFileSync} from 'node:fs';
import {join} from 'node:path';
import {checkHostedValues} from '../../aeneas_option_value_checks.mjs';
import {hash, moduleAt, root} from '../../cli_parity/checks.mjs';

export function stageHosts(out, packaged) {
  assert.equal(packaged.optionalHost, hash(join(root, 'emitter/src/optional-text-host.json')));
  const platform = join(root, 'tools/cli_equivalence/optional-platform.mjs');
  for (const dir of ['reference', 'candidate', 'repeat']) {
    const dest = join(out, dir, 'typed-host-platform.mjs');
    copyFileSync(platform, dest);
    assert.equal(hash(dest), hash(platform));
  }
}

export function checkHostLedger(ledger, receipt, row) {
  const {names, declarations} = receipt;
  assert.deepEqual(names.map(n => n.slice('AuditSource.'.length)).sort(), row.exports);
  assert.deepEqual(declarations, [...names, 'AuditSource.second_if_first']);
  const records = [...ledger.matchAll(/'AeneasCallsArtifact\.(\w+)' depends on axioms: \[([^\]]+)\]/g)];
  assert.equal(records.length, 9);
  for (const [, claim, names] of records) {
    const allowed = ['propext', 'Classical.choice', 'Quot.sound'];
    if (claim !== 'json_matches') allowed.push('AuditSource.query_value', 'AuditSource.mark');
    assert.deepEqual(names.split(/,\s*/).sort(), allowed.sort(), claim);
  }
}

export async function checkHosts(_work, out, files) {
  const rows = {};
  for (const [id, {legacy, candidate}] of Object.entries(files)) {
    const run = async (key, js) => checkHostedValues(await moduleAt(js),
      await moduleAt(join(out, key, 'typed-host-platform.mjs')));
    const expected = await run('reference', legacy);
    assert.deepEqual(expected, {presence: {valid:4, invalid:9, histories:3},
      query: {invalid:9, calls:7}, ordered:3, throws:3, nested:1});
    assert.deepEqual(await run('candidate', candidate), expected);
    rows[id] = expected;
  }
  return rows;
}
