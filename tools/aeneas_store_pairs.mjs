// The full build compares the two independent extractions directly. Linux
// runs them in different jobs, so bind the same six files to the merge verdict.
import assert from 'node:assert/strict';
import {createHash} from 'node:crypto';
import {join} from 'node:path';
import {artifacts, matchPair, save} from './cli_parity/checks.mjs';

const names = ['fresh', 'ignore', 'identity'];

export function storeReceipt(directory, shard, path) {
  assert(shard === 'main' || shard === 'certs');
  assert(path, 'missing VETCH_STORE_RECEIPT for ' + shard);
  const suffix = shard === 'main' ? '-aeneas.mjs' : '.mjs';
  // artifacts checks both regular files and records their SHA-256 and length.
  const pairs = names.map(name => [name, ...artifacts(join(directory, name + suffix))]);
  const digest = createHash('sha256').update(JSON.stringify(pairs)).digest('hex');
  save(path, digest + '\n');
  console.log('Stores ' + shard + ' JS and declaration pairs ' + digest);
}

export function checkStoreReads(out, stage, env) {
  const shard = env.VETCH_BUILD_SHARD || 'all';
  if (shard === 'main') return storeReceipt(out, shard, env.VETCH_STORE_RECEIPT);
  assert.equal(shard, 'all');
  for (const name of names) {
    matchPair(join(out, name + '-aeneas.mjs'), join(stage, 'aeneas-units/Stores', name + '.mjs'));
  }
}

if (import.meta.main) {
  assert.equal(process.argv.length, 3);
  assert.equal(process.env.VETCH_BUILD_SHARD, 'certs');
  storeReceipt(process.argv[2], 'certs', process.env.VETCH_STORE_RECEIPT);
}
