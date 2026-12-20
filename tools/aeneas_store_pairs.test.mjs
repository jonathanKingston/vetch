import {test} from 'node:test';
import assert from 'node:assert/strict';
import {join} from 'node:path';
import {tmpdir} from 'node:os';
import {mkdirSync, mkdtempSync, readFileSync, rmSync, symlinkSync, writeFileSync} from 'node:fs';
import {checkStoreReads, storeReceipt} from './aeneas_store_pairs.mjs';

function fixture(t) {
  const dir = mkdtempSync(join(tmpdir(), 'store-pairs-'));
  t.after(() => rmSync(dir, {recursive: true, force: true}));
  const main = join(dir, 'main'), stage = join(dir, 'certs');
  const certs = join(stage, 'aeneas-units/Stores');
  mkdirSync(main);
  mkdirSync(certs, {recursive: true});
  const files = [];
  for (const name of ['fresh', 'ignore', 'identity']) {
    for (const ext of ['.mjs', '.d.mts']) {
      const path = join(main, name + '-aeneas' + ext);
      files.push(path);
      writeFileSync(path, name + ext);
      writeFileSync(join(certs, name + ext), name + ext);
    }
  }
  return {dir, main, stage, certs, files};
}

test('independent jobs bind all three module and declaration pairs', t => {
  const {dir, main, stage, certs, files} = fixture(t);
  const record = join(dir, 'certified');
  storeReceipt(certs, 'certs', record);
  const digest = readFileSync(record, 'utf8');
  assert.match(digest, /^[0-9a-f]{64}\n$/);
  assert.throws(() => storeReceipt(certs, 'certs', record), /EEXIST/);
  const receipt = path => {
    checkStoreReads(main, join(dir, 'no-shared-stage'), {VETCH_BUILD_SHARD:'main', VETCH_STORE_RECEIPT:path});
    return readFileSync(path, 'utf8');
  };
  checkStoreReads(main, stage, {});
  assert.equal(receipt(join(dir, 'verified')), digest);
  for (const [i, path] of files.entries()) {
    const original = readFileSync(path);
    const changed = Buffer.from(original);
    changed[0] ^= 1;
    writeFileSync(path, changed);
    assert.notEqual(receipt(join(dir, 'changed-' + i)), digest);
    assert.throws(() => checkStoreReads(main, stage, {}), /differs/);
    writeFileSync(path, original);
  }
});

test('a missing job output, missing pair member, empty file or symlink fails closed', t => {
  const {dir, main, certs, files} = fixture(t);
  assert.throws(() => checkStoreReads(main, dir, {VETCH_BUILD_SHARD:'main'}), /VETCH_STORE_RECEIPT/);
  assert.throws(() => checkStoreReads(main, dir, {VETCH_BUILD_SHARD:'certs'}));
  const path = files.at(-1);
  const attempt = () => storeReceipt(main, 'main', join(dir, 'receipt'));
  writeFileSync(path, '');
  assert.throws(attempt, /identity-aeneas/);
  rmSync(path);
  assert.throws(attempt, /ENOENT/);
  symlinkSync(join(certs, 'identity.d.mts'), path);
  assert.throws(attempt, /identity-aeneas/);
});
