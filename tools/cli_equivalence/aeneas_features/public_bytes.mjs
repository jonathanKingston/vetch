// Exercise the byte-views policy using the actual positional command.
// Every public observation is compared with the same binding profile.
import assert from 'node:assert/strict';
import {spawnSync} from 'node:child_process';
import {copyFileSync, mkdirSync, statSync} from 'node:fs';
import {join} from 'node:path';
import {checkViews} from './audit_views.mjs';
import {checkByteIndex} from '../../byte_index_cases.mjs';
import {checkGuardOrder} from '../../guard_order_cases.mjs';
import {checkOrder} from '../../compact_scanner_controls.mjs';
import {checkScannerBoundary, checkScannerChangingLength, observeScanner, scannerCases} from '../../scanner_unit_cases.mjs';
import {checkByteReads, checkGuardReads} from '../byte_reads.mjs';
import {hash, matchPair, moduleAt, pair, run, save, success} from '../../cli_parity/checks.mjs';

export async function checkBytes(work, out, files) {
  const inputs = join(work, 'inputs');
  const histories = scannerCases();
  const lines = histories.map(({phase, headings, chunks}) =>
    [phase, headings, ...chunks.map(chunk => Buffer.from(chunk).toString('hex') || '-')].join(' '));
  const expected = success(spawnSync(join(inputs, 'scanner-native'), [], {
    input: lines.join('\n') + '\n', encoding: 'utf8', timeout: 60000,
  }), 'native scanner').trimEnd().split('\n');
  assert.equal(expected.length, 4247);
  assert.equal(expected.filter(s => s === 'panic').length, 13);
  const guards = success(run(join(inputs, 'guard-order-native'), []), 'native guards').trim().split('\n');
  assert.equal(guards.length, 27);
  const result = {histories: histories.length, native: hash(save(join(out, 'expected.json'), {expected, guards})),
    scanner: {}, index: {}, guards: {}};
  const reuse = ['scanner-host', 'scanner-wasm32', 'scanner-host-dist', 'scanner-wasm32-dist'];
  const shipped = files['scanner-host'].candidate;
  for (const [id, {legacy, candidate}] of Object.entries(files)) {
    const before = await moduleAt(legacy), after = await moduleAt(candidate);
    if (id.startsWith('index-') || id === 'byte_index') {
      result.index[id] = checkByteIndex(after.read_byte, before.read_byte, assert);
      assert.equal(result.index[id], 22);
    } else if (id.startsWith('scanner-')) {
      for (const fn of [before.scan, after.scan]) {
        for (const [index, row] of histories.entries())
          assert.equal(observeScanner(fn, row), expected[index], id + '/' + index);
        checkScannerBoundary(fn, assert);
      }
      const compact = reuse.includes(id);
      const reads = checkByteReads(before.scan, after.scan, !compact);
      if (compact) {
        checkOrder(after.scan);
        reads.changes = checkScannerChangingLength(after.scan, before.scan, assert);
        matchPair(candidate, shipped);
      } else {
        assert.notEqual(hash(candidate), hash(shipped));
      }
      result.scanner[id] = reads;
    } else {
      if (id === 'guard-body-use') {
        for (const api of [before, after]) {
          assert.deepEqual(api.scan(new Uint8Array(), 0, 5), {phase:0, headings:5});
          assert.deepEqual(api.scan(Uint8Array.of(65), 0, 5), {phase:2, headings:9});
          assert.deepEqual(api.scan(Uint8Array.of(35, 32), 0, 5), {phase:2, headings:10});
        }
        for (const row of histories)
          assert.equal(observeScanner(after.scan, row), observeScanner(before.scan, row), id);
      } else if (id === 'comparison-write') {
        for (const api of [before, after]) {
          assert.deepEqual(api.scan(Uint8Array.of(32), 1, 0), {phase: 2, headings: 1});
          assert.deepEqual(api.scan(Uint8Array.of(32), 0, 0), {phase: 2, headings: 0});
        }
        for (const row of histories)
          assert.equal(observeScanner(after.scan, row), observeScanner(before.scan, row), id);
      } else {
        assert.match(id, /^guard-(?:[0-7]|all|default|compact|readable)$/);
        for (const path of [legacy, candidate]) await checkGuardOrder(path, guards);
      }
      if (id === 'comparison-write' || id === 'guard-body-use') {
        result.guards[id] = {guards: checkGuardReads(before, after)};
        assert.equal(result.guards[id].guards, 17);
      } else {
        const row = checkViews(before, after);
        assert.equal(row.guards, 27);
        assert.equal(row.histories, 8);
        assert(row.injected > 0);
        result.guards[id] = row;
      }
    }
  }
  assert.deepEqual([result.index, result.scanner, result.guards].map(g => Object.keys(g).length), [3, 9, 14]);
  const dist = join(out, 'dist');
  mkdirSync(dist);
  const staged = join(dist, 'scanner.mjs'), runtime = join(dist, 'scalar-add.mjs');
  for (const [i, src] of pair(shipped).entries()) copyFileSync(src, pair(staged)[i]);
  copyFileSync(join(inputs, 'scalar-add.mjs'), runtime);
  matchPair(staged, shipped);
  assert.equal(hash(staged), '76557141fccc32a938677bb50c83cd75707bfd522942f691908f95f9fdd27032');
  assert.equal(hash(runtime), '6b8e36bbff2cbf49a803625f525524e504e21fc57e386efe5b7302fd82d61fec');
  result.raw = statSync(staged).size + statSync(runtime).size;
  assert(result.raw <= 2048);
  return result;
}
