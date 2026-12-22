import assert from 'node:assert/strict';
import {existsSync, mkdtempSync, rmSync, writeFileSync} from 'node:fs';
import {tmpdir} from 'node:os';
import {join} from 'node:path';
import {test} from 'node:test';
import {isMainThread} from 'node:worker_threads';
import {groupMemory, groupWorkers, runIndependentGroups} from './aeneas_parallel.mjs';

const entry = import.meta.url;
const fixtures = 'VETCH_AENEAS_FIXTURE_WORKERS', lean = 'VETCH_LEAN_BUILD_WORKERS';
const limit = 9 * 1024 ** 3;

if (!isMainThread) {
  // The real checks use spawnSync. Block this worker until a peer finishes.
  const [marker, ...keys] = process.argv.slice(2);
  await runIndependentGroups({entry, keys, run(key, checkpoint) {
    assert.deepEqual([process.env[fixtures], process.env[lean], process.env.LEAN_NUM_THREADS], ['1', '1', '1']);
    checkpoint('source');
    if (key === 'fail') throw new Error('failed proof');
    if (key === 'exit') process.exit(0);
    if (key === 'late') process.exitCode = 9;
    if (key === 'hold') {
      const until = performance.now() + 10000;
      const gate = new Int32Array(new SharedArrayBuffer(4));
      while (!existsSync(marker)) {
        assert(performance.now() < until, 'peer did not finish');
        Atomics.wait(gate, 0, 0, 5);
      }
    }
    checkpoint('refusal');
    return key + ': verified';
  }});
} else {
  test('fixture workers honor both serial controls, validate settings and reserve memory', () => {
    assert.equal(groupWorkers({}, limit), 1);
    assert.equal(groupWorkers({[fixtures]: '1', [lean]: '2'}, limit), 1);
    assert.equal(groupWorkers({[fixtures]: '2', [lean]: '1'}, limit), 1);
    assert.equal(groupWorkers({[fixtures]: '2'}, limit - 1), 1);
    assert.equal(groupWorkers({[fixtures]: '2'}, limit), 2);
    for (const name of [fixtures, lean]) for (const value of ['0', '3', '', '2.0']) {
      assert.throws(() => groupWorkers({[name]: value}, 0), new RegExp(name));
    }
  });

  const GiB = 1024 ** 3, raw = 7 * GiB;
  const pages = {file: 6 * GiB, file_mapped: GiB, shmem: GiB / 4, file_dirty: GiB / 4,
    file_writeback: GiB / 4, unevictable: GiB / 4};
  function estimate({platform = 'linux', available = raw, constrained = 16 * GiB,
      host = 14 * GiB, root = '0::/', counters = {}, files = {}} = {}) {
    const snapshot = {
      max: 16 * GiB, high: 'max', current: 9 * GiB,
      stat: Object.entries({...pages, ...counters}).filter(([, v]) => v != null)
        .map(([k, v]) => k + ' ' + v).join('\n'),
      ...files,
    };
    const read = path => {
      if (path === '/proc/self/cgroup') return root + '\n';
      const key = path.replace('/sys/fs/cgroup/memory.', '');
      if (snapshot[key] == null) throw new Error('unreadable ' + key);
      return snapshot[key] + '\n';
    };
    return groupMemory({platform, availableMemory: () => available, constrainedMemory: () => constrained},
      read, () => host);
  }

  test('only half the clean, unmapped file cache can reach the two-kernel threshold', () => {
    assert.equal(estimate(), limit);
    assert.equal(groupWorkers({[fixtures]: '2'}, estimate()), 2);
    for (const [key, n] of Object.entries(pages)) {
      const less = estimate({counters: {[key]: key === 'file' ? n - 1 : n + 1}});
      assert.equal(less, limit - 1, key);
      assert.equal(groupWorkers({[fixtures]: '2'}, less), 1);
      assert.equal(estimate({counters: {[key]: null}}), raw, 'missing ' + key);
    }
    assert.equal(estimate({counters: {file_mapped: pages.file}}), raw);
    assert.equal(estimate({available: raw - 1}), limit - 1);
    assert.equal(estimate({files: {current: 9 * GiB + 1}}), limit - 1);
    assert.equal(estimate({host: limit - 1}), limit - 1);
  });

  test('cache credit requires a root v2 limit matching Node and complete accounting', () => {
    assert.equal(estimate({files: {max: 'max', high: 16 * GiB}}), limit);
    assert.equal(estimate({files: {high: 17 * GiB}}), limit);
    for (const options of [
      {platform: 'darwin'}, {root: '0::/nested'}, {root: '3:memory:/'},
      {files: {max: 'max'}}, {files: {high: 15 * GiB}}, {constrained: 0},
      {files: {current: 5 * GiB}}, {files: {current: 16 * GiB}}, {host: NaN},
      {counters: {file_dirty: -1}}, {counters: {shmem: '1\nshmem 2'}},
      {counters: {file: '9007199254740992'}}, {files: {max: '0x400000000'}},
      ...['max', 'high', 'current', 'stat'].map(key => ({files: {[key]: null}})),
    ]) assert.equal(estimate(options), raw, JSON.stringify(options));
    assert.equal(estimate({available: 0}), 0);
    assert.equal(groupMemory({}), 0);
  });

  test('serial controls never probe memory or start a worker', t => {
    t.mock.method(process, 'availableMemory', () => assert.fail('unexpected probe'));
    for (const env of [{}, {[fixtures]: '1'}, {[fixtures]: '2', [lean]: '1'}])
      assert.equal(groupWorkers(env), 1);
  });

  function fixture(t, keys) {
    const dir = mkdtempSync(join(tmpdir(), 'aeneas-groups-'));
    const marker = join(dir, 'finished');
    const original = process.argv;
    const env = process.env;
    process.env = {...env, [fixtures]: '2', [lean]: '2', LEAN_NUM_THREADS: '4'};
    process.argv = [...original.slice(0, 2), marker, ...keys];
    t.mock.method(process, 'availableMemory', () => 16 * 1024 ** 3);
    t.after(() => {
      process.argv = original;
      process.env = env;
      rmSync(dir, {recursive: true, force: true});
    });
    const started = [], finished = [], events = [];
    let active = 0;
    const release = () => writeFileSync(marker, '');
    const options = {
      entry, keys, run: () => assert.fail('expected a worker'),
      onStart(key) {
        assert(++active <= 2);
        started.push(key);
      },
      onCheckpoint(key, tag) {
        events.push([key, tag]);
        if (key === 'write-error') {
          release();
          throw new Error('checkpoint failed');
        }
      },
      onFinish(key, result, count) {
        assert.equal(result, key + ': verified');
        assert.equal(count, finished.push(key));
        active--;
        if (key === 'last') release();
      },
    };
    return {options, started, finished, events};
  }

  test('serial fallback keeps callbacks in order and stops at the failed proof', async t => {
    const {options, started, finished, events} = fixture(t, ['first', 'bad', 'never']);
    process.env[lean] = '1';
    options.run = (key, checkpoint) => {
      checkpoint('source');
      if (key === 'bad') throw new Error('bad proof');
      checkpoint('refusal');
      return key + ': verified';
    };
    await assert.rejects(runIndependentGroups(options), /bad proof/);
    assert.deepEqual(started, ['first', 'bad']);
    assert.deepEqual(finished, ['first']);
    assert.deepEqual(events, [['first', 'source'], ['first', 'refusal'], ['bad', 'source']]);
  });

  test('duplicate group names fail before creating output', async t => {
    const {options, started} = fixture(t, ['repeated', 'repeated']);
    await assert.rejects(runIndependentGroups(options), /unique independent groups/);
    assert.deepEqual(started, []);
  });

  test('an imported runner can supply its own worker arguments', async t => {
    const {options, finished} = fixture(t, ['first']);
    options.argv = process.argv.slice(2);
    process.argv = process.argv.slice(0, 2);
    await runIndependentGroups(options);
    assert.deepEqual(finished, ['first']);
  });

  test('two workers refill a free slot and preserve every local checkpoint in order', async t => {
    const keys = ['hold', 'first', 'last'];
    const {options, started, finished, events} = fixture(t, keys);
    await runIndependentGroups(options);
    assert.deepEqual(started, keys);
    assert.deepEqual(finished, ['first', 'last', 'hold']);
    for (const key of keys) {
      assert.deepEqual(events.filter(([k]) => key === k), [[key, 'source'], [key, 'refusal']]);
    }
  });

  test('a worker error may precede the last queued checkpoint', async t => {
    const {Worker} = await import('node:worker_threads');
    const emit = Worker.prototype.emit;
    t.mock.method(Worker.prototype, 'emit', function(event, ...args) {
      if (event === 'message' && args[0].type === 'checkpoint' && args[0].data === 'refusal')
        emit.call(this, 'error', new Error('worker interrupted'));
      return emit.call(this, event, ...args);
    });
    const {options, finished, events} = fixture(t, ['first']);
    await assert.rejects(runIndependentGroups(options), /worker interrupted/);
    assert.deepEqual(finished, []);
    assert.deepEqual(events, [['first', 'source'], ['first', 'refusal']]);
  });

  test('a checkpoint failure stops dispatch and drains the active peer', async t => {
    const {options, started, finished} = fixture(t, ['hold', 'write-error', 'never']);
    await assert.rejects(runIndependentGroups(options), /checkpoint failed/);
    assert.deepEqual(started, ['hold', 'write-error']);
    assert.deepEqual(finished, ['hold']);
  });

  for (const [key, reason] of [['fail', /failed proof/], ['exit', /status 0/], ['late', /status 9/]]) {
    test('requires both an explicit result and clean exit for ' + key, async t => {
      const {options, finished, events} = fixture(t, [key]);
      await assert.rejects(runIndependentGroups(options), reason);
      assert.deepEqual(finished, []);
      assert.deepEqual(events[0], [key, 'source']);
    });
  }
}
