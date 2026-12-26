// One top-level invocation per entry module. Workers rerun that module, so
// directory creation, shared report writes and finalization stay on the parent.
// Each group owns its own files, runs its normal synchronous commands in order
// and must explicitly finish before the parent may count it.
import assert from 'node:assert/strict';
import {readFileSync} from 'node:fs';
import {freemem} from 'node:os';
import {Worker, isMainThread, parentPort, workerData} from 'node:worker_threads';

// Reserve two -M4096 kernels and a GiB of headroom for the drivers.
const pairBudget = 9 * 1024 ** 3;

// Linux libuv subtracts the entire charged file cache from a cgroup limit.
// Only credit a root v2 cgroup whose effective limit agrees with Node.
// Exclusions can overlap. Subtract all of them, then credit at most half
// the remaining file pages to allow for hot pages and accounting drift.
export function groupMemory(proc = process, read = readFileSync, free = freemem) {
  const available = proc.availableMemory?.() ?? 0;
  if (!Number.isSafeInteger(available) || available <= 0) return 0;
  if (proc.platform !== 'linux' || available >= pairBudget) return available;
  try {
    if (read('/proc/self/cgroup', 'utf8').trim() !== '0::/') return available;
    const memory = key => read('/sys/fs/cgroup/memory.' + key, 'utf8').trim();
    const bytes = value => {
      assert(/^\d+$/.test(value) && Number.isSafeInteger(Number(value)));
      return Number(value);
    };
    const limit = Math.min(...['max', 'high'].map(key => {
      const value = memory(key);
      return value === 'max' ? Infinity : bytes(value);
    }));
    if (!Number.isFinite(limit) || limit !== proc.constrainedMemory?.() || limit < pairBudget)
      return available;
    const stats = new Map();
    for (const line of memory('stat').split('\n')) {
      const [name, value] = line.split(' ');
      if (!/^\w+ \d+$/.test(line) || stats.has(name)) return available;
      stats.set(name, value);
    }
    const file = bytes(stats.get('file'));
    const excluded = ['file_mapped', 'shmem', 'file_dirty', 'file_writeback', 'unevictable']
      .reduce((sum, name) => sum + bytes(stats.get(name)), 0);
    const current = bytes(memory('current'));
    const host = free();
    if (file > current || current >= limit || excluded >= file || !Number.isSafeInteger(host) || host < 0)
      return available;
    // A newer usage sample may have less room. Never count host cache twice.
    const base = Math.min(available, limit - current);
    return Math.min(host, base + Math.floor((file - excluded) / 2));
  } catch {
    // Missing, unreadable or malformed counters cannot authorize another kernel.
    return available;
  }
}

export function groupWorkers(env = process.env, available) {
  const fixtures = env.VETCH_AENEAS_FIXTURE_WORKERS ?? '1';
  const lean = env.VETCH_LEAN_BUILD_WORKERS ?? '2';
  assert(['1', '2'].includes(fixtures), 'VETCH_AENEAS_FIXTURE_WORKERS must be 1 or 2');
  assert(['1', '2'].includes(lean), 'VETCH_LEAN_BUILD_WORKERS must be 1 or 2');
  return fixtures === '2' && lean === '2' && (available ?? groupMemory()) >= pairBudget ? 2 : 1;
}

function runWorker(entry, argv, key, checkpoint, stop) {
  return new Promise((resolve, reject) => {
    const worker = new Worker(new URL(entry), {
      argv, workerData: key,
      env: {...process.env, VETCH_AENEAS_FIXTURE_WORKERS: '1', VETCH_LEAN_BUILD_WORKERS: '1',
        LEAN_NUM_THREADS: '1'},
    });
    let complete = false, result, failed = false;
    function fail(error) {
      failed = true;
      stop(error);
    }
    worker.once('error', fail);
    // A worker error can arrive ahead of already posted checkpoints.
    // Drain them until exit unless the message handler itself fails.
    worker.on('message', function receive(message) {
      try {
        assert(!complete, key + ': unexpected message after completion');
        if (message.type === 'checkpoint') checkpoint(key, message.data);
        else {
          assert.equal(message.type, 'complete');
          complete = true;
          result = message.data;
        }
      } catch (error) {
        worker.off('message', receive);
        fail(error);
      }
    });
    worker.once('exit', code => {
      if (failed || code !== 0 || !complete)
        reject(new Error(key + ': worker exited with status ' + code + ' without a clean completion'));
      else resolve(result);
    });
  });
}

export async function runIndependentGroups({entry, keys, run, argv = process.argv.slice(2),
    onCheckpoint = () => {},
    onStart = () => {}, onFinish = () => {}}) {
  assert(Array.isArray(keys) && keys.length && new Set(keys).size === keys.length,
    'expected unique independent groups');
  if (!isMainThread) {
    assert(keys.includes(workerData), 'unexpected worker group');
    const data = await run(workerData, data => parentPort.postMessage({type: 'checkpoint', data}));
    parentPort.postMessage({type: 'complete', data});
    return;
  }
  const workers = groupWorkers();
  let cursor = 0, completed = 0, failure;
  function stop(error) {
    failure ??= {error};
  }
  async function consume() {
    while (!failure && cursor < keys.length) {
      const key = keys[cursor++];
      const start = performance.now();
      try {
        onStart(key, completed);
        const result = workers === 1
          ? await run(key, data => onCheckpoint(key, data))
          : await runWorker(entry, argv, key, onCheckpoint, stop);
        onFinish(key, result, completed + 1, (performance.now() - start) / 1000);
        completed++;
      } catch (error) {
        stop(error);
      }
    }
  }
  // Stop claiming work on the first failure, then collect peer evidence.
  await Promise.all(Array.from({length: workers}, consume));
  if (failure) throw failure.error;
  assert.equal(completed, keys.length);
}
