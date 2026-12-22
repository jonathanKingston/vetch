// One top-level invocation per entry module. Workers rerun that module, so
// directory creation, shared report writes and finalization stay on the parent.
// Each group owns its own files, runs its normal synchronous commands in order
// and must explicitly finish before the parent may count it.
import assert from 'node:assert/strict';
import {Worker, isMainThread, parentPort, workerData} from 'node:worker_threads';

export function groupWorkers(env = process.env, available = process.availableMemory?.() ?? 0) {
  const fixtures = env.VETCH_AENEAS_FIXTURE_WORKERS ?? '1';
  const lean = env.VETCH_LEAN_BUILD_WORKERS ?? '2';
  assert(['1', '2'].includes(fixtures), 'VETCH_AENEAS_FIXTURE_WORKERS must be 1 or 2');
  assert(['1', '2'].includes(lean), 'VETCH_LEAN_BUILD_WORKERS must be 1 or 2');
  // Reserve two -M4096 kernels and a GiB of headroom for the drivers.
  return fixtures === '2' && lean === '2' && available >= 9 * 1024 ** 3 ? 2 : 1;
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
    worker.on('message', message => {
      if (failed) return;
      try {
        assert(!complete, key + ': unexpected message after completion');
        if (message.type === 'checkpoint') checkpoint(key, message.data);
        else {
          assert.equal(message.type, 'complete');
          complete = true;
          result = message.data;
        }
      } catch (error) {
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
