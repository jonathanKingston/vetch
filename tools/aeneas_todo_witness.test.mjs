import assert from 'node:assert/strict';
import {test} from 'node:test';
import {isMainThread} from 'node:worker_threads';
import {prepareTodoGroups} from './aeneas_todo_witness.mjs';

const entry = import.meta.url;

function run(key, checkpoint, mode) {
  const label = key === 'mount' ? 'swapped-host' : 'live-edit';
  checkpoint({start:label});
  if (key === 'mount' && mode === 'missing') return;
  const failed = key === 'events' && mode === 'signal';
  checkpoint({row:{label, status:failed ? null : key === 'mount' ? 1 : 0, signal:failed ? 'SIGTERM' : null}});
  if (failed) throw new Error('interrupted event check');
  return key + '-directory';
}

if (!isMainThread) {
  await prepareTodoGroups({entry, report:{checks:[]},
    run:(key, checkpoint) => run(key, checkpoint, process.argv[2])});
} else {
  for (const workers of ['1', '2']) for (const mode of ['success', 'signal', 'missing']) {
    test('TodoMVC preparation with ' + workers + ' worker(s): ' + mode, async t => {
      const previous = process.env;
      process.env = {...previous, VETCH_AENEAS_FIXTURE_WORKERS:workers, VETCH_LEAN_BUILD_WORKERS:'2'};
      t.after(() => { process.env = previous; });
      t.mock.method(process, 'availableMemory', () => 16 * 1024 ** 3);
      const checks = [{label:'source',status:0}];
      const report = {checks, complete:false};
      const saved = [];
      const result = prepareTodoGroups({
        entry, argv:[mode], report, log() {}, save:() => saved.push(structuredClone(report)),
        run(key, checkpoint) {
          assert.equal(workers, '1', 'expected a worker');
          return run(key, checkpoint, mode);
        },
      });
      if (mode === 'missing') {
        await assert.rejects(result, /Incomplete TodoMVC group mount/);
        assert(!report.checks.some(row => row.label === 'swapped-host'));
        return;
      }
      if (mode === 'signal') await assert.rejects(result, /interrupted event check/);
      else assert.deepEqual(await result, {mount:'mount-directory', events:'events-directory'});
      assert.equal(saved.length, 2);
      assert.deepEqual(saved.at(-1), {complete:false, checks:[...checks,
        {label:'swapped-host',status:1,signal:null},
        {label:'live-edit',status:mode === 'signal' ? null : 0,signal:mode === 'signal' ? 'SIGTERM' : null}]});
    });
  }
}
