// Text and process stand-ins only. The real gate runs every Lean check.
import assert from 'node:assert/strict';
import {mkdtempSync, readFileSync, readdirSync, rmSync, writeFileSync} from 'node:fs';
import {tmpdir} from 'node:os';
import {delimiter, join} from 'node:path';
import {test} from 'node:test';
import {runLoopControls} from './aeneas_loop_controls.mjs';

const json = JSON.stringify({functions: [
  {name: 'LoopProof.record_loop', result: {record: 0}, body: ['continue', [['local', 3], ['local', 2], ['local', 1]]]},
  {name: 'LoopProof.other', body: ['add', ['param', 1], ['literal', 1]]},
]});
const swap = '(.cont [(.local 3),(.local 2),(.local 1)])', add = '(.add (.param 1) (.literal ⟨1, by decide⟩))';
const chars = JSON.parse(json).functions.map(({body}) =>
  '(String.ofList [' + [...JSON.stringify(body)].map(c => 'Char.ofNat ' + c.codePointAt(0)).join(',') + '])');
const proof = `def program0 : Tree := (.loop .unit [] [] ${swap})
def program1 : Tree := ${add}
theorem callee_eq0 : True := by trivial
#print axioms callee_eq0
theorem callee_eq1 : True := by trivial
#print axioms callee_eq1
def loopDecode0 : Value → Option State
  | Value.record 0 [v] => some v
theorem loopDecode0_roundtrip : True := by trivial
theorem loopDecode0_sound : True := by trivial
theorem loopStep_eq0 : eval ${swap} = original := by
  scalar_finish [original]
theorem source_eq0 : True := by
  change eval ${swap} = original
  exact simulate ${swap}
#print axioms source_eq0
theorem source_eq1 : True := by trivial
#print axioms source_eq1
theorem bytes_chunk0 : encode (.loop .unit [] [] ${swap}) = ${chars[0]} := by rfl
theorem bytes_chunk1 : encode ${add} = ${chars[1]} := by
  byte_node encode_add_bytes []
theorem program_bytes0 : encode program0 = ${chars[0]} := by simpa only [program0] using bytes_chunk0
theorem program_bytes1 : encode program1 = ${chars[1]} := by simpa only [program1] using bytes_chunk1
`;

// Installed on the fixture's PATH. Capture exactly the artifacts visible
// to each process and block the first pair until both have started.
async function standIn() {
  const {default: assert} = await import('node:assert/strict');
  const {appendFileSync, existsSync, readFileSync, writeFileSync} = await import('node:fs');
  const {basename, dirname, join} = await import('node:path');
  const path = process.argv.at(-1);
  const dir = dirname(path), key = basename(dir).split('-')[0];
  assert.deepEqual(process.argv.slice(2, -1), ['-j1', '-M4096', '-DElab.async=false', '-DwarningAsError=true']);
  assert.equal(process.env.LEAN_PATH, 'pinned-stage');
  const read = file => readFileSync(file, 'utf8');
  const source = read('Artifact.lean'), original = read('unit.json');
  const artifact = read(path), bytes = read(join(dir, 'unit.json'));
  const positive = artifact.split('theorem source_eq').length < source.split('theorem source_eq').length;
  if (key === 'stale') {
    assert.equal(artifact, source);
    assert.equal(bytes, original + ' ');
  } else if (key === 'decoder') assert.equal(bytes, original);
  else assert.notEqual(bytes, original);
  appendFileSync('events', key + (positive ? ' positive\n' : ' refusal\n'));
  if (process.env.PAIR === 'yes' && positive && ['swap', 'add'].includes(key)) {
    assert.equal(process.env.LEAN_NUM_THREADS, '1');
    writeFileSync(key, '');
    const gate = new Int32Array(new SharedArrayBuffer(4)), deadline = Date.now() + 10000;
    while (!existsSync(key === 'swap' ? 'add' : 'swap')) {
      assert(Date.now() < deadline, 'missing sibling process');
      Atomics.wait(gate, 0, 0, 5);
    }
  }
  if (positive) {
    for (const [, name] of artifact.matchAll(/^theorem ((?:callee|source)_eq\d+) /gm))
      console.log("'AeneasCallsArtifact." + name + "' depends on axioms: [propext]");
    if (process.env.FAULT !== 'partial') console.log("'AeneasCallsArtifact.json_matches' depends on axioms: [propext]");
  } else {
    console.error(process.env.FAULT === 'wrong' ? 'error: unrelated' : 'error: type mismatch');
    process.exitCode = 1;
  }
}

async function exercise(t, workers, fault = '') {
  const dir = mkdtempSync(join(tmpdir(), 'loop-controls-'));
  const env = process.env;
  t.after(() => { process.env = env; rmSync(dir, {recursive: true, force: true}); });
  writeFileSync(join(dir, 'lean'), '#!/usr/bin/env node\n(' + standIn + ')();\n', {mode: 0o700});
  writeFileSync(join(dir, 'unit.json'), json);
  writeFileSync(join(dir, 'Artifact.lean'), proof);
  process.env = {...env, PATH: dir + delimiter + env.PATH, VETCH_AENEAS_FIXTURE_WORKERS: workers,
    VETCH_LEAN_BUILD_WORKERS: '2', PAIR: workers === '2' ? 'yes' : 'no', FAULT: fault};
  t.mock.method(process, 'availableMemory', () => 16 * 1024 ** 3);
  const run = runLoopControls(dir, dir, 'pinned-stage', '-j1', '-M4096', '-DElab.async=false', '-DwarningAsError=true');
  if (fault) await assert.rejects(run, fault === 'partial'
    ? /final completion ledger missing/ : /no equality\/type-checking failure/);
  else await run;
  assert.equal(readFileSync(join(dir, 'unit.json'), 'utf8'), json);
  assert.equal(readFileSync(join(dir, 'Artifact.lean'), 'utf8'), proof);
  assert(!readdirSync(dir, {withFileTypes: true}).some(file => file.isDirectory()));
  return readFileSync(join(dir, 'events'), 'utf8').trimEnd().split('\n');
}

for (const workers of ['1', '2']) {
  test('all seven loop proofs run with ' + workers + ' worker(s)', async t => {
    const events = await exercise(t, workers);
    assert.equal(events.length, 7);
    for (const key of ['swap', 'add', 'decoder'])
      assert.deepEqual(events.filter(e => e.startsWith(key)), [key + ' positive', key + ' refusal']);
    assert(events.includes('stale refusal'));
    if (workers === '1') assert.deepEqual(events, ['stale refusal', 'swap positive', 'swap refusal',
      'add positive', 'add refusal', 'decoder positive', 'decoder refusal']);
  });
}
test('incomplete controls stop both workers after an earlier valid rejection', async t => {
  assert.deepEqual((await exercise(t, '2', 'partial')).sort(), ['add positive', 'stale refusal', 'swap positive']);
});
test('an unrelated Lean error is not refusal evidence', async t => {
  assert.deepEqual(await exercise(t, '1', 'wrong'), ['stale refusal']);
});
