import assert from 'node:assert/strict';
import {test} from 'node:test';
import childProcess from 'node:child_process';
import {mkdtempSync, readFileSync, rmSync, writeFileSync} from 'node:fs';
import {tmpdir} from 'node:os';
import {basename, dirname, join} from 'node:path';
import {forgeReference, planClosedReplay, replayClosedCertificate, replayLeafWorkers, replayTimeout, requireForgedWhole} from './aeneas_staged_replay.mjs';

test('only complete byte equalities get the longer process deadline', () => {
  assert.equal(replayTimeout('ordinary'), 300_000);
  assert.equal(replayTimeout('whole'), 600_000);
  assert.equal(replayTimeout('forged'), replayTimeout('whole'));
  assert.throws(() => replayTimeout('unknown'), /Unknown replay stage/);
});

const options = 'set_option Aeneas.customDoElab false\nset_option maxRecDepth 32768\n' +
  'set_option maxHeartbeats 4000000\nopen Aeneas Aeneas.Std AeneasScalar\n';
const header = 'import Source\nimport AeneasEncoding\n' + options + 'namespace AeneasCallsArtifact\n';
const codecs = 'theorem decoder_sound : True := by trivial\n';
const programs = [0, 1].map(i => 'def program' + i + ' : Tree := (.ret .unit)\n').join('');
const resolver = 'noncomputable def callDecoder0 : CallResolver\n  | _, _ => .fail .undef\n';
const sourceClaims = [0, 1].map(i =>
  'theorem callee_eq' + i + ' : True := by trivial\n#print axioms callee_eq' + i + '\n' +
  'theorem loopStep_eq' + i + ' : True := by trivial\n' +
  'theorem source_eq' + i + ' : True := by trivial\n#print axioms source_eq' + i + '\n');
const byteChunks = [
  'theorem bytes_chunk0 : encodeExpr .unit = "unit" := by rfl\n' +
  'theorem bytes_chunk1 : encode (.ret .unit) = "ret" := by\n  byte_node encode_ret_bytes [bytes_chunk0]\n',
  'theorem bytes_chunk2 : encode (.ret .unit) = "ret" := by rfl\n',
];
const byteClaims = [1, 2].map((root, i) =>
  'theorem program_bytes' + i + ' : encode program' + i +
  ' = "ret" := by simpa only [program' + i + '] using bytes_chunk' + root + '\n');
const whole = 'theorem source_target_bytes : True := by trivial\n' +
  'theorem json_matches : "ret" = include_str "source.json" := by\n  byte_string_prepare\n  byte_string_finish\n' +
  'end AeneasCallsArtifact\n#print axioms AeneasCallsArtifact.json_matches\n';
const certificate = header + codecs + programs + resolver + sourceClaims.join('') +
  byteChunks.join('') + byteClaims.join('') + whole;

test('split replay retains every declaration and the full original JSON proof', () => {
  const plan = planClosedReplay(certificate, 2, 'source.json');
  assert.deepEqual(plan.map(stage => stage.name), ['ReplayCodecs', 'ReplayPrograms', 'ReplayResolver',
    'ReplaySource0', 'ReplayBytes0', 'ReplaySource1', 'ReplayBytes1', 'ReplayWhole']);
  assert.deepEqual(plan.map(stage => stage.contents), [codecs, programs, resolver, sourceClaims[0],
    byteChunks[0] + byteClaims[0], sourceClaims[1], byteChunks[1] + byteClaims[1], whole]);
  assert.deepEqual(plan.map(stage => stage.needs), [[], ['ReplayCodecs'], ['ReplayPrograms'],
    ['ReplayResolver'], ['ReplayPrograms'], ['ReplayResolver'], ['ReplayPrograms'], ['ReplayBytes0', 'ReplayBytes1']]);
  assert(plan[3].text.includes(options));
  assert(plan.at(-1).text.startsWith('import ReplayBytes0\nimport ReplayBytes1\n'));
  assert(plan.at(-1).text.includes('set_option maxRecDepth 262144\nset_option maxHeartbeats 16000000\n'));
  assert(plan.at(-1).text.endsWith(whole));
});

test('invalid claim inventory or changed staging format fails closed', () => {
  for (const drift of [
    certificate.replace('theorem source_eq1', 'theorem other'),
    certificate.replace('theorem callee_eq1', 'theorem callee_eq0'),
    certificate.replace('#print axioms callee_eq1\n', ''),
    certificate.replace('#print axioms source_eq0\n', ''),
    certificate.replace('using bytes_chunk2', 'using bytes_chunk1'),
    certificate.replace('[bytes_chunk0]', '[bytes_chunk2]'),
    certificate.replace('def program1', 'def program0'),
    certificate.replace('theorem json_matches', 'theorem other'),
    certificate.replace(' = include_str "source.json"', ' = include_str "../source.json"'),
    certificate.replace('set_option maxRecDepth 32768', 'set_option maxRecDepth 42'),
    certificate.replace(byteClaims[1], 'theorem wouldBeOmitted : True := by trivial\n' + byteClaims[1]),
  ]) assert.throws(() => planClosedReplay(drift, 2, 'source.json'));
  assert.throws(() => planClosedReplay(certificate, 1, 'source.json'));
  assert.throws(() => planClosedReplay(certificate, 2, 'other.json'));
});

test('document negative changes exactly one byte of a copy', () => {
  const source = Buffer.from('{"private_aeneas_result":{"version":1,"functions":[]}}\n');
  const forged = forgeReference(source);
  assert.equal(forged.before, 0x31);
  assert.equal(forged.after, 0x32);
  assert.equal(forged.bytes.length, source.length);
  assert.deepEqual([...source].flatMap((byte, i) => byte === forged.bytes[i] ? [] : [i]), [forged.offset]);
  assert.equal(source.toString(), '{"private_aeneas_result":{"version":1,"functions":[]}}\n');
});

test('whole negative requires equality rejection at the original whole proof and no object', () => {
  const file = '/tmp/ReplayWhole.lean', line = 100;
  const correct = {status: 1, signal: null, stderr: '', stdout: file + ':' + line +
    ':2: error: Tactic \x60rfl\x60 failed: equality lhs\n'};
  requireForgedWhole(correct, file, line, false);
  for (const change of [{status: 0}, {status: 137}, {signal: 'SIGABRT'}, {error: new Error('spawn failure')},
    {status: null, signal: 'SIGTERM', error: new Error('spawnSync /bin/sh ETIMEDOUT')},
    {error: new Error('spawnSync /bin/sh ETIMEDOUT')}, {signal: 'SIGTERM'},
    {stderr: 'out-of-memory'}, {stdout: correct.stdout.replace(':100:', ':99:')},
    {stdout: correct.stdout.replace('equality lhs', 'equality lhs\nmaximum recursion depth has been reached')},
    {stdout: file + ':100:2: error: type mismatch\n'}]) {
    assert.throws(() => requireForgedWhole({...correct, ...change}, file, line, false));
  }
  assert.throws(() => requireForgedWhole(correct, file, line, true));
});

test('replay leaves respect the worker limit and memory pressure', () => {
  assert.equal(replayLeafWorkers('2', 0), 1);
  assert.equal(replayLeafWorkers('2', 16 * 1024 ** 3), 2);
  assert.equal(replayLeafWorkers('1', 16 * 1024 ** 3), 1);
  for (const invalid of ['', '0', '-1', '1.5', '3', 'all'])
    assert.throws(() => replayLeafWorkers(invalid, 0), /VETCH_LEAN_BUILD_WORKERS/);
});

test('independent leaves can finish out of order without changing reports or failure checks', async t => {
  const root = mkdtempSync(join(tmpdir(), 'staged replay '));
  t.after(() => rmSync(root, {force: true, recursive: true}));
  const file = join(root, 'claim.lean'), doc = join(root, 'source.json');
  const driver = join(root, 'fake lean');
  writeFileSync(driver, 'test double');
  writeFileSync(file, certificate);
  writeFileSync(doc, '{"version":1,"functions":[{},{}]}');
  const previous = process.env.VETCH_LEAN_BUILD_WORKERS;
  t.after(() => {
    if (previous === undefined) delete process.env.VETCH_LEAN_BUILD_WORKERS;
    else process.env.VETCH_LEAN_BUILD_WORKERS = previous;
  });
  t.mock.method(process, 'availableMemory', () => 16 * 1024 ** 3);
  const ledger = claim => "'AeneasCallsArtifact." + claim + "' depends on axioms: [propext]\n";
  let mode, active, peak, order;
  function lean(command, args) {
    const target = args.at(-2), input = args.at(-1), name = basename(input, '.lean');
    const success = {status: 0, signal: null, stdout: '', stderr: ''};
    if (name === 'ReplayWhole' && basename(dirname(input)) === 'forged') {
      const line = readFileSync(input, 'utf8').split('\n').indexOf('  byte_string_finish') + 1;
      return {...success, status: 1, stdout: input + ':' + line + ':2: error: Tactic `rfl` failed: equality lhs'};
    }
    if (mode === name) return {...success, status: 1, stdout: 'error: checking failed'};
    writeFileSync(target, name);
    if (name.startsWith('ReplaySource')) success.stdout = ledger('callee_eq' + name.at(-1)) + ledger('source_eq' + name.at(-1));
    if (name.startsWith('ReplayBytes') && !(mode === 'missing-ledger' && name === 'ReplayBytes0'))
      success.stdout = ledger('program_bytes' + name.at(-1));
    if (name === 'ReplayWhole') success.stdout = ledger('json_matches');
    return success;
  }
  t.mock.method(childProcess, 'spawnSync', (...args) => {
    assert.equal(active, 0);
    return lean(...args);
  });
  t.mock.method(childProcess, 'execFile', (command, args, options, done) => {
    const name = basename(args.at(-1), '.lean');
    assert.match(name, /^Replay(?:Bytes|Source)\d+$/);
    assert.equal(args[0], '-j1');
    assert.equal(options.timeout, replayTimeout('ordinary'));
    peak = Math.max(peak, ++active);
    const complete = () => {
      active--;
      order.push(name);
      if (mode === 'signal' && name === 'ReplayBytes0') return done({signal: 'SIGTERM'}, '', '');
      const {status, stdout, stderr} = lean(command, args);
      done(status ? {code: status} : null, stdout, stderr);
    };
    if (name === 'ReplaySource0') setImmediate(complete);
    else queueMicrotask(complete);
    return {killed: mode === 'timeout' && name === 'ReplayBytes0'};
  });
  async function run(workers, failure) {
    [mode, active, peak, order] = [failure, 0, 0, []];
    process.env.VETCH_LEAN_BUILD_WORKERS = workers;
    const {out, report} = await replayClosedCertificate(driver, file, doc);
    t.after(() => rmSync(out, {force: true, recursive: true}));
    assert.equal(active, 0);
    assert.equal(report.complete, !failure);
    return report;
  }
  const serial = await run('1');
  assert.equal(peak, 0);
  const parallel = await run('2');
  assert.equal(peak, 2);
  assert.equal(order[0], 'ReplayBytes0');
  const shape = report => Object.entries(report.stages).map(([name, row]) =>
    [name, row.needs, row.sha256, row.exactBodySha256, row.objectSha256, row.status, row.passed]);
  assert.deepEqual(shape(parallel), shape(serial));
  const source = await run('2', 'ReplaySource0');
  assert(!source.sourceComplete && source.byteComplete && source.stages.forgedWhole.passed);
  assert.equal(source.stages.ReplaySource0.status, 1);
  assert.equal(source.stages.ReplaySource0.processError, undefined);
  for (const failure of ['signal', 'timeout', 'missing-ledger']) {
    const failed = await run('2', failure);
    assert(failed.sourceComplete && !failed.byteComplete && !failed.stages.forgedWhole);
    assert(failed.stages.ReplayBytes1.passed);
    assert.deepEqual(failed.stages.ReplayWhole.skipped, ['ReplayBytes0']);
  }
  const resolver = await run('2', 'ReplayResolver');
  assert(!resolver.sourceComplete && resolver.byteComplete);
  assert.deepEqual(resolver.stages.ReplaySource1.skipped, ['ReplayResolver']);
});
