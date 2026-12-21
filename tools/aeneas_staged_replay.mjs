// Replay one generated closed certificate without changing its proof obligations.
// This is a diagnostic runner. The caller still validates extracted-source and
// host authorization provenance and runs the authoritative compiler gates.
import assert from 'node:assert/strict';
import childProcess from 'node:child_process';
import {createHash} from 'node:crypto';
import {existsSync, mkdirSync, mkdtempSync, readFileSync, realpathSync, writeFileSync} from 'node:fs';
import {tmpdir} from 'node:os';
import {basename, delimiter, join} from 'node:path';
import {fileURLToPath} from 'node:url';
import {closedProgramWitnesses} from './aeneas_certificate.mjs';
import {requireClosedCompletion} from './aeneas_completion.mjs';
import {requireKernelFalseClaim, requireLeanSuccess, requireProcessSuccess} from './lean_rejection.mjs';

const namespace = 'namespace AeneasCallsArtifact\n';
const close = 'end AeneasCallsArtifact\n';
const qualified = 'AeneasCallsArtifact.';
const hash = bytes => createHash('sha256').update(bytes).digest('hex');
const read = path => readFileSync(path);
const write = (path, bytes) => writeFileSync(path, bytes, {flag: 'wx'});

export function planClosedReplay(certificate, count, reference) {
  assert(Number.isInteger(count) && count > 0 && count <= 256, 'Invalid closed function count');
  assert.match(reference, /^[A-Za-z0-9][A-Za-z0-9_.-]*\.json$/, 'Reference must be a local JSON filename');
  const [header, body, rest] = certificate.split(namespace);
  assert(body && rest === undefined, 'Expected one closed certificate namespace');
  const firstOption = header.indexOf('set_option ');
  assert(firstOption > 0, 'Missing generated certificate options');
  const imports = header.slice(0, firstOption);
  const options = header.slice(firstOption);
  assert.match(imports, /^(?:import [A-Za-z_][\w.]*\n)+$/, 'Unexpected certificate imports');
  const baseOptions = 'set_option Aeneas.customDoElab false\nset_option maxRecDepth 32768\n' +
    'set_option maxHeartbeats 4000000\nopen Aeneas Aeneas.Std AeneasScalar\n';
  assert.equal(options, baseOptions, 'Unexpected generated certificate options');
  const wholeOptions = options.replace('32768', '262144').replace('4000000', '16000000');

  const {programs, proofs, chunks} = closedProgramWitnesses(body);
  const callees = [...body.matchAll(/^theorem callee_eq(\d+)\b/gm)];
  const sources = [...body.matchAll(/^theorem source_eq(\d+)\b/gm)];
  const [resolver, duplicateResolver] = body.matchAll(/^(?:noncomputable )?def callDecoder0 : CallResolver$/gm);
  assert(resolver && !duplicateResolver, 'Missing or duplicate factored call resolver');
  assert.equal(programs.length, count, 'Program count differs from the referenced JSON');
  assert.equal(callees.length, count, 'Incomplete callee claims');
  assert.equal(sources.length, count, 'Incomplete source claims');
  const sourceStart = callees[0].index;
  const bytesStart = chunks[0].index;
  assert(programs[0].index < resolver.index && resolver.index < sourceStart && sourceStart < bytesStart &&
    bytesStart < proofs[0].index, 'Unexpected proof section order');

  const stages = [];
  function stage(name, needs, contents, ending = close, scopedOptions = options) {
    const moduleImports = needs.length ? needs.map(dep => 'import ' + dep + '\n').join('') : imports;
    stages.push({name, needs, contents, text: moduleImports + scopedOptions + namespace + contents + ending});
  }
  stage('ReplayCodecs', [], body.slice(0, programs[0].index));
  stage('ReplayPrograms', ['ReplayCodecs'], body.slice(programs[0].index, resolver.index));
  stage('ReplayResolver', ['ReplayPrograms'], body.slice(resolver.index, sourceStart));

  let nextChunk = 0;
  const byteStages = [];
  for (let index = 0; index < count; index++) {
    const callee = callees[index], source = sources[index], proof = proofs[index];
    const end = callees[index + 1]?.index ?? bytesStart;
    assert.equal(Number(callee[1]), index, 'Unexpected callee claim order');
    assert.equal(Number(source[1]), index, 'Unexpected source claim order');
    assert(callee.index < source.index && source.index < end &&
      body.slice(callee.index, source.index).includes('#print axioms callee_eq' + index + '\n') &&
      body.slice(source.index, end).endsWith('#print axioms source_eq' + index + '\n'),
    'Missing or displaced source/callee proof at ' + index);
    stage('ReplaySource' + index, ['ReplayResolver'], body.slice(callee.index, end));

    const endChunk = Number(proof[3]) + 1;
    const segment = body.slice(chunks[nextChunk].index, chunks[endChunk]?.index ?? proofs[0].index);
    for (const [, occurrence] of segment.matchAll(/\bbytes_chunk(\d+)\b/g)) {
      assert(Number(occurrence) >= nextChunk && Number(occurrence) < endChunk,
        'Cross-program byte proof reference at ' + index);
    }
    assert(index === 0 || proofs[index - 1].index + proofs[index - 1][0].length === proof.index,
      'Unexpected gap between program byte claims');
    const byteName = 'ReplayBytes' + index;
    stage(byteName, ['ReplayPrograms'], segment + proof[0], '#print axioms program_bytes' + index + '\n' + close);
    byteStages.push(byteName);
    nextChunk = endChunk;
  }
  const last = proofs.at(-1);
  const final = body.slice(last.index + last[0].length);
  assert.equal([...final.matchAll(/^theorem json_matches : /gm)].length, 1, 'Missing or duplicate whole-byte claim');
  assert(final.includes(' = include_str ' + JSON.stringify(reference) + ' := by\n'),
    'Whole-byte claim must use the exact local reference');
  assert(final.endsWith(close + '#print axioms ' + qualified + 'json_matches\n'),
    'Missing or displaced whole-byte ledger');
  stage('ReplayWhole', byteStages, final, '', wholeOptions);
  return stages;
}

export function forgeReference(document) {
  const marker = Buffer.from('"version":1,');
  const start = document.indexOf(marker);
  assert(start >= 0, 'Reference has no generated version byte to mutate');
  const offset = start + marker.length - 2;
  const bytes = Buffer.from(document);
  bytes[offset] = 0x32;
  return {offset, before: document[offset], after: bytes[offset], bytes};
}

export function requireForgedWhole(result, file, finishLine, objectExists) {
  const diagnostic = requireKernelFalseClaim(result, 'Forged whole JSON bytes');
  assert(diagnostic.split('\n').some(line => line.startsWith(file + ':' + finishLine + ':') &&
    line.includes('error: Tactic \x60rfl\x60 failed')),
  'Expected a byte equality failure in the original whole proof');
  assert(!objectExists, 'Forged whole certificate produced an object');
}

function requireLedger(result, label, claim) {
  const prefix = "'" + qualified + claim + "' ";
  requireLeanSuccess(result, label, prefix);
  const ledgers = result.stdout.split('\n').filter(line =>
    line.startsWith(prefix + 'depends on axioms:') || line === prefix + 'does not depend on any axioms');
  assert.equal(ledgers.length, 1, label + ': missing or duplicate ' + claim + ' ledger');
}

// A whole positive or forged equality checks all of the original bytes
// in one Lean process. Allow the same wall time as a mount closure step.
// All Lean options, the enclosing job limit and failure checks stay fixed.
export function replayTimeout(kind) {
  if (kind === 'ordinary') return 300_000;
  assert(kind === 'whole' || kind === 'forged', 'Unknown replay stage');
  return 600_000;
}

// Each leaf is one -j1 Lean process. Shared imports and both -j2 whole
// checks remain serial, even when there is room for two independent leaves.
export function replayLeafWorkers(requested = process.env.VETCH_LEAN_BUILD_WORKERS ?? '2',
    available = process.availableMemory?.() ?? 0) {
  assert(requested === '1' || requested === '2', 'VETCH_LEAN_BUILD_WORKERS must be 1 or 2');
  return requested === '2' && available >= 4 * 1024 ** 3 ? 2 : 1;
}

function runLeaf(command, argv, options) {
  return new Promise(resolve => {
    const child = childProcess.execFile(command, argv, options, (error, stdout, stderr) => {
      // execFile reports ordinary exit1 as an error. Preserve its diagnostic
      // for scoped source refusals. A timeout, signal or spawn error is fatal.
      const killed = child.killed || error?.killed;
      const exited = !killed && (!error || (Number.isInteger(error.code) && error.code >= 0 && !error.signal));
      resolve({stdout, stderr, status: exited ? (error?.code ?? 0) : null, signal: error?.signal ?? null,
        error: exited ? undefined : error ?? new Error('Replay child terminated before completion')});
    });
  });
}

async function replayLeaves(leaves, workers, check) {
  if (workers === 1) {
    for (const step of leaves) await check(step);
    return;
  }
  const controller = new AbortController();
  const interrupt = () => controller.abort();
  let cursor = 0;
  async function consume() {
    try {
      // Start rows in plan order so the report does not depend on completion order.
      while (cursor < leaves.length && !controller.signal.aborted)
        await check(leaves[cursor++], controller.signal);
    } catch (error) {
      cursor = leaves.length;
      throw error;
    }
  }
  process.once('SIGINT', interrupt);
  process.once('SIGTERM', interrupt);
  try {
    const results = await Promise.allSettled(Array.from({length: workers}, consume));
    controller.signal.throwIfAborted();
    for (const result of results) if (result.status === 'rejected') throw result.reason;
  } finally {
    process.off('SIGINT', interrupt);
    process.off('SIGTERM', interrupt);
  }
}

export async function replayClosedCertificate(leanPath, certificatePath, documentPath) {
  const limit = replayLeafWorkers();
  const lean = realpathSync(leanPath);
  const certificateBytes = read(certificatePath);
  const certificate = certificateBytes.toString('utf8');
  const document = read(documentPath);
  const data = JSON.parse(document);
  const count = (data.private_aeneas_result ?? data).functions.length;
  const reference = basename(documentPath);
  const plan = planClosedReplay(certificate, count, reference);
  const forgery = forgeReference(document);
  const out = realpathSync(mkdtempSync(join(tmpdir(), 'aeneas-closed-replay-')));
  console.log(out);
  const leanPathPrefix = process.env.LEAN_PATH;
  const env = {...process.env, LEAN_PATH: [out, leanPathPrefix].filter(Boolean).join(delimiter)};
  const report = {complete: false, sourceComplete: false, byteComplete: false,
    inputs: {certificate: hash(certificateBytes), reference: hash(document), lean: hash(read(lean)), leanPathPrefix},
    count, forgery: {offset: forgery.offset, before: forgery.before, after: forgery.after, sha256: hash(forgery.bytes)}, stages: {}};
  const save = () => writeFileSync(join(out, 'report.json'), JSON.stringify(report, null, 2) + '\n');
  write(join(out, reference), document);
  save();
  const positiveResults = new Map();
  async function runStage(step, dir, kind, signal) {
    const name = step.name;
    const file = join(dir, name + '.lean');
    const object = join(dir, name + '.olean');
    const label = kind === 'forged' ? 'forgedWhole' : name;
    const sha256 = hash(step.text);
    const row = report.stages[label] = {sha256, exactBodySha256: hash(step.contents), needs: step.needs};
    const unavailable = step.needs.filter(dep => report.stages[dep]?.passed !== true);
    if (unavailable.length) {
      row.skipped = unavailable;
      save();
      return;
    }
    write(file, step.text);
    assert(!existsSync(object), 'Replay target must be fresh');
    const whole = kind !== 'ordinary';
    const worker = whole ? ['-j2', '-s262144', '-DElab.async=true'] : ['-j1', '-DElab.async=false'];
    const args = [...worker, '-M8192', '-DwarningAsError=true', '--root=' + dir, '-o', object, file];
    // Join the same checked Lean command after raising just its inherited soft
    // stack. Pass all paths as arguments rather than interpolating shell text.
    const command = whole ? '/bin/sh' : lean;
    const argv = whole ? ['-c', 'ulimit -S -s 65520 && exec "$@"', 'aeneas-whole', lean, ...args] : args;
    const timeout = replayTimeout(kind);
    const started = performance.now();
    const options = {cwd: dir, env, encoding: 'utf8', timeout, maxBuffer: 16 * 1024 * 1024};
    const result = signal ? await runLeaf(command, argv, {...options, signal})
      : childProcess.spawnSync(command, argv, options);
    Object.assign(row, {command, argv, timeoutMs: timeout, status: result.status, signal: result.signal,
      processError: result.error?.message, elapsedSeconds: (performance.now() - started) / 1000});
    write(join(dir, name + '.stdout'), result.stdout ?? '');
    write(join(dir, name + '.stderr'), result.stderr ?? '');
    try {
      if (kind === 'forged') {
        const finishLine = step.text.split('\n').findIndex(line => line === '  byte_string_finish') + 1;
        assert(finishLine > 0, 'Missing whole equality tactic');
        requireForgedWhole(result, file, finishLine, existsSync(object));
      } else {
        const sourceIndex = name.match(/^ReplaySource(\d+)$/)?.[1];
        const byteIndex = name.match(/^ReplayBytes(\d+)$/)?.[1];
        if (kind === 'whole') requireLedger(result, name, 'json_matches');
        else if (byteIndex !== undefined) requireLedger(result, name, 'program_bytes' + byteIndex);
        else if (sourceIndex !== undefined) {
          requireLedger(result, name, 'callee_eq' + sourceIndex);
          requireLedger(result, name, 'source_eq' + sourceIndex);
        } else requireProcessSuccess(result, name);
        assert(existsSync(object), 'Expected a fresh checked Lean object');
        row.objectSha256 = hash(read(object));
        positiveResults.set(name, result);
      }
      row.passed = true;
    } catch (error) {
      row.passed = false;
      row.failure = error.message.slice(0, 4096);
    }
    save();
  }

  const whole = plan.at(-1);
  const leaves = [];
  for (const step of plan.slice(0, -1)) {
    if (/^Replay(?:Source|Bytes)\d+$/.test(step.name)) leaves.push(step);
    else await runStage(step, out, 'ordinary');
  }
  // Prefix proofs may take minutes. Recheck available memory before starting a second child.
  const workers = Math.min(limit, replayLeafWorkers());
  await replayLeaves(leaves, workers, (step, signal) => runStage(step, out, 'ordinary', signal));
  await runStage(whole, out, 'whole');
  if (report.stages.ReplayWhole.passed) {
    const negative = join(out, 'forged');
    mkdirSync(negative);
    write(join(negative, reference), forgery.bytes);
    await runStage(whole, negative, 'forged');
  }
  report.byteComplete = report.stages.ReplayWhole.passed === true && report.stages.forgedWhole?.passed === true;
  const sourceStages = plan.filter(step => /^ReplaySource\d+$/.test(step.name));
  report.sourceComplete = sourceStages.every(step => positiveResults.has(step.name));
  save();
  if (report.sourceComplete && report.byteComplete) {
    const result = positiveResults.get(whole.name);
    const sourceResults = sourceStages.map(step => positiveResults.get(step.name));
    requireClosedCompletion({...result, stdout: [...sourceResults, result].map(r => r.stdout).join('\n'),
      stderr: [...sourceResults, result].map(r => r.stderr).join('\n')}, certificate, 'Staged closed certificate', count);
    report.complete = true;
  }
  save();
  return {out, report};
}

if (process.argv[1] === fileURLToPath(import.meta.url)) {
  const args = process.argv.slice(2);
  assert.equal(args.length, 3, 'usage: aeneas_staged_replay.mjs LEAN CERTIFICATE REFERENCE_JSON');
  const {out, report} = await replayClosedCertificate(...args);
  assert(report.complete, 'Incomplete closed certificate. See ' + join(out, 'report.json'));
}
