// Correctness acceptance only; no benchmark timing or Rust-to-JS proof claim.
import {typescriptInputs} from './typescript_inputs.mjs';
import assert from 'node:assert/strict';
import {spawnSync} from 'node:child_process';
import fs from 'node:fs';
import path from 'node:path';
import {pathToFileURL} from 'node:url';
import {beginAttempt, bindInputs, hashFile, legacyRuntime, publishScanner} from './scanner_unit_freshness.mjs';
import {requireProcessSuccess} from './lean_rejection.mjs';
import {scannerCases, observeScanner, checkScannerBoundary, checkScannerChangingLength} from './scanner_unit_cases.mjs';
const [native, modulePath, legacyPath, checker, llbc, manifest, outputRoot, tscOverride, requestId, frontend = 'llbc', runtimeDir = new URL('../dist/', import.meta.url).pathname] = process.argv.slice(2);
assert(['llbc','aeneas'].includes(frontend), 'scanner frontend must be llbc or aeneas');
if (!outputRoot) throw Error('usage: scanner_unit.mjs NATIVE MODULE LEGACY CHECKER LLBC MANIFEST OUTPUT TSC REQUEST_ID [llbc|aeneas] [RUNTIME_DIR]');
const output = beginAttempt(outputRoot, requestId);
const declarations = modulePath.replace(/\.mjs$/, '.d.mts');
const tsc = tscOverride ?? new URL('../node_modules/typescript/bin/tsc', import.meta.url).pathname;
const runtime = legacyRuntime(legacyPath);
const sourceInputs = ['../src/scanner.rs', './scanner_native.rs', './scanner_unit.mjs', './scanner_unit_cases.mjs', './scanner_unit_freshness.mjs', './lean_rejection.mjs', './typescript_inputs.mjs', '../package-lock.json'].map(relative => new URL(relative, import.meta.url).pathname);
for (const name of ['scalar.mjs', 'scalar-add.mjs']) {
  const distRuntime = path.resolve(runtimeDir, name);
  if (distRuntime !== runtime) sourceInputs.push(distRuntime);
}
const emitter = new URL('../target/emitter/debug/scalar-unit-emit', import.meta.url).pathname;
const bindings = bindInputs([native, modulePath, declarations, legacyPath, runtime, checker, llbc, manifest, process.execPath, ...typescriptInputs(tsc), emitter, ...sourceInputs]);
assert.equal(hashFile(runtime), hashFile(path.resolve(runtimeDir, path.basename(runtime))), 'consumed legacy runtime differs from fresh dist runtime');
fs.copyFileSync(runtime, path.join(output, 'legacy-scalar.mjs'));
const module = await import(pathToFileURL(path.resolve(modulePath)));
const legacy = await import(pathToFileURL(path.resolve(legacyPath)));
const cases = scannerCases();
const hex = bytes => Buffer.from(bytes).toString('hex');
const requests = cases.map(({phase, headings, chunks}) => [phase, headings, ...chunks.map(b => hex(b) || '-')].join(' '));
const commands = [];
function command(args, input) {
  const result = spawnSync(args[0], args.slice(1), {encoding: 'utf8', input, maxBuffer: 32 * 1024 * 1024});
  const id = commands.length;
  for (const stream of ['stdout', 'stderr']) fs.writeFileSync(path.join(output, `command-${id}.${stream}`), result[stream] ?? '');
  if (input !== undefined) fs.writeFileSync(path.join(output, `command-${id}.input`), input);
  commands.push({argv: args, status: result.status, signal: result.signal, error: result.error?.message});
  fs.writeFileSync(path.join(output, 'commands.json'), JSON.stringify(commands, null, 2) + '\n');
  requireProcessSuccess(result, 'scanner correctness ' + args[0]);
  return result.stdout.trimEnd().split('\n');
}
const expected = command([native], requests.join('\n') + '\n');
assert.equal(expected.length, cases.length);
for (const [index, input] of cases.entries()) {
  assert.equal(observeScanner(module.scan, input), expected[index], `Core/Oxc history ${index}`);
  assert.equal(observeScanner(legacy.scan, input), expected[index], `legacy history ${index}`);
}
checkScannerBoundary(module.scan, assert);
checkScannerBoundary(legacy.scan, assert);
const changingLengthControls = checkScannerChangingLength(module.scan, legacy.scan, assert);
assert.deepEqual(module.scan(Buffer.from([35,32]), 0, 0), {phase: 2, headings: 1});
// Check Core on every reached single chunk, with each state supplied explicitly.
// Legacy supplies the transition request states; complete histories above have
// an independent unchanged native-Rust oracle, including overflow/panic.
const coreRequests = [], coreExpected = [];
for (const input of cases) {
  let {phase, headings} = input;
  for (const chunk of input.chunks) {
    coreRequests.push(`0 hex:${hex(chunk)} ${phase} ${headings}`);
    try {
      const state = legacy.scan(Uint8Array.from(chunk), phase, headings);
      coreExpected.push(state);
      ({phase, headings} = state);
    } catch (error) {
      assert.equal(error.constructor, Error); assert.equal(error.message, 'Rust panic');
      coreExpected.push('panic'); break;
    }
  }
}
const actual = command([checker, frontend, llbc, manifest], coreRequests.join('\n') + '\n');
assert.equal(actual.length, coreExpected.length);
actual.forEach((line, i) => assert.deepEqual(line === 'panic' ? line : JSON.parse(line), coreExpected[i], `Core transition ${i}`));
fs.copyFileSync(modulePath, path.join(output, 'scanner.mjs'));
fs.copyFileSync(declarations, path.join(output, 'scanner.d.mts'));
const types = path.join(output, 'scanner-types.mts');
fs.writeFileSync(types, `import {scan} from './scanner.mjs';
const result: {phase: number; headings: number} = scan(new Uint8Array(), 0, 0);
// @ts-expect-error byte views are required
scan([], 0, 0);
// @ts-expect-error scalar arguments are numbers
scan(new Uint8Array(), 0n, 0);
// @ts-expect-error result fields are numeric
const bad: string = result.phase;
`);
command([process.execPath, tsc, '--noEmit', '--strict', '--module', 'NodeNext', types]);
fs.writeFileSync(path.join(output, 'expected.json'), JSON.stringify(expected) + '\n');
fs.copyFileSync(new URL('./scanner_unit_cases.mjs', import.meta.url), path.join(output, 'scanner-cases.mjs'));
fs.copyFileSync(legacyPath, path.join(output, 'legacy.mjs'));
for (const name of ['scalar.mjs', 'scalar-add.mjs']) fs.copyFileSync(path.resolve(runtimeDir, name), path.join(output, name));
publishScanner(outputRoot, output, {requestId, frontend, histories:cases.length, coreTransitions:actual.length, changingLengthControls, bindings});
console.log(`Unchanged native Rust, legacy and shared ${frontend.toUpperCase()}/Core/Oxc scanner agree on ${cases.length} histories; ${actual.length} Core transitions and public boundary controls passed.`);
