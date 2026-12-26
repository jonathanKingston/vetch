#!/usr/bin/env node
// Focused source-backed orchestration, distinct from compiler implementation.
// Uses installed pinned targets only; never substitutes synthetic/native32 data.
import assert from 'node:assert/strict';
import fs from 'node:fs';
import os from 'node:os';
import path from 'node:path';
import {spawnSync} from 'node:child_process';
import {fileURLToPath} from 'node:url';
import {createHash} from 'node:crypto';
import {requireProcessSuccess} from './lean_rejection.mjs';
import {freshRunDirectory,requireAbsent,publishProfiles} from './llbc_unsigned_outputs.mjs';
const root = fileURLToPath(new URL('..', import.meta.url));
const args = process.argv.slice(2);
const bundle = args.shift();
if (!bundle) throw Error('usage: node tools/verify_llbc_unsigned.mjs BUNDLE [--target-dir DIR] [--output-dir DIR] [--require-wasm32]');
let targetDir = path.join(root, 'target/lint');
let outputRoot;
let attemptDirectory;
let requireWasm32 = false;
while (args.length) {
  const flag = args.shift();
  if (flag === '--require-wasm32') requireWasm32 = true;
  else if (flag === '--target-dir') targetDir = path.resolve(args.shift());
  else if (flag === '--output-dir') outputRoot = path.resolve(args.shift());
  else throw Error('unknown option ' + flag);
}
outputRoot ??= fs.mkdtempSync(path.join(os.tmpdir(), 'llbc-unsigned-source-'));
fs.mkdirSync(outputRoot, {recursive: true});
function run(command, {input, capture = false} = {}) {
  if(attemptDirectory)fs.writeFileSync(path.join(attemptDirectory,'report.json'),JSON.stringify({complete:false,phase:command.map(String),runDirectory:attemptDirectory})+'\n');
  const result = spawnSync(command[0], command.slice(1).map(String), {
    cwd: root, encoding: 'utf8', input, maxBuffer: 16 * 1024 * 1024,
  });
  requireProcessSuccess(result,'LLBC unsigned source command '+command[0]);
  if (!capture) {
    if (result.stdout) process.stdout.write(result.stdout);
    if (result.stderr) process.stderr.write(result.stderr);
  }
  return result.stdout;
}
const parameters = {
  byte: ['u8'], size: ['usize'], widen_byte: ['u8'], widen_word: ['u32'],
  narrow_byte: ['usize'], narrow_word: ['usize'], byte_word: ['u8'], word_byte: ['u32'],
  full_width: [],
  ...Object.fromEntries(['eq', 'ne', 'lt', 'le', 'gt', 'ge'].map(name => [name + '_size', ['usize', 'usize']])),
  select: ['usize', 'usize', 'bool'], called: ['usize'], snapshot: ['usize', 'u8'], rotate: ['u32', 'usize', 'usize'],
};
const names = Object.keys(parameters);
function expected(name, args, bits) {
  const values = args.map((text, index) => parameters[name][index] === 'bool' ? text === 'true' : BigInt(text));
  const [a, b] = values;
  if (name === 'full_width') return String((1n << BigInt(bits)) - 1n);
  if (['byte', 'size', 'widen_byte', 'widen_word', 'byte_word', 'called'].includes(name)) return String(a);
  if (name === 'narrow_byte' || name === 'word_byte') return String(a % 256n);
  if (name === 'narrow_word') return String(a % (1n << 32n));
  if (name.endsWith('_size')) return {eq_size: a === b, ne_size: a !== b, lt_size: a < b, le_size: a <= b, gt_size: a > b, ge_size: a >= b}[name];
  if (name === 'select') return String(values[2] ? a : b);
  if (name === 'snapshot') return {byte: String(b), size: String(a), low: String(a % (1n << 32n))};
  if (name === 'rotate') return String(a % 2n === 0n ? b : values[2]);
  throw Error('unknown oracle operation ' + name);
}
function cases(bits) {
  const mask = (1n << BigInt(bits)) - 1n;
  const sizes = [0n, 1n, 255n, 256n, (1n << 32n) - 1n];
  if (bits === 64) sizes.push(1n << 32n, (1n << 53n) - 1n, 1n << 53n, (1n << 53n) + 1n, mask - 1n, mask);
  let seed = 0x1234567890abcdefn;
  const seedMask = (1n << 64n) - 1n;
  for (let index = 0; index < 32; index++) {
    seed = (seed ^ (seed << 13n)) & seedMask;
    seed ^= seed >> 7n;
    seed = (seed ^ (seed << 17n)) & seedMask;
    sizes.push(seed & mask);
  }
  const rows = [];
  for (const [name, kinds] of Object.entries(parameters)) {
    let operands;
    if (!kinds.length) operands = [[]];
    else if (kinds.length === 1) {
      const values = kinds[0] === 'u8' ? [0n, 1n, 254n, 255n] : kinds[0] === 'u32' ? [0n, 1n, 255n, 256n, (1n << 32n) - 1n] : sizes;
      operands = values.map(value => [String(value)]);
    } else if (name === 'snapshot') operands = sizes.map(value => [String(value), '255']);
    else if (name === 'rotate') operands = [0, 1, 2, 7].flatMap(count => sizes.slice(0, 11).map(value => [String(count), String(value), String(mask)]));
    else if (name === 'select') operands = sizes.slice(0, 11).flatMap(value => ['false', 'true'].map(flag => [String(value), String(mask), flag]));
    else operands = sizes.flatMap(value => [value, mask].map(other => [String(value), String(other)]));
    rows.push(...operands.map(args => ({name, args, kinds, expected: expected(name, args, bits)})));
  }
  return rows;
}
// Diagnostic JSON has only numeric scalar fields in the known Snapshot shape.
// Preserve decimal tokens before JSON.parse so full u64 values never round.
function exactObserved(text) {
  if (text === 'true' || text === 'false') return text === 'true';
  if (/^\d+$/.test(text)) return text;
  return JSON.parse(text.replace(/(:\s*)(\d+)(?=\s*[,}])/g, '$1"$2"'));
}
const lines = output => output.trimEnd().split('\n').map(exactObserved);
const installed = run(['rustup', 'target', 'list', '--installed'], {capture: true}).trim().split('\n');
if (requireWasm32 && !installed.includes('wasm32-unknown-unknown')) {
  throw Error('complete LLBC unsigned verification requires installed pinned wasm32-unknown-unknown; no synthetic/native32 substitution');
}
const outputDir=freshRunDirectory(outputRoot);
attemptDirectory=outputDir;
console.log('Fresh LLBC unsigned attempt: '+outputDir);
const profiles = [['host', null]];
if (installed.includes('wasm32-unknown-unknown')) profiles.push(['wasm32', 'wasm32-unknown-unknown']);
run(['cargo', 'build', '--locked', '--manifest-path', 'emitter/Cargo.toml', '--target-dir', targetDir,
  '--bin', 'scalar-unit-emit', '--bin', 'scalar-unit-check']);
const emitter = path.join(targetDir, 'debug/scalar-unit-emit');
const checker = path.join(targetDir, 'debug/scalar-unit-check');
const native = path.join(outputDir, 'native');
run(['rustc', '--edition=2024', '-C', 'overflow-checks=on', 'tools/llbc_unsigned_native.rs', '-o', native]);
const reports = [];
for (const [label, target] of profiles) {
  const llbc = path.join(outputDir, label + '.llbc');
  const command = [path.join(bundle, 'charon'), 'rustc', '--preset=aeneas', '--sysroot=default',
    '--no-dedup-serialized-ast', '--dest-file=' + llbc, '--', '--crate-type=lib',
    '--crate-name=llbc_unsigned_fixture', '--edition=2024', '-C', 'overflow-checks=on'];
  if (target) command.push('--target=' + target);
  requireAbsent([llbc]);
  run([...command, path.join(root, 'tools/llbc_unsigned_fixture.rs')]);
  const extracted = JSON.parse(fs.readFileSync(llbc, 'utf8'));
  assert.equal(extracted.charon_version, '0.1.343');
  assert.equal(extracted.has_errors, false);
  const targets = extracted.translated.target_information;
  assert.equal(targets.length, 1);
  const bits = targets[0].value.target_pointer_size * 8;
  assert.ok(bits === 32 || bits === 64);
  if (target) assert.equal(bits, 32);
  const manifest = path.join(outputDir, label + '.json');
  fs.writeFileSync(manifest, JSON.stringify({roots: names, exports: names.map((name, index) => ({name, function: index})), boundary: 'checked_rust_scalars'}));
  const module = path.join(outputDir, label + '.mjs');
  requireAbsent([module,module.replace(/\.mjs$/,'.d.mts')]);
  run([emitter, 'llbc', llbc, manifest, module]);
  assert.ok(fs.statSync(module).size>0);assert.ok(fs.statSync(module.replace(/\.mjs$/,'.d.mts')).size>0);
  const rows = cases(bits);
  const reference = rows.map(row => row.expected);
  const coreInput = rows.map(row => [names.indexOf(row.name), ...row.args].join(' ')).join('\n') + '\n';
  const observedCore = lines(run([checker, 'llbc', llbc, manifest], {input: coreInput, capture: true}));
  assert.deepEqual(observedCore, reference, 'Core vs exact unsigned oracle');
  let wasm;
  let control;
  if (target) {
    wasm = path.join(outputDir, 'control32.wasm');
    run(['rustc', '--edition=2024', '--target=' + target, '--crate-type=cdylib', '-C', 'overflow-checks=on', 'tools/llbc_unsigned_wasm.rs', '-o', wasm]);
    control = 'genuine Rust wasm32 (scalar fields for record results)';
  } else {
    const nativeInput = rows.map(row => [row.name, ...row.args].join(' ')).join('\n') + '\n';
    assert.deepEqual(lines(run([native], {input: nativeInput, capture: true})), reference, 'native host Rust vs Core');
    control = 'native host Rust';
  }
  const output = run(['node', 'tools/llbc_unsigned_checks.mjs', module, bits, ...(wasm ? [wasm] : [])], {input: JSON.stringify(rows), capture: true});
  process.stdout.write(output);
  reports.push({label, profile: bits, target: targets[0].key, cases: rows.length, control, llbc, module});
}
const complete=reports.length===2;
let publishedFiles={};
if(complete){
  const typeSource=fs.readFileSync(path.join(root,'tools/llbc_unsigned_types.mts'),'utf8');
  const prefix='../target/llbc-unsigned-source/';assert.equal(typeSource.split(prefix).length,3);
  const types=path.join(outputDir,'types.mts');fs.writeFileSync(types,typeSource.replaceAll(prefix,'./'));
  run(['node',path.join(root,'node_modules/typescript/bin/tsc'),'--noEmit','--strict','--module','NodeNext',types]);
  publishedFiles=publishProfiles(outputRoot,outputDir,reports);
}
const report = {
  complete, runDirectory:outputDir,
  harnessSourceSha256:createHash('sha256').update(fs.readFileSync(fileURLToPath(import.meta.url))).digest('hex'),
  reports, publishedFiles,
  target32: complete ? 'checked genuine extraction/Wasm' : 'not run: pinned wasm32 target not installed',
  limits: 'behavioral evidence; not frontend/TypeFacts/native JS/printing preservation proofs',
};
const bytes=JSON.stringify(report,null,2)+'\n';
fs.writeFileSync(path.join(outputDir,'report.json'),bytes);
// A new complete report is the publication marker. An early exit cannot reuse
// a prior report: verify.py requires fresh report bytes and matching source hash.
fs.writeFileSync(path.join(outputRoot,'report.json'),bytes);
console.log(JSON.stringify({artifacts: outputDir, ...report}, null, 2));
