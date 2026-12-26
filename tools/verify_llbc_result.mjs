// Verify genuine Charon Result constructors, payload binding, and source refusals.
import { llbcDecls } from './llbc.mjs';
import assert from 'node:assert/strict';
import {spawnSync} from 'node:child_process';
import {existsSync, mkdirSync, readFileSync, writeFileSync} from 'node:fs';
import {join, resolve} from 'node:path';
import {pathToFileURL} from 'node:url';
import {requireProcessSuccess} from './lean_rejection.mjs';

const [unitEmitter, llbc, native, output] = process.argv.slice(2).map(path => resolve(path));
assert(unitEmitter && llbc && native && output);
mkdirSync(output);
const manifest = join(output, 'manifest.json');
writeFileSync(manifest, JSON.stringify({
  roots: ['branch'], exports: [{name: 'branch', function: 0}], boundary: 'checked_rust_scalars',
}), {flag: 'wx'});
const run = (command, args) => spawnSync(command, args, {encoding: 'utf8', timeout: 30_000});
const emit = (input, name) => run(unitEmitter, ['llbc', input, manifest, join(output, name + '.mjs')]);
for (const name of ['first', 'repeat']) requireProcessSuccess(emit(llbc, name), name);
for (const extension of ['mjs', 'd.mts']) {
  assert.deepEqual(readFileSync(join(output, 'first.' + extension)), readFileSync(join(output, 'repeat.' + extension)));
}
const reference = run(native, []);
requireProcessSuccess(reference, 'native Result oracle');
const {branch} = await import(pathToFileURL(join(output, 'first.mjs')));
const samples = reference.stdout.trim().split('\n');
assert.equal(samples.length, 6);
for (const row of samples) {
  const [value, allowed, expected] = row.split('\t');
  assert.equal(branch(Number(value), allowed === 'true'), Number(expected));
}

const source = JSON.parse(readFileSync(llbc, 'utf8'));
const expectRefusal = (name, change, expected) => {
  const altered = structuredClone(source);
  change(altered.translated);
  const input = join(output, name + '.llbc');
  writeFileSync(input, JSON.stringify(altered), {flag: 'wx'});
  const result = emit(input, name);
  assert.equal(result.error, undefined);
  assert.equal(result.signal, null);
  assert.equal(result.status, 1);
  assert.equal(result.stdout, '');
  assert.equal(result.stderr.trim(), 'scalar unit refused: ' + expected);
  assert(!existsSync(join(output, name + '.mjs')) && !existsSync(join(output, name + '.d.mts')));
};
expectRefusal('wrong-formal-parameter', translated => {
  const result = llbcDecls(translated.type_decls).find(decl => decl?.item_meta.diagnostic_item === 'Result');
  result.kind.Enum[1].fields[0].ty.Untagged.TypeVar.Free = 0;
}, 'invalid standard Result declaration');
expectRefusal('wrong-success-arm', translated => {
  const caller = llbcDecls(translated.fun_decls).find(decl => decl?.item_meta.name.Untagged.elem.Ident?.[0] === 'branch');
  const arms = caller.body.Structured.body.statements.find(stmt => stmt.kind.Switch).kind.Switch.data.branches;
  [arms[0][1], arms[1][1]] = [arms[1][1], arms[0][1]];
}, 'Result branch payload has the wrong variant, source, or type');
console.log('Pinned LLBC Result constructors and both match lanes agree with native Rust. Both altered sources refused.');
