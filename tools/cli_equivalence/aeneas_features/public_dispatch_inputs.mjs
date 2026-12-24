// Exercise the actual pinned source bundle before running any kernel jobs.
import assert from 'node:assert/strict';
import {appendFileSync, mkdirSync, renameSync} from 'node:fs';
import {join, resolve} from 'node:path';
import {hash, load, save} from '../../cli_parity/checks.mjs';
import {dispatchPins, stageDispatchInputs} from './checked_dispatch.mjs';

assert.equal(process.argv.length, 5, 'expected PACKAGE ORIGINAL NEW_DIRECTORY');
const [pkg, original, out] = process.argv.slice(2).map(p => resolve(p));
const command = hash(join(pkg, 'aeneas-emit-js'));
const manifest = load(join(pkg, 'package.json'));
assert.equal(command, manifest.sha256);
const identity = dispatchPins(original);
assert.deepEqual(identity, manifest.dispatch);
mkdirSync(out);
const source = join(out, 'clean');
stageDispatchInputs(identity, source);
const {inputs} = identity;
assert.deepEqual(dispatchPins(source).inputs, inputs);
const checked = {};
for (const name of ['BrowserPlatform', 'BrowserBoundary']) {
  const path = 'source/proof/' + name + '.lean';
  assert.equal(hash(join(source, path)), inputs[path]);
  const copy = join(out, name);
  stageDispatchInputs(identity, copy);
  const file = join(copy, path);
  renameSync(file, file + '.saved');
  assert.throws(() => dispatchPins(copy), e => e.code === 'ENOENT' && e.path === file);
  renameSync(file + '.saved', file);
  appendFileSync(file, '\n');
  assert.throws(() => dispatchPins(copy),
    {name:'AssertionError', message: new RegExp('^incorrect dispatch provenance ' + path)});
  // A change after the package identity was checked must also fail.
  assert.throws(() => stageDispatchInputs({inputs, source:copy}, join(out, name + '-staged')),
    {name:'AssertionError', message:new RegExp('^changed dispatch input ' + path)});
  checked[name] = inputs[path];
}
save(join(out, 'checked.json'), {command, checked});
console.log('Checked both pinned browser proofs and six missing or changed source controls');
