import assert from 'node:assert/strict';
import {mkdirSync} from 'node:fs';
import {join} from 'node:path';
import {read, root, save} from './cli_parity/checks.mjs';
import {falseClaim} from './aeneas_certificate.mjs';
import {requireLeanSuccess} from './lean_rejection.mjs';

// Prove the exact module consumed by the browser, including the independent
// scalar. Per-export certificates run on separately emitted bytes.
export function checkRecordModule(f, out, names, selection, namespace, shared) {
  const file = name => join(out, name);
  const js = file('aeneas.mjs');
  assert.deepEqual(selection.exports.map(e => names[e.function]), selection.exports.map(e => e.name));
  assert.deepEqual(selection.exports.map(e => e.name).sort(), [...names].sort());
  const proof = file('Combined.lean');
  const selected = selection.exports.map(e => e.name);
  const driver = f.invoke('combined-driver', 'lean', [...f.kernel, '--run',
    join(root, 'proof/ValidateAeneasJsMain.lean'), namespace, proof, 'unit',
    'unit.lean', 'unit.json', 'selection.json', 'aeneas.mjs', 'aeneas.mjs', js, 'aeneas.mjs']);
  requireLeanSuccess(driver, 'combined module',
    'Aeneas exports certified: ' + names.length + ' (' + selected.join(', ') + '); not certified: 0.');
  const text = read(proof);
  const claims = names.flatMap((name, i) => ['e' + i + '_' + name + '_agrees', 'e' + i + '_' + name + '_rejects']);
  for (const name of shared) {
    assert(names.includes(name));
    claims.push('e' + names.indexOf(name) + '_' + name + '_shared');
  }
  for (const claim of ['bytes_match0', 'parses', 'fns_ok', ...claims])
    assert(text.includes('theorem ' + claim + ' '), claim);
  // Use the same single-threaded kernel budget as certify_aeneas_units.py
  // for this multi-export JS module. Source and callee checks keep their own.
  const flags = f.kernel.map(arg => arg === '-M4096' ? '-M8192' : arg);
  const kernel = (label, path) => f.invoke(label, 'lean', [...flags, path], undefined, out, 300_000);
  const positive = kernel('combined-kernel', proof);
  for (const claim of claims)
    requireLeanSuccess(positive, 'combined module', "'" + namespace + "." + claim + "' depends on axioms:");
  const dir = file('staleJs');
  mkdirSync(dir);
  save(join(dir, 'aeneas.mjs'), read(js) + ' ');
  const stale = save(join(dir, 'Combined.lean'), text);
  falseClaim(kernel('combined-stale', stale), 'stale module', stale, 'bytes_match0');
}
