// One module, including private Option consumers and the signed remainder
// that needs the original Rust witness in addition to functional equality.
import assert from 'node:assert/strict';
import {mkdirSync} from 'node:fs';
import {join, resolve} from 'node:path';
import {legacyReference} from './aeneas_legacy_reference.mjs';
import {functionalFixture} from './aeneas_functional_fixture.mjs';
import {checkMethodProofs} from './aeneas_word_method_checks.mjs';
import {wordMethods} from './aeneas_word_bits_cases.mjs';
import {hash, moduleAt, root, save} from './cli_parity/checks.mjs';

assert.equal(process.argv.length, 6);
const [stage, bundle, bin, out] = process.argv.slice(2).map(v => resolve(v));
const file = s => join(out, s);
mkdirSync(out);
const f = functionalFixture({root, stage, bundle, out, lean:'lean', integrated:true});
const {names, samples, check} = wordMethods;
f.receipt.extraction = f.extract('WordBits', 'BitSource', join(root, 'tools/wrapping_checked.rs'));
const {manifest, doc, js, flag} = checkMethodProofs(f, file, names, bin, 'BitSource');
const bindings = save(file('bindings.json'), {owned_collections:true, export_only:names});
const legacy = file('legacy.mjs');
f.run('legacy', legacyReference(bin), [file('WordBits.llbc'), legacy, bindings]);
const native = file('native');
f.run('rustc', 'rustc', ['--edition=2024', '-C', 'overflow-checks=on',
  join(root,'tools/wrapping_checked_native.rs'), '-o', native]);
const results = f.run('rows', native, [], samples().map(row => row.join(' ')).join('\n') + '\n');
const coreRows = samples().map(([name, ...args]) => [names.indexOf(name), ...args].join(' ')).join('\n') + '\n';
const core = f.run('core', join(bin,'scalar-unit-check'), [flag, 'aeneas', doc, manifest], coreRows);
assert.equal(core, results);
const observations = check(await moduleAt(js), results);
assert.deepEqual(observations, {valid:2589, panics:0, invalid:473, signedZero:198, negativeResults:18});
assert.deepEqual(check(await moduleAt(legacy), results), observations);
f.receipt.result = observations;
f.receipt.hashes = Object.fromEntries(['unit.json', 'unit.lean', 'WordBits.llbc', 'WordBits.lean',
  'Linked.lean', 'Linked.llbc', 'header.json', 'selection.json', 'aeneas.mjs', 'aeneas.d.mts',
  'legacy.mjs', 'legacy.d.mts', 'bindings.json', 'rows.stdout', 'core.stdout'].map(name => [name, hash(file(name))]));
f.receipt.complete = true;
f.save();
console.log('Aeneas wrapping and checked word methods', observations);
