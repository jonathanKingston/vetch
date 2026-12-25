// Replay the same source/byte, minimum-value guard and witness controls
// as the original isolated word proof using the real positional artifacts.
import assert from 'node:assert/strict';
import {copyFileSync, mkdirSync} from 'node:fs';
import {join, resolve} from 'node:path';
import {functionalFixture} from '../../aeneas_functional_fixture.mjs';
import {checkMethodProofs} from '../../aeneas_word_method_checks.mjs';
import {wordMethods} from '../../aeneas_word_bits_cases.mjs';
import {hash, load, matchPair, root} from '../../cli_parity/checks.mjs';

assert.equal(process.argv.length, 7, 'expected BUNDLE STAGE BUILD WORD_COMMANDS NEW_DIRECTORY');
const [bundle, stage, build, inputs, out] = process.argv.slice(2).map(p => resolve(p));
const id = 'wrapping_checked', dir = join(inputs, 'evidence', id + '-first');
const file = name => join(out, name), original = name => join(dir, name);
const receipt = load(original('report.json')), report = load(join(inputs, 'report.json'));
assert(report.complete && receipt.complete);
assert.equal(hash(original('report.json')), report.cases[id].evidence.proof);
assert.equal(receipt.policy, 'word-methods');
assert.deepEqual(receipt.names, wordMethods.names.map(n => 'AuditSource.' + n));
assert.equal(hash(join(stage, 'ExportAeneasScalar.olean')), receipt.identity.exporter);
assert.equal(hash(join(bundle, 'aeneas')), receipt.identity.translator);
assert.equal(hash(original('Probe.llbc')), report.cases[id].input);
assert.equal(hash(original('Probe.lean')), receipt.extractedHash);
for (const [key, name] of Object.entries({document: 'unit.json', source: 'Linked.lean',
  module: 'Linked.olean', certificate: 'Claims.lean'})) assert.equal(hash(original(name)), receipt.hashes[key]);

mkdirSync(out);
for (const ext of ['lean', 'llbc']) copyFileSync(original('Probe.' + ext), file('WordBits.' + ext));
const f = functionalFixture({root, stage, bundle, out, lean: 'lean'});
const {doc, js} = checkMethodProofs(f, file, wordMethods.names, join(build, 'strict'), 'AuditSource');
assert.equal(hash(doc), receipt.hashes.document);
assert.equal(hash(file('unit.lean')), receipt.hashes.certificate);
assert.equal(hash(file('Linked.lean')), receipt.hashes.source);
assert.equal(hash(file('Linked.llbc')), report.cases[id].input);
matchPair(js, join(inputs, 'candidate', id + '.mjs'));
Object.assign(f.receipt, {complete: true, origin: hash(original('report.json')),
  proof: hash(file('unit.lean')), module: hash(js)});
f.save();
console.log('Method module, guarded minimum, forged operations and source identities checked');
