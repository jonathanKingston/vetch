// Run the retained complete model proof and every direct reader refusal
// on the exact public input. No private replacement of a failing command.
import assert from 'node:assert/strict';
import {copyFileSync, mkdirSync} from 'node:fs';
import {join, resolve} from 'node:path';
import {falseClaim} from '../../aeneas_certificate.mjs';
import {actions} from '../../aeneas_collection_source.mjs';
import {joined} from '../../aeneas_collection_join.mjs';
import {functionalFixture} from '../../aeneas_functional_fixture.mjs';
import {hash, load, matchPair, read, root, save} from '../../cli_parity/checks.mjs';

assert.equal(process.argv.length, 7);
const [bundle, stage, build, inputs, out] = process.argv.slice(2).map(p => resolve(p));
const dir = join(inputs, 'evidence/todo-0-first'), file = key => join(dir, key);
const receipt = load(file('report.json')), report = load(join(inputs, 'report.json'));
assert(receipt.complete && report.complete);
assert.equal(hash(file('report.json')), report.cases['todo-0'].evidence.proof);
assert.equal(hash(join(stage, 'ExportAeneasScalar.olean')), receipt.identity.exporter);
assert.equal(hash(file('Probe.olean')), receipt.hashes.module);
assert.equal(hash(file('unit.json')), receipt.hashes.document);
mkdirSync(out);
const dest = name => join(out, name);
// Import the original module as a unit, including Lean's private and
// server parts. The reader still needs a separate copy of the raw input.
process.env.LEAN_PATH = dir;
copyFileSync(file('Probe.llbc'), dest('Probe.llbc'));
copyFileSync(join(inputs,'reference/scalar.mjs'), dest('scalar.mjs'));
assert.equal(report.runtime.scalar, hash(dest('scalar.mjs')));
const f = functionalFixture({root, bundle, stage, out, lean:'lean'});
const driver = join(root, 'tools/aeneas_collection_native.rs');
assert.equal(report.observations.driver, hash(driver));
f.run('rustc','rustc',['--edition=2024','-Dwarnings','-C','overflow-checks=on',driver,'-o',dest('native')]);
const header = load(file('header.json'));
const artifacts = {module_name:'Probe', llbc:read(file('Probe.llbc')), lean_module:read(file('Probe.lean'))};
const program = actions(artifacts.lean_module, 'Probe', 'dispatch');
await joined({f, out, bin:join(build,'strict'), codec:false, program, artifacts, header, driver}, 'model');
assert.equal(hash(file('Probe.olean')), receipt.hashes.module);
assert.equal(hash(file('Probe.lean')), receipt.hashes.source);
const control = load(dest('model/report.json'));
assert.equal(control.complete, true);
assert.equal(control.refusals, 15);
assert.equal(control.hashes['rows.stdout'], report.observations.rows);
assert.equal(control.hashes['unit.json'], receipt.hashes.document);
assert.equal(control.hashes['Certificate.lean'], receipt.hashes.certificate);
assert.deepEqual(control.claims, receipt.claims);
matchPair(dest('model/aeneas.mjs'), join(inputs, 'candidate/todo-0.mjs'));
const stale = save(dest('model/wrong/Stale.lean'), read(file('Claims.lean')));
falseClaim(f.invoke('stale','lean',[...f.kernel,stale]), 'stale model', stale, 'json_matches');
Object.assign(f.receipt, {complete:true, receipt:hash(file('report.json')), controls:hash(dest('model/report.json'))});
f.save();
console.log('Exact model source, live Charon witnesses, coherent and stale challenges checked');
