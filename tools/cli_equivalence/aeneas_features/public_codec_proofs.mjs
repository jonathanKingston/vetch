// Exercise the same public codec bytes against the original direct reader
// and all of its source, equation and exact-byte challenges.
import assert from 'node:assert/strict';
import {mkdirSync} from 'node:fs';
import {join, resolve} from 'node:path';
import {functionalFixture} from '../../aeneas_functional_fixture.mjs';
import {codecControls} from '../../aeneas_codec_controls.mjs';
import {hash, load, matchPair, read, root, save} from '../../cli_parity/checks.mjs';
import {projectCodec, verifyCodecLedger} from './checked_codec.mjs';

assert.equal(process.argv.length, 7);
const [bundle, stage, build, inputs, out] = process.argv.slice(2).map(p => resolve(p));
const id = 'todo_json_fixture-0';
const dir = join(inputs, 'evidence', id+'-first'), src = key => join(dir, key);
const receipt = load(src('report.json')), report = load(join(inputs, 'report.json'));
assert(receipt.complete && report.complete);
assert.equal(hash(src('report.json')), report.cases[id].evidence.proof);
assert.equal(hash(join(stage, 'ExportAeneasScalar.olean')), receipt.identity.exporter);
assert.equal(hash(src('Probe.olean')), receipt.hashes.module);
assert.equal(hash(src('Claims.lean')), receipt.hashes.certificate);
assert.equal(hash(src('unit.json')), receipt.hashes.document);
const artifacts = {module_name:'Probe', llbc:read(src('Probe.llbc')), lean_module:read(src('Probe.lean'))};
const plan = load(src('patterns.json'));
const unbound = structuredClone(plan);
unbound.sites.pop();
const stale = structuredClone(plan);
stale.sites[0].call.generics.regions[0].Body = 2**31;
for (const broken of [unbound, stale]) assert.throws(() => projectCodec(artifacts.llbc, broken), /unwitnessed pattern instance/);
process.env.LEAN_PATH = dir;
mkdirSync(out);
const file = name => join(out, name);
const f = functionalFixture({root, bundle, stage, out, lean:'lean'});
const kernel = (key, path) => f.invoke(key, 'lean', [...f.kernel, path]);
const data = load(src('unit.json')), header = load(src('header.json')), proof = read(src('Claims.lean'));
const input = save(file('unit.json'), JSON.stringify(data));
const selection = {roots:receipt.names, exports:receipt.names.map((n, i) =>
  ({name:n.split('.').at(-1), function:i})), boundary:'checked_rust_scalars', source_artifacts:artifacts};
const manifest = save(file('selection.json'), selection);
const compiler = join(build, 'strict/scalar-unit-emit'), mode = '--collection-actions';
const js = file('direct.mjs');
f.run('direct', compiler, ['aeneas', input, manifest, js, mode]);
matchPair(js, join(inputs, 'candidate', id+'.mjs'));
verifyCodecLedger(kernel('positive', save(file('Claims.lean'), proof)), 'Probe', receipt.claims);
const {refusals, evidence} = codecControls({f, file, kernel, program:data.program, data, proof, header,
  artifacts, selection, compiler, mode});
assert.equal(refusals, 12);
Object.assign(f.receipt, {complete:true, refusals, receipt:hash(src('report.json')),
  evidence:Object.fromEntries(evidence.map(n => [n, hash(file(n))]))});
f.save();
console.log('Checked both pattern refusals, 12 source/reader refusals and five proof mutations');
