// Recheck the exact command artifacts through the direct functional reader.
// Retain the original factory forgery test and every role mutation.
import assert from 'node:assert/strict';
import {mkdirSync} from 'node:fs';
import {join, resolve} from 'node:path';
import {falseClaim} from '../../aeneas_certificate.mjs';
import {parseChecked, project} from '../../aeneas_callback_projection.mjs';
import {readSource, certificate} from '../../aeneas_named_factory_source.mjs';
import {functionalFixture} from '../../aeneas_functional_fixture.mjs';
import {checkTransfers} from '../../aeneas_named_transfers.mjs';
import {hash, load, matchPair, read, root, save} from '../../cli_parity/checks.mjs';
import {verifyFactoryLedger} from './checked_factories.mjs';

assert.equal(process.argv.length, 7);
const [bundle, stage, build, inputs, out] = process.argv.slice(2).map(p => resolve(p));
mkdirSync(out);
const id = 'host_callbacks-false', dir = join(inputs, 'evidence', id + '-first');
const file = name => join(dir, name), dest = name => join(out, name);
const receipt = load(file('report.json'));
assert(receipt.complete);
assert.equal(hash(file('report.json')), load(join(inputs, 'report.json')).cases[id].evidence.proof);
assert.equal(hash(join(stage, 'ExportAeneasScalar.olean')), receipt.identity.exporter);
assert.equal(hash(file('Named.olean')), receipt.hashes.module);
assert.equal(hash(file('unit.json')), receipt.hashes.document);
const policy = join(root, 'emitter/NAMED-CALLBACK-HOSTS.json');
const original = parseChecked(read(file('Named.llbc')));
const {sites, edits} = load(file('plan.json'));
assert.equal(project(original, edits), read(file('Projection.llbc')));
const names = ['mount', 'handle'];
const model = readSource(read(file('Named.lean')), original, sites, names);
const header = load(file('header.json'));
const {proof, data} = certificate(model, header);
assert.equal(JSON.stringify(data), read(file('unit.json')));
assert.equal(proof, read(file('Claims.lean')));
const selected = {roots:receipt.names, exports:names.map((name, i) => ({name, function:i})),
  boundary:'checked_rust_scalars', source_artifacts:{module_name:'Named',
    llbc:read(file('Named.llbc')), lean_module:read(file('Named.lean'))}};
process.env.LEAN_PATH = dir;
const f = functionalFixture({root, bundle, stage, out, lean:'lean'});
const kernel = (key, path) => f.invoke(key, 'lean', [...f.kernel, path]);
save(dest('unit.json'), JSON.stringify(data));
assert.deepEqual(verifyFactoryLedger(kernel('positive', save(dest('Claims.lean'), proof)), model), receipt.claims);
const manifest = save(dest('selection.json'), selected);
const ordinary = join(build, 'strict/scalar-unit-emit');
const js = dest('direct.mjs');
f.run('direct', ordinary, ['aeneas', file('unit.json'), manifest, js, '--host-bindings', policy, '--functional-callbacks']);
matchPair(js, join(inputs, 'candidate', id + '.mjs'));
const controls = checkTransfers({f, file:dest, data, selected, ordinary, policy, manifest});
assert.equal(controls, 16);
const changed = structuredClone(model);
changed.program.steps[0].action[1]++;
const forged = certificate(changed, header);
const bad = dest('wrong');
mkdirSync(bad);
save(join(bad, 'unit.json'), JSON.stringify(forged.data));
for (const [key, text, claim] of [['Forged', forged.proof, 'callee_eq0'], ['Stale', proof, 'json_matches']]) {
  const path = save(join(bad, key + '.lean'), text);
  const result = kernel(key, path);
  falseClaim(result, key, path, claim);
  assert.deepEqual([...result.stdout.matchAll(/^'FactoryWitness\.(\w+)' depends on axioms: \[([^\]]*sorryAx[^\]]*)\]/gm)].map(m=>m[1]), [claim]);
  if (key === 'Forged') assert.match(result.stdout, /^'FactoryWitness\.json_matches' depends on axioms: \[[^\]]+\]$/m);
}
Object.assign(f.receipt, {complete:true, source:hash(file('report.json')), controls});
f.save();
console.log('Exact callback bytes, 16 role controls, coherent wrong handler and stale bytes checked');
