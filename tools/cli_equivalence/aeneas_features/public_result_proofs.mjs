// Replay both roles from the public command. The combined reader must
// consume those exact files in the original export order.
import assert from 'node:assert/strict';
import {mkdirSync} from 'node:fs';
import {join, resolve} from 'node:path';
import {falseClaim, mutateProgramCertificate, withoutSourceProofs} from '../../aeneas_certificate.mjs';
import {requireClosedCompletion} from '../../aeneas_completion.mjs';
import {functionalFixture} from '../../aeneas_functional_fixture.mjs';
import {absent, hash, load, matchPair, pair, read, refusal, root, save} from '../../cli_parity/checks.mjs';

assert.equal(process.argv.length, 7);
const [bundle, stage, build, inputs, out] = process.argv.slice(2).map(p => resolve(p));
mkdirSync(out);
const dir = join(inputs, 'evidence/result_try-first'), file = name => join(dir, name);
const receipt = load(file('report.json'));
assert(receipt.complete);
assert.equal(hash(file('report.json')), load(join(inputs, 'report.json')).cases.result_try.evidence.proof);
assert.equal(hash(join(stage, 'ExportAeneasScalar.olean')), receipt.identity.exporter);
assert.equal(hash(file('Probe.olean')), receipt.hashes.module);
assert.equal(hash(file('unit.json')), receipt.hashes.document);
const grouped = load(file('unit.json'));
const manifest = {roots: receipt.names,
  exports: receipt.names.map((n, functionId) => ({name: n.slice('AuditSource.'.length), function: functionId})),
  boundary: 'checked_rust_scalars', source_artifacts: {module_name: 'Probe',
    llbc: read(file('Probe.llbc')), lean_module: read(file('Probe.lean'))}};
process.env.LEAN_PATH = dir;
const f = functionalFixture({root, bundle, stage, out, lean: 'lean'});
const emit = join(build, 'strict/scalar-unit-emit');
const js = join(out, 'direct.mjs');
f.run('direct', emit, ['aeneas', file('unit.json'), save(join(out, 'selection.json'), manifest), js, '--result-module']);
matchPair(js, join(inputs, 'candidate/result_try.mjs'));
const order = 'expected ordered Result groups from one public source';
const stale = 'Aeneas source artifact byte binding mismatch';
const controls = [
  ['order', order, g => g.tagged_indices.reverse()],
  ['overlap', order, g => { g.tagged_indices[1] = g.tagged_indices[0]; }],
  ['cross', 'missing functional root/callee', g => { g.tagged_indices = [0, 3, 5]; }],
  ['extra-role', order, g => { g.fallback = g.scalar; }],
  ['alias', order, (_, m) => { m.exports[0].name = 'newName'; }],
  ['llbc', stale, (_, m) => { m.source_artifacts.llbc += ' '; }],
  ['lean', stale, (_, m) => { m.source_artifacts.lean_module += ' '; }],
  ['binding', stale, g => { g.scalar = g.scalar.replace(receipt.identity.input, '0'.repeat(64)); }],
];
for (const [name, why, edit] of controls) {
  const target = join(out, name + '.mjs');
  const copy = structuredClone(grouped), spec = structuredClone(manifest);
  edit(copy, spec);
  assert.notDeepEqual([copy, spec], [grouped, manifest]);
  absent(pair(target));
  const args = ['aeneas', save(join(out, name + '.json'), copy),
    save(join(out, name + '-selection.json'), spec), target, '--result-module'];
  refusal(f.invoke(name, emit, args), name, 'scalar unit refused: ' + why, pair(target));
}
const kernel = (label, path) => f.invoke(label, 'lean', [...f.kernel, path]);
for (const [stem, count] of [['tagged', 5], ['scalar', 6]]) {
  assert.equal(grouped[stem], read(file(stem + '.json')));
  const text = read(file(stem + '.lean'));
  const original = f.invoke(stem, 'lean', [...f.kernel.filter(x => !x.startsWith('--root=')),
    '--root=' + dir, file(stem + '.lean')], undefined, dir);
  requireClosedCompletion(original, text, stem, count);
  const bad = join(out, stem + '-stale');
  mkdirSync(bad);
  const corrupt = grouped[stem].replace(receipt.identity.input, '0'.repeat(64));
  assert.notEqual(corrupt, grouped[stem]);
  save(join(bad, stem + '.json'), corrupt);
  const path = save(join(bad, 'Stale.lean'), text);
  falseClaim(kernel(stem + '-stale', path), stem, path, 'json_matches');
}
for (const [label, index, before, after] of [['limit', 1, 100, 101], ['error', 2, 2, 7]]) {
  const dest = join(out, label);
  mkdirSync(dest);
  const from = '["literal",' + before + ']', to = '["literal",' + after + ']';
  assert.equal(grouped.tagged.split(from).length, 2);
  save(join(dest, 'tagged.json'), grouped.tagged.replace(from, to));
  const forged = mutateProgramCertificate(read(file('tagged.lean')), index,
    '.literal ⟨' + before + ', by decide⟩', '.literal ⟨' + after + ', by decide⟩', from, to);
  const coherent = withoutSourceProofs(forged);
  const ok = kernel(label + '-coherent', save(join(dest, 'Coherent.lean'), coherent));
  requireClosedCompletion(ok, coherent, label, 5, 'callee-only');
  const path = save(join(dest, 'Forged.lean'), forged);
  falseClaim(kernel(label + '-forged', path), label, path, 'source_eq' + index);
}
Object.assign(f.receipt, {complete: true, command: hash(file('report.json')), direct: hash(js),
  compiler: hash(emit), refused: controls.map(([name]) => name)});
f.save();
console.log('Both Result groups, eight reader refusals, two stale headers and two coherent forgeries checked');
