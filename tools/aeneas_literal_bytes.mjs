import assert from 'node:assert/strict';
import {mkdirSync} from 'node:fs';
import {join, resolve} from 'node:path';
import {legacyReference} from './aeneas_legacy_reference.mjs';
import {target64} from './aeneas_target64_fixture.mjs';
import {functionalFixture} from './aeneas_functional_fixture.mjs';
import {falseClaim, mutateProgramCertificate, withoutSourceProofs} from './aeneas_certificate.mjs';
import {requireClosedCompletion} from './aeneas_completion.mjs';
import {Contracts, absent, hash, load, matchPair, moduleAt, pair, read, refusal, root, save} from './cli_parity/checks.mjs';
import {check, names} from './aeneas_literal_bytes_cases.mjs';

assert.equal(process.argv.length, 7);
const [stage, bundle, bin, compact, out] = process.argv.slice(2).map(v => resolve(v));
const file = name => join(out, name);
mkdirSync(out);
const f = functionalFixture({root, stage, bundle, out, lean: 'lean', integrated: true});
f.receipt.extraction = f.extract('Bytes', 'ByteSource', join(root, 'tools/aeneas_literal_bytes.rs'));
const {artifacts, header, llbc, flags} = target64(f, file, 'Bytes');
const roots = names.map(name => 'ByteSource.' + name);
const omitted = f.invoke('unbound', 'lean', f.exportArgs('Bytes', roots, 'unbound', []));
f.refused(omitted, 'byte slice requires source target provenance', 'uncaught exception: ', file('unbound'), ['.json', '.lean']);
f.run('export', 'lean', f.exportArgs('Bytes', roots, 'unit', flags));
const doc = file('unit.json'), cert = file('unit.lean');
assert.deepEqual(load(doc).source_target, header);
const proof = read(cert);
const kernel = (label, path) => f.invoke(label, 'lean', [...f.kernel, path]);
requireClosedCompletion(kernel('positive', cert), proof, 'byte indices', roots.length);
// Change one subscript, then separately check coherent replacement bytes,
// false source equivalence and the original claim against stale bytes.
for (const [index, from, to, label] of [
  [0, 0, 1, 'byte'],
  [names.indexOf('table_const'), 1, 2, 'array'],
]) {
  const wrong = file('wrong-' + label);
  mkdirSync(wrong);
  const changed = load(doc);
  const body = changed.functions[index].body;
  const subscript = label === 'byte' ? body[2][2] : body[2];
  assert.deepEqual(subscript, ['cast', 'usize', ['literal', from]]);
  subscript[2][1] = to;
  save(join(wrong, 'unit.json'), JSON.stringify(changed));
  const forged = mutateProgramCertificate(proof, index, '.literal ⟨' + from + ',', '.literal ⟨' + to + ',',
    JSON.stringify(['literal', from]), JSON.stringify(['literal', to]));
  const onlyBytes = withoutSourceProofs(forged);
  requireClosedCompletion(kernel(label + '-coherent', save(join(wrong, 'Coherent.lean'), onlyBytes)),
    onlyBytes, 'coherent ' + label + ' index mutation', names.length, 'callee-only');
  for (const [kind, text, claim] of [['Forged', forged, 'source_eq' + index], ['Stale', proof, 'json_matches']]) {
    const path = save(join(wrong, kind + '.lean'), text);
    falseClaim(kernel(label + kind, path), label + kind, path, claim);
  }
}
const selection = {roots, exports: names.map((name, i) => ({name, function: i})),
  boundary: 'checked_rust_scalars', source_artifacts: artifacts};
const manifest = save(file('selection.json'), selection);
const emit = join(bin, 'scalar-unit-emit'), js = file('aeneas.mjs');
for (const dest of [js, file('repeat.mjs')]) {
  absent(pair(dest));
  f.run('emit-' + dest.split('/').at(-1), emit, ['aeneas', doc, manifest, dest]);
}
matchPair(js, file('repeat.mjs'));
const optimized = file('compact.mjs');
for (const dest of [optimized, file('repeat-compact.mjs')]) {
  absent(pair(dest));
  f.run('compact-' + dest.split('/').at(-1), compact, ['aeneas', doc, manifest, dest]);
}
matchPair(optimized, file('repeat-compact.mjs'));
// Retain the original byte-only missing-authority check. In the larger
// unit the ordinary scalar reader encounters an unsupported array first.
const byteRoots = roots.slice(0, names.indexOf('table_const'));
assert.equal(byteRoots.length, 4);
f.run('bytes-only', 'lean', f.exportArgs('Bytes', byteRoots, 'slices', flags));
requireClosedCompletion(kernel('slices-positive', file('slices.lean')), read(file('slices.lean')),
  'byte-only indices', byteRoots.length);
const bare = save(file('bare.json'), {roots: byteRoots, exports: selection.exports.slice(0, byteRoots.length),
  boundary: selection.boundary});
const missing = file('missing.mjs');
absent(pair(missing));
refusal(f.invoke('missing', emit, ['aeneas', file('slices.json'), bare, missing]), 'missing',
  'scalar unit refused: pointer-aware Aeneas requires source_artifacts', pair(missing));
for (const [name, edit, message] of [
  ['width-mismatch', (u, _) => { u.source_target.pointer_bytes = 4; },
    'Aeneas pointer admission requires explicit matching 64-bit source and Lean widths'],
  ['unbound-array', (_, s) => { delete s.source_artifacts; }, 'unsupported Aeneas result/effect node'],
  ['stale-source-binding', (_, s) => { s.source_artifacts.lean_module += ' '; }, 'Aeneas source artifact byte binding mismatch'],
]) {
  const u = load(doc), s = load(manifest), failed = file(name + '.mjs');
  edit(u, s);
  absent(pair(failed));
  const result = f.invoke(name, emit, ['aeneas', save(file(name + '.json'), u),
    save(file(name + '-spec.json'), s), failed]);
  refusal(result, name, 'scalar unit refused: ' + message, pair(failed));
}
const bindings = save(file('bindings.json'), {owned_collections: true, export_only: names});
const legacy = file('legacy.mjs');
f.run('legacy', legacyReference(bin), [llbc, legacy, bindings]);
const native = file('native');
f.run('rustc', 'rustc', ['--edition=2024', '-C', 'overflow-checks=on',
  join(root, 'tools/aeneas_literal_bytes_native.rs'), '-o', native]);
const results = f.run('rows', native, []);
f.receipt.result = check(await moduleAt(legacy), results);
const types = new Contracts(out);
const expected = await types.surface(legacy, names);
for (const module of [js, optimized]) {
  assert.deepEqual(check(await moduleAt(module), results), f.receipt.result);
  types.compare(expected, await types.surface(module, names), Object.fromEntries(names.map(n => [n,n])));
}
types.check();
f.receipt.hashes = Object.fromEntries(['unit.json', 'unit.lean', 'slices.json', 'slices.lean', 'Bytes.llbc', 'Bytes.lean',
  'aeneas.mjs', 'aeneas.d.mts', 'compact.mjs', 'compact.d.mts', 'legacy.mjs', 'legacy.d.mts', 'bindings.json', 'rows.stdout']
  .map(name => [name, hash(file(name))]));
f.receipt.complete = true;
f.save();
console.log('Aeneas literal byte indices', f.receipt.result);
