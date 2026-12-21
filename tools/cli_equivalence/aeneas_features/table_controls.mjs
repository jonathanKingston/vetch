import assert from 'node:assert/strict';
import {copyFileSync, mkdirSync, readdirSync} from 'node:fs';
import {join, resolve} from 'node:path';
import {functionalFixture} from '../../aeneas_functional_fixture.mjs';
import {checkProductClaim} from '../../aeneas_product_claim.mjs';
import {absent, hash, load, matchPair, moduleAt, pair, refusal, root, save} from '../../cli_parity/checks.mjs';

assert.equal(process.argv.length, 6, 'expected BUNDLE CLEAN_BUILD TABLE_RUN NEW_DIRECTORY');
const [bundle, build, work, out] = process.argv.slice(2).map(p => resolve(p));
const stage = join(build, 'stage');
const emitter = join(build, 'target/debug/scalar-unit-emit');
const path = join(work, 'tables.json');
const report = load(path);
assert.equal(hash(emitter), report.identities.compiler);
assert.equal(hash(join(stage, 'ExportAeneasScalar.olean')), report.identities.exporter);
assert.equal(hash(join(bundle, 'aeneas')), report.identities.translator);
let guards = 0;
for (const [id, row] of Object.entries(report.cases)) {
  const [group, slug, mode] = id.split('/');
  const dir = join(work, group + '-' + slug);
  const proof = join(dir, 'proof');
  const receipt = join(dir, 'evidence.json');
  assert.equal(hash(receipt), report.receipts[group + '/' + slug]);
  const e = load(receipt);
  assert.equal(e.input, row.input);
  assert.equal(e.checked, 1);
  assert.deepEqual(e.commands.filter(c => c.tag === 'certificate').map(c =>
    [c.status, c.signal, c.error]), [[0, null, undefined]]);
  for (const [name, field] of [['Artifact.lean', 'proof'], ['unit.json', 'document'],
    ['selection.json', 'selection'], ['Probe.llbc', 'input'], ['Probe.lean', 'source']])
    assert.equal(hash(join(proof, name)), e[field]);
  const js = join(dir, mode + '-candidate.mjs');
  const legacy = join(dir, mode + '-oracle.mjs');
  matchPair(js, join(proof, 'out.mjs'));
  matchPair(js, join(proof, 'repeat.mjs'));
  for (const [file, expected] of [[js, row.candidate], [legacy, row.reference]])
    assert.deepEqual(pair(file).map(hash), [expected.js, expected.ts]);
  if (slug !== 'table_offset') continue;
  for (const invalid of [-1, 1.25, NaN, 0x100000000, 1n, '1']) {
    for (const file of [legacy, js]) {
      const api = await moduleAt(file);
      assert.throws(() => api.table_offset(invalid), {name: 'RangeError', message: 'Expected a Rust u32'});
    }
    guards++;
  }
}
assert.equal(guards, 24);
const src = join(work, 'audit-table_offset/proof');
mkdirSync(out);
const file = name => join(out, name);
for (const name of readdirSync(src).filter(n => /^Probe\.(olean|ir)(\.|$)/.test(n)))
  copyFileSync(join(src, name), file(name));
copyFileSync(join(src, 'Artifact.lean'), file('unit.lean'));
copyFileSync(join(src, 'unit.json'), file('unit.json'));
const f = functionalFixture({root, stage, bundle, out, lean: 'lean'});
for (const [name, edit, reason] of [
  ['width', (u, s) => { u.source_target.pointer_bytes = 4; },
    'Aeneas pointer admission requires explicit matching 64-bit source and Lean widths'],
  ['rust', (u, s) => { s.source_artifacts.llbc += ' '; }, 'Aeneas source artifact byte binding mismatch'],
  ['lean', (u, s) => { s.source_artifacts.lean_module += ' '; }, 'Aeneas source artifact byte binding mismatch']
]) {
  const doc = load(file('unit.json')), spec = load(join(src, 'selection.json'));
  const js = file(name + '.mjs');
  edit(doc, spec);
  absent(pair(js));
  const result = f.invoke(name, emitter, ['aeneas', save(file(name + '.json'), doc),
    save(file(name + '-selection.json'), spec), js]);
  refusal(result, name, 'scalar unit refused: ' + reason, pair(js));
}
checkProductClaim(f, file, 1, 'checked offset', 0, fn => {
  assert.deepEqual(fn.body[2], ['add', ['param', 0], ['literal', 1]]);
  fn.body[2][2][1] = 2;
}, ['.literal ⟨1,', '.literal ⟨2,', '["literal",1]', '["literal",2]']);
Object.assign(f.receipt, {comparison: hash(path), guards, rejected: ['source_eq0', 'json_matches'], complete: true});
f.save();
