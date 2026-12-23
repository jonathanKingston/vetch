// The positional wasm32 command must bind *both* source widths. Check
// direct lowering on the very same unit and reject a coherent body edit.
import assert from 'node:assert/strict';
import {createHash} from 'node:crypto';
import {mkdirSync} from 'node:fs';
import {join, resolve} from 'node:path';
import {functionalFixture} from '../../aeneas_functional_fixture.mjs';
import {requireClosedCompletion} from '../../aeneas_completion.mjs';
import {falseClaim, mutateProgramCertificate, withoutSourceProofs} from '../../aeneas_certificate.mjs';
import {profileCases} from '../../aeneas_scanner_controls.mjs';
import {requireLeanRejection} from '../../lean_rejection.mjs';
import {absent, hash, load, matchPair, pair, read, root, save} from '../../cli_parity/checks.mjs';

assert.equal(process.argv.length, 7, 'expected BUNDLE STAGE BUILD OBSERVER_COMMANDS NEW_DIRECTORY');
const [bundle, stage, build, inputs, out] = process.argv.slice(2).map(p => resolve(p));
const id = 'bridge-wasm32', dir = join(inputs, 'evidence', id + '-first');
const file = name => join(dir, name);
const receipt = load(file('report.json')), report = load(join(inputs, 'report.json'));
assert(report.complete && receipt.complete);
assert.equal(hash(file('report.json')), report.cases[id].evidence.proof);
assert.equal(receipt.policy, 'fixed32');
assert.deepEqual(receipt.names, ['AuditSource.bridge']);
assert.equal(hash(join(stage, 'ExportAeneasScalar.olean')), receipt.identity.exporter);
assert.equal(hash(join(bundle, 'aeneas')), receipt.identity.translator);
assert.equal(hash(file('Probe.llbc')), report.cases[id].input);
for (const [key, name] of Object.entries({document: 'unit.json', source: 'Probe.lean',
  module: 'Probe.olean', certificate: 'Claims.lean'})) assert.equal(hash(file(name)), receipt.hashes[key]);

mkdirSync(out);
process.env.LEAN_PATH = dir;
const f = functionalFixture({root, stage, bundle, out, lean: 'lean'});
const exe = join(build, 'strict/scalar-unit-emit'), flag = '--fixed-decisions32';
const ordinary = join(out, 'direct.mjs'), input = file('unit.json');
const manifest = {roots: receipt.names, boundary: 'checked_rust_scalars',
  exports: [{name: 'bridge', function: 0}],
  source_artifacts: {module_name: 'Probe', llbc: read(file('Probe.llbc')), lean_module: read(file('Probe.lean'))}};
const selection = save(join(out, 'selection.json'), manifest);
f.run('direct', exe, ['aeneas', input, selection, ordinary, flag]);
matchPair(ordinary, join(inputs, 'candidate', id + '.mjs'));
const unit = load(input);
const touched = [];
function reject(name, why, edit, flags = [flag]) {
  const here = join(out, name);
  mkdirSync(here);
  const d = structuredClone(unit), m = structuredClone(manifest);
  if (edit) {
    edit(d, m);
    assert.notDeepEqual([d, m], [unit, manifest]);
  } else assert.notDeepEqual(flags, [flag]);
  const js = join(here, 'refused.mjs');
  const args = ['aeneas', save(join(here, 'unit.json'), d), save(join(here, 'manifest.json'), m), js, ...flags];
  absent(pair(js));
  const r = f.invoke('refuse-' + name, exe, args);
  const prefix = 'scalar unit refused: ' + why;
  requireLeanRejection(r, name + '\n' + r.stderr, prefix);
  assert.equal(r.stdout, '');
  assert(r.stderr.startsWith(prefix));
  absent(pair(js));
  touched.push(name);
}
const change = fn => (d, m) => {
  const source = JSON.parse(m.source_artifacts.llbc);
  fn(source.translated.target_information[0]);
  const text = JSON.stringify(source);
  m.source_artifacts.llbc = text;
  d.source_target.llbc_bytes = Buffer.byteLength(text);
  d.source_target.llbc_sha256 = createHash('sha256').update(text).digest('hex');
};
for (const {name, diagnostic, mutate} of profileCases()) {
  let why = diagnostic, edit = mutate;
  if (name === 'null-header') why = 'pointer-aware Aeneas requires source_target';
  if (name === 'rust32-on-lean64') edit = d => { d.source_target.pointer_bytes = 8; };
  if (name === 'source-target32') edit = change(t => { t.value.target_pointer_size = 8; });
  if (why.startsWith('Aeneas pointer admission requires')) why = 'bounded byte slices require a 32-bit source and 64-bit Lean';
  reject(name, why, edit);
}
const invalid = 'expected unhosted fixed-width scalar decisions';
reject('arch', 'fixed decisions require a wasm32 target', change(t => { t.value.arch = 'AArch64'; }));
reject('boundary', invalid, (_, m) => { m.boundary = 'checked_rust_text'; });
reject('unordered', invalid, (_, m) => { m.exports[0].function = 1; });
reject('ordinary', 'unused Aeneas source_target/source_artifacts', null, []);
reject('slice', 'expected bounded byte-slice functions', null, ['--bounded-byte-slices32']);
reject('arithmetic', invalid, d => { d.functions[0].body = ['add', ['param', 0], ['literal', 1]]; });
assert.equal(touched.length, 27);

const cert = read(file('Claims.lean'));
const original = f.invoke('original', 'lean', [...f.kernel.filter(x => !x.startsWith('--root=')),
  '--root=' + dir, file('Claims.lean')], undefined, dir);
requireClosedCompletion(original, cert, id, 1);
const before = '["ret",["param",0]]', after = '["ret",["literal",7]]';
const doc = read(input);
assert.equal(doc.split(before).length, 2);
save(join(out, 'unit.json'), doc.replace(before, after));
const edit = mutateProgramCertificate(cert, 0, '(.ret (.param 0))', '(.ret (.literal ⟨7, by decide⟩))', before, after);
const kernel = (label, code) => {
  const path = save(join(out, label + '.lean'), code);
  return [f.invoke(label, 'lean', [...f.kernel, path]), path];
};
const stripped = withoutSourceProofs(edit);
requireClosedCompletion(kernel('Coherent', stripped)[0], stripped, 'edited fixed decision', 1, 'callee-only');
for (const [name, code, claim] of [['Stale', cert, 'json_matches'], ['Forged', edit, 'source_eq0']]) {
  const [r, path] = kernel(name, code);
  falseClaim(r, name, path, claim);
}
Object.assign(f.receipt, {complete: true, command: hash(file('report.json')), emitter: hash(exe),
  module: hash(ordinary), refused: touched});
f.save();
console.log(touched.length, 'fixed decision controls, coherent edit, stale bytes and wrong branch checked');
