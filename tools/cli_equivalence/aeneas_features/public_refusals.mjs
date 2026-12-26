import { llbcDecls } from '../../llbc.mjs';
// Verify public refusal before invoking a worker. The original executable
// and both reports are oracles for the tests only, never compiler inputs.
import assert from 'node:assert/strict';
import {createHash} from 'node:crypto';
import {mkdirSync} from 'node:fs';
import {join, resolve} from 'node:path';
import {artifacts, hash, load, pair, read, refusal, root, run, save, success} from '../../cli_parity/checks.mjs';

assert.equal(process.argv.length, 6, 'expected PACKAGE CLI_WORK NEW_DIRECTORY CHARON');
const [pkg, work, out, charon] = process.argv.slice(2).map(p => resolve(p));
const legacy = join(work, 'target-reference/debug/llbc-emit-js');
const exe = join(pkg, 'aeneas-emit-js');
const prior = load(join(work, 'equivalence/report.json'));
const reviewed = load(join(work, 'reviewed/report.json'));
assert.equal(prior.reference, '3769bd9cf01e5d05ab036a0cef144ded7c1ea92b');
assert.equal(hash(legacy), prior.legacy);
assert.equal(hash(exe), load(join(pkg, 'package.json')).sha256);
const digest = rows => createHash('sha256').update(JSON.stringify(rows)).digest('hex');
const names = Object.keys(reviewed.refused).sort();
assert.equal(names.length, 45);
// The two byte-switch programs are positive in current LLBC. The old
// command silently omitted a requested export in 'partial'.
assert.deepEqual(Object.keys(reviewed.currentBytes).sort(), ['switch-host', 'switch-wasm32']);
assert.deepEqual(names, [...prior.refusals.filter(id => !id.startsWith('switch-')), 'partial'].sort());
// The shared decoder includes Assert and reports dedicated dyn Trait and enum diagnostics.
assert.equal(digest(Object.entries(reviewed.refused).sort()),
  'edf06db2e6f2ec9f5a28ce523aafb3285b37c9b369d9563d5c404e958aa4cc6e');
const inventory = digest(names.map(id => {
  const row = prior.cases[id];
  return [id, row.bindings, row.reference.refused ?? row.reference.artifacts, row.reference.argv.slice(3)];
}));
// The archived reader now names Charon 0.1.343 in the wrong-version
// diagnostic. That single substitution accounts for the new fingerprint.
assert.equal(inventory, '97939f92db497d85ef32d7a3978d00e006a4e411fbf54c022b737ee840f51268');
const expected = {
  ...reviewed.refused,
  nested: 'record returns require unhosted owned collections',
  'unsigned-host': 'expected a scalar public signature',
  'unsigned-wasm32': 'expected a scalar public signature',
  'invalid-default': 'usage: aeneas-emit-js INPUT.llbc OUTPUT.mjs BINDINGS.json',
  'unit-argument': 'public unit parameters are unsupported',
  generic_export: 'expected one safe public Rust definition for identity',
  narrow_enum: 'only local fieldless #[repr(u32)] enums are supported',
  unsupported_match: 'expected a scalar public signature',
  try_from_error: 'TryFrom requires u32, an explicit numeric enum and unit error',
};
for (let i = 4; i <= 7; ++i) expected['todo_json_fixture-' + i] = 'add-only requires a complete unhosted module';
assert.deepEqual(Object.keys(expected).sort(), names);
function expand(p) {
  assert.match(p, /^(repo|run)\//);
  return resolve(p.startsWith('repo/') ? root : work, p.slice(p.indexOf('/') + 1));
}
mkdirSync(out);
const native = join(out, 'native-drop');
const original = join(root, 'tools/owned_drop.rs');
assert.equal(hash(original), '309c1addd0ab0dd873c2455485e658e96286c1ece4888e31d7da49dad1741a2a');
const drop = expand(prior.cases.owned_drop.reference.argv[0]);
assert.equal(load(drop).translated.files[0].contents, read(original));
success(run('rustc', ['--edition=2024', '-Dwarnings', '-C', 'overflow-checks=on',
  join(import.meta.dirname, 'native_drop.rs'), '-o', native]), 'native Drop build');
const observation = success(run(native, []), 'native Drop behavior');
assert.equal(observation, 'inactive returned, active panicked on drop\n');
// A real caller, under all three printing profiles, and hosted metadata
// controls. Editing one of the two nominal indicators must not bypass
// the hosted refusal. Positive hosted inputs keep their own proof suites.
const indirect = join(out, 'indirect.llbc');
success(run(charon, ['rustc', '--preset=aeneas', '--sysroot=default', '--no-dedup-serialized-ast',
  '--dest-file=' + indirect, '--', '--crate-type=lib', '--edition=2024', '--out-dir=' + out,
  '-C', 'overflow-checks=on', join(import.meta.dirname, 'indirect_drop.rs')]), 'indirect Drop extraction');
const controls = {};
function challenge(name, input, config, reason) {
  const dest = join(out, name + '.mjs'), evidence = join(out, name + '-proof');
  const result = run(exe, [input, dest, config], {PATH: '', VETCH_AENEAS_EVIDENCE: evidence});
  refusal(result, name, 'Aeneas emission failed: ' + reason, [...pair(dest), evidence]);
  controls[name] = {input: hash(input), bindings: hash(config), reason};
}
for (const [id, flags] of Object.entries({
  ordinary: {}, readable: {readable_locals: true}, compact: {readable_locals: true, compact_locals: true},
})) {
  const config = save(join(out, id + '.json'), {export_only: ['conditional'], ...flags});
  challenge(id, indirect, config, 'scalar Core refuses statement/effect');
}
for (const field of ['name', 'lang_item']) {
  const source = load(join(work, 'inputs/host.llbc'));
  const trait = llbcDecls(load(drop).translated.trait_decls).find(t => t?.item_meta.lang_item === 'Drop');
  trait.def_id = source.translated.trait_decls.length;
  if (field === 'name') trait.item_meta.name.Untagged.elem.Ident[0] = 'Other';
  else trait.item_meta.lang_item = null;
  source.translated.trait_decls.push({Ok: trait});
  challenge(field, save(join(out, field + '.llbc'), source), join(root, 'bindings.json'),
    'unsupported hosted destructor');
}
const cases = {};
for (const id of names) {
  const row = prior.cases[id], [src,, config, ...extra] = row.reference.argv;
  const input = expand(src), bindings = expand(config);
  assert.equal(hash(input), row.input);
  assert.equal(hash(bindings), row.bindings);
  assert.deepEqual(extra, id === 'invalid-default' ? ['--wire-views'] : []);
  const dir = join(out, id);
  mkdirSync(dir);
  const base = join(dir, 'reference.mjs'), dest = join(dir, 'candidate.mjs'), evidence = join(dir, 'proof');
  const before = run(legacy, [input, base, bindings, ...extra], {PATH: ''});
  if (id === 'partial') {
    assert.equal(success(before, id), '');
    assert.deepEqual(artifacts(base), row.reference.artifacts);
  } else {
    refusal(before, id, 'LLBC emission failed: ' + row.reference.refused, pair(base));
  }
  const result = run(exe, [input, dest, bindings, ...extra], {PATH: '', VETCH_AENEAS_EVIDENCE: evidence});
  refusal(result, id, 'Aeneas emission failed: ' + expected[id], [...pair(dest), evidence]);
  assert.equal(hash(input), row.input);
  assert.equal(hash(bindings), row.bindings);
  cases[id] = {input: row.input, bindings: row.bindings, reason: expected[id]};
}
save(join(out, 'report.json'), {command: hash(exe), legacy: hash(legacy), inventory,
  reference: prior.reference, native: hash(native), observation, charon: hash(charon), controls, cases});
console.log('44 frozen refusals, missing selection and native Drop checked');
