import { llbcDecls } from './llbc.mjs';
import assert from 'node:assert/strict';
import {copyFileSync, mkdirSync, renameSync} from 'node:fs';
import {createHash} from 'node:crypto';
import {join, resolve} from 'node:path';
import {bindFrontRemoval} from './aeneas_front_removal.mjs';
import {requireClosedCompletion} from './aeneas_completion.mjs';
import {target64} from './aeneas_target64_fixture.mjs';
import {functionalFixture} from './aeneas_functional_fixture.mjs';
import {absent, hash, load, matchPair, moduleAt, pair, read, refusal, root, save} from './cli_parity/checks.mjs';
import {checkProductClaim} from './aeneas_product_claim.mjs';
import {check, lateInvalid, names} from './aeneas_vector_module_cases.mjs';

assert.equal(process.argv.length, 6);
const [stage, bundle, bin, out] = process.argv.slice(2).map(v => resolve(v));
const file = name => join(out, name);
mkdirSync(out);
const f = functionalFixture({root, stage, bundle, out, lean: 'lean', integrated: true});
const matches = read(join(root, 'tools/cli_equivalence/inventory/modules.jsonl')).trim()
  .split('\n').map(line => JSON.parse(line)).filter(row => row.name === 'all_words');
assert.equal(matches.length, 1);
assert(matches[0].cases.some(row => row.length === 1 && row[0] === 'all'));
const rust = save(file('example.rs'), matches[0].rust);
f.receipt.extraction = f.extract('Probe', 'AuditSource', rust, false, 'example');
// Preserve the pristine source and only link the pinned stdlib removal model.
// All six certificates must use this same linked module and Charon input.
for (const suffix of ['.lean', '.olean']) renameSync(file('Probe' + suffix), file('Pristine' + suffix));
const linked = save(file('Probe.lean'), bindFrontRemoval(read(file('Pristine.lean'))));
f.run('link', 'lean', [...f.kernel, '-o', file('Probe.olean'), linked]);
const {artifacts, header, llbc, flags} = target64(f, file, 'Probe');
const roots = names.map(n => 'AuditSource.' + n);
const groups = [
  ['read', [0, 1, 2, 6], 'live_aeneas_index', '--live-vector-reads'],
  ['nested', [7], 'live_aeneas_index', '--live-vector-reads'],
  ['update', [4, 5], 'live_aeneas_update', '--live-vector-updates'],
  ['take', [8], 'live_aeneas_remove_front', '--live-front-removal'],
  ['remove', [3], 'live_aeneas_remove_front', '--live-front-removal'],
  ['unit', [9], 'private_aeneas_result', '--borrowed-text', '--vector-append', '--private-product-results'],
];
const parts = [];
for (const [id, slots, role, ...modes] of groups) {
  const selected = slots.map(i => roots[i]);
  f.run(id + '-export', 'lean', f.exportArgs('Probe', selected, id, [...flags, ...modes]));
  const document = read(file(id + '.json')), claim = JSON.parse(document);
  assert.deepEqual(Object.keys(claim), [role]);
  assert.deepEqual(claim[role].source_target, header);
  assert.deepEqual(claim[role].functions.map(fn => fn.name), selected);
  if (id === 'unit') {
    checkProductClaim(f, file, 1, 'ordered word constructor', 0, fn => {
      assert.deepEqual(fn.body[3][3], ['param', 1]);
      fn.body[3][3][1] = 0;
    }, ['(.param 1)', '(.param 0)', '["param",1]', '["param",0]'], role);
  } else {
    const cert = file(id + '.lean'), proof = read(cert);
    if (id === 'update') assert.match(proof, /^theorem source_eq1 .*\(capacity : p0.val.length \+ 1 ≤ 4294967295\)/m);
    requireClosedCompletion(f.invoke(id + '-kernel', 'lean', [...f.kernel, cert]), proof, id, slots.length);
  }
  parts.push({slots, document});
}
const doc = save(file('sections.json'), parts);
const selection = {roots, exports: names.map((name, i) => ({name, function: i})),
  boundary: 'checked_rust_scalars', source_artifacts: artifacts};
const manifest = save(file('selection.json'), selection);
const emit = join(bin, 'scalar-unit-emit'), js = file('aeneas.mjs');
const mode = '--vector-module';
for (const dest of [js, file('repeat.mjs')]) {
  absent(pair(dest));
  f.run('emit-' + dest.split('/').at(-1), emit, ['aeneas', doc, manifest, dest, mode]);
}
matchPair(js, file('repeat.mjs'));

const partition = 'expected a closed partition of named Aeneas vector roots';
const removal = 'expected a checked vector front removal';
const update = 'expected closed live vector transfers or push chains';
const fresh = 'expected a fresh word vector with the original parameter order';
const stale = 'Aeneas source artifact byte binding mismatch';
function alter(i, edit) {
  return parts => {
    const fragment = JSON.parse(parts[i].document);
    edit(Object.values(fragment)[0]);
    parts[i].document = JSON.stringify(fragment);
  };
}
// Refresh every byte binding after changing the Charon input. A stale
// digest must not be what prevents a different Copy or argument order.
function changeCopy(edit) {
  return (sections, manifest) => {
    const data = JSON.parse(manifest.source_artifacts.llbc);
    const source = llbcDecls(data.translated.fun_decls).filter(fn => fn?.item_meta.name.Untagged.elem.Ident?.[0] === 'source');
    assert.equal(source.length, 1);
    const copies = source[0].body.Structured.body.statements
      .map(s => s.kind.Assign?.[1].Use?.[0].Copy).filter(Boolean);
    assert.deepEqual(copies.map(c => c[0].kind.Local), [1, 2]);
    edit(copies);
    const text = JSON.stringify(data);
    manifest.source_artifacts.llbc = text;
    const digest = createHash('sha256').update(text).digest('hex');
    for (const [i] of sections.entries()) {
      alter(i, d => {
        d.source_target.llbc_sha256 = digest;
        d.source_target.llbc_bytes = Buffer.byteLength(text);
      })(sections);
    }
  };
}
const controls = [
  ['reordered-rust', changeCopy(([a, b]) => {
    [a[0].kind.Local, b[0].kind.Local] = [b[0].kind.Local, a[0].kind.Local];
  }), fresh],
  ['forged-copy', changeCopy(([, b]) => { b[1].Untagged.kind.TraitImpl.id = 99999; }),
    'expected a private fresh Vec with ordered scalar appends'],
  ['missing', sections => { sections.pop(); }, partition],
  ['duplicate', sections => { sections[4].slots[0] = 8; }, partition],
  ['unknown', sections => { sections[0].slots[0] = 10; }, partition],
  ['empty', sections => { sections[1].slots = []; }, partition],
  ['reordered', sections => { sections[0].slots.reverse(); }, 'expected a closed live vector read with a checked u32 selector'],
  ['swapped', sections => {
    [sections[3].document, sections[4].document] = [sections[4].document, sections[3].document];
  }, removal],
  ['unrecognized-role', sections => { sections[0].document = sections[0].document.replace('live_aeneas_index', 'live_aeneas_update'); }, update],
  ['unwrapped', sections => {
    sections[5].document = JSON.stringify(JSON.parse(sections[5].document).private_aeneas_result);
  }, partition],
  ['wrong-selector', alter(0, d => { d.functions[2].body[3][2][1] = 1; }), 'Aeneas vector read disagrees with its Rust declaration'],
  ['wrong-leaf', alter(1, d => { d.functions[0].body[3][3][2][1] = 1; }), 'Aeneas nested read disagrees with the Rust row, leaf or selectors'],
  ['changed-append', alter(2, d => { d.functions[1].body[3][1] = 0; }), update],
  ['changed-take', alter(3, d => { d.functions[0].body[3][1][2] = 1; }), removal],
  ['changed-drop', alter(4, d => { d.functions[0].body[3][1] = 1; }), removal],
  ['wrong-parameter', alter(5, d => { d.functions[0].body[3][3][1] = 0; }), fresh],
  ['renamed', (_, s) => { s.exports[0].name = 'other'; }, partition],
  ['wrong-export', (_, s) => { s.exports[2].function = 4; }, partition],
  ['wrong-boundary', (_, s) => { s.boundary = 'checked_rust_options'; }, partition],
  ['missing-authority', (_, s) => { delete s.source_artifacts; }, partition],
  ['wrong-llbc', (_, s) => { s.source_artifacts.llbc += ' '; }, stale],
  ['wrong-linked-module', (_, s) => { s.source_artifacts.lean_module += ' '; }, stale],
  ...parts.map((_, i) => ['mixed-source-' + i,
    alter(i, d => { d.source_target.lean_sha256 = '0'.repeat(64); }), stale]),
];
for (const [name, change, message] of controls) {
  const sections = structuredClone(parts), s = structuredClone(selection), dest = file(name + '.mjs');
  change(sections, s);
  absent(pair(dest));
  const result = f.invoke(name, emit, ['aeneas', save(file(name + '.json'), sections),
    save(file(name + '-spec.json'), s), dest, mode]);
  refusal(result, name, 'scalar unit refused: ' + message, pair(dest));
}
const bindings = save(file('bindings.json'), {owned_collections: true});
const legacy = file('legacy.mjs');
f.run('legacy', join(bin, 'llbc-emit-js'), [llbc, legacy, bindings]);
const native = file('native');
copyFileSync(join(root, 'tools/aeneas_vector_module_native.rs'), file('native.rs'));
f.run('rustc', 'rustc', ['--edition=2024', '-C', 'overflow-checks=on',
  file('native.rs'), '-o', native]);
const results = f.run('rows', native, []);
const api = await moduleAt(js), reference = await moduleAt(legacy);
f.receipt.result = check(api, results);
assert.deepEqual(check(reference, results), f.receipt.result);
lateInvalid(api, false);
lateInvalid(reference, true);
f.receipt.stricterLateRefusals = 3;
f.receipt.refusals = controls.length;
f.receipt.hashes = Object.fromEntries([...groups.flatMap(([id]) => [id + '.json', id + '.lean']),
  'example.rs', 'Probe.llbc', 'Probe.lean', 'Pristine.lean', 'sections.json',
  'aeneas.mjs', 'aeneas.d.mts', 'legacy.mjs', 'legacy.d.mts', 'bindings.json', 'rows.stdout',
  'selection.json'].map(name => [name, hash(file(name))]));
f.receipt.complete = true;
f.save();
console.log('Aeneas word vector module', f.receipt.result, f.receipt.refusals, 'refusals');
