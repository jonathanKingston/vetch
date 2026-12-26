// An unchanged two-root module from the original multi-export inventory.
import { llbcDecls } from './llbc.mjs';
import assert from 'node:assert/strict';
import {bindBorrowedText} from './aeneas_borrowed_text_externals.mjs';
import {replaceUnique} from './record_rejection_checks.mjs';
import {copyFileSync, mkdirSync, writeFileSync} from 'node:fs';
import {join, resolve} from 'node:path';
import {legacyReference} from './aeneas_legacy_reference.mjs';
import {target64} from './aeneas_target64_fixture.mjs';
import {functionalFixture} from './aeneas_functional_fixture.mjs';
import {falseClaim, mutateProgramCertificate, withoutSourceProofs} from './aeneas_certificate.mjs';
import {requireClosedCompletion} from './aeneas_completion.mjs';
import {absent, hash, load, matchPair, moduleAt, pair, read, refusal, root, save} from './cli_parity/checks.mjs';
import {check, expected, names} from './aeneas_mixed_text_reads_cases.mjs';

assert.equal(process.argv.length, 7);
const [stage, bundle, bin, out, runtime] = process.argv.slice(2).map(v => resolve(v));
const file = name => join(out, name);
mkdirSync(out);
const f = functionalFixture({root, stage, bundle, out, lean: 'lean', integrated: true});
const rust = join(root, 'tools/cli_equivalence/mixed_text_reads.rs');
assert.equal(hash(rust), '36b9be7c43f1b42b410b4b325f256f6dbc1510193656c2225b4b08c3f65e88c1');
f.receipt.extraction = f.extract('MixedViews', 'ViewSource', rust, false, 'example');
copyFileSync(file('MixedViews.lean'), file('Pristine.lean'));
const linked = bindBorrowedText(read(file('Pristine.lean')));
assert.equal(linked.split(':= AeneasBorrowedText.trim').length, 2);
assert.doesNotMatch(linked, /^axiom /m);
writeFileSync(file('MixedViews.lean'), linked);
f.run('linked', 'lean', [...f.kernel, '-o', file('MixedViews.olean'), file('MixedViews.lean')]);
const {artifacts, header, llbc, flags} = target64(f, file, 'MixedViews');
const roots = names.map(name => 'ViewSource.' + name);
const mode = '--mixed-text-reads';
const mixed = 'expected independent borrowed text and Boolean vector reads';
const order = 'expected ordered independent text and vector exports';
const source = 'Aeneas source artifact byte binding mismatch';
const args = (subset, stem) => f.exportArgs('MixedViews', subset, stem, [...flags, '--borrowed-text', mode]);
for (const [label, subset] of [['TextAlone', [roots[0]]], ['VectorAlone', [roots[1]]]]) {
  f.refused(f.invoke(label, 'lean', args(subset, label)), mixed, 'uncaught exception: ', file(label), ['.json', '.lean']);
}
f.run('export', 'lean', args(roots, 'unit'));
const doc = file('unit.json'), cert = file('unit.lean'), proof = read(cert);
const {mixed_aeneas_text_index: unit} = load(doc);
assert.deepEqual(unit.source_target, header);
assert.deepEqual(unit.functions.map(x => x.name), roots);
const kernel = (label, path) => f.invoke(label, 'lean', [...f.kernel, path]);
requireClosedCompletion(kernel('positive', cert), proof, 'mixed borrowed text and index claims', names.length);

// Change trim to identity or read the next row. A modified byte
// proof checks independently before testing the original equation.
for (const [index, label] of [[0, 'View'], [1, 'Index']]) {
  const wrong = file(label);
  mkdirSync(wrong);
  const changed = load(doc);
  const body = changed.mixed_aeneas_text_index.functions[index].body;
  let forged;
  if (index === 0) {
    body[0] = 'ret';
    const swapped = mutateProgramCertificate(proof, index, '.text .trim ', '.ret ', '"str_trim"', '"ret"');
    forged = replaceUnique(swapped, 'byte_node encode_text_bytes ', 'byte_node encode_ret_bytes ', 'view encoding');
  } else {
    body[3][2][1] = 1;
    forged = mutateProgramCertificate(proof, index, '(.literal ⟨0, by decide⟩)', '(.literal ⟨1, by decide⟩)',
      '["literal",0]', '["literal",1]');
  }
  save(join(wrong, 'unit.json'), JSON.stringify(changed));
  const coherent = withoutSourceProofs(forged);
  const bytes = save(join(wrong, 'Coherent.lean'), coherent);
  requireClosedCompletion(kernel('bytes-' + label, bytes), coherent, label, names.length, 'callee-only');
  for (const [key, text, claim] of [['Forged', forged, 'source_eq' + index], ['Stale', proof, 'json_matches']]) {
    const path = save(join(wrong, key + '.lean'), text);
    falseClaim(kernel(key + label, path), key + label, path, claim);
  }
}

const selection = {roots, exports: names.map((name, i) => ({name, function: i})),
  boundary: 'checked_rust_text', source_artifacts: artifacts};
const spec = save(file('selection.json'), selection);
const emit = join(bin, 'scalar-unit-emit'), js = file('aeneas.mjs');
for (const dest of [js, file('repeat.mjs')]) {
  absent(pair(dest));
  f.run('emit-' + dest.split('/').at(-1), emit, ['aeneas', doc, spec, dest, mode]);
}
matchPair(js, file('repeat.mjs'));
assert.doesNotMatch(read(js), /\bimport\b/);

function changeRust(name, change) {
  return (doc, s, label) => {
    const input = JSON.parse(s.source_artifacts.llbc);
    const items = llbcDecls(input.translated.fun_decls).filter(d =>
      d?.item_meta.is_local && d.item_meta.name.Untagged.elem.Ident[0] === name);
    assert.equal(items.length, 1);
    change(items[0]);
    const replacement = save(file(label + '.llbc'), input);
    s.source_artifacts.llbc = read(replacement);
    doc.source_target.llbc_sha256 = hash(replacement);
    doc.source_target.llbc_bytes = Buffer.byteLength(s.source_artifacts.llbc);
  };
}
const loan = change => changeRust('norm', d => {
  const input = d.signature.inputs[0].Untagged.Ref, result = d.signature.output.Untagged.Ref;
  assert.deepEqual(input, result);
  assert.equal(result[2], 'Shared');
  change(input, result);
});
for (const [name, edit, message, flag = mode] of [
  ['wrong-mode', (_, s) => { s.boundary = 'checked_rust_scalars'; }, 'expected independent vector reads and checked scalar offsets', '--mixed-vector-reads'],
  ['only-result-scope', (_, s) => { s.boundary = 'checked_rust_scalars'; },
    'expected independent Rust Result matches and indexed word reads', '--mixed-result-reads'],
  ['swapped-roots', (_, s) => s.roots.reverse(), mixed],
  ['wrong-owner', (d, s) => { d.functions[1].name = s.roots[1] = 'Other.bit'; },
    'expected a single top-level extraction namespace'],
  ['duplicate-slot', (_, s) => { s.exports[1].function = 0; }, order],
  ['duplicate-name', (_, s) => { s.exports[1].name = s.exports[0].name; }, order],
  ['omitted', (_, s) => s.exports.pop(), order],
  ['unbound', (_, s) => { delete s.source_artifacts; }, 'pointer-aware Aeneas requires source_artifacts'],
  ['stale-lean', (_, s) => { s.source_artifacts.lean_module += ' '; }, source],
  ['stale-llbc', (_, s) => { s.source_artifacts.llbc += ' '; }, source],
  ['bad-width', d => { d.source_target.pointer_bytes = 4; },
    'Aeneas pointer admission requires explicit matching 64-bit source and Lean widths'],
  ['wrong-shape', d => { d.functions[0].parameters[0] = 'string'; }, mixed],
  ['wrong-return', d => { d.functions[0].body[0] = 'ret'; },
    'Aeneas view disagrees with the original shared string return'],
  ['wrong-index', d => { d.functions[1].body[3][2][1] = 1; },
    'Aeneas vector read disagrees with its Rust declaration'],
  ['wrong-type', d => { d.functions[1].parameters[0].vector = 'u32'; }, mixed],
  ['mutable-result', loan((_, result) => { result[2] = 'Mut'; }), 'expected a shared str input and output'],
  ['mutable-input', loan(input => { input[2] = 'Mut'; }), 'expected a shared str input and output'],
  ['wrong-lifetime', loan((_, result) => { result[0] = 'Static'; }), 'expected an exact returned text view'],
  ['wrong-boundary', (_, s) => { s.boundary = 'checked_rust_options'; }, order],
  ['vector-only', (d, s) => {
    d.functions.shift(); s.roots.shift(); s.exports.shift(); s.exports[0].function = 0;
  }, mixed],
  ['text-only', (d, s) => { d.functions.pop(); s.roots.pop(); s.exports.pop(); }, mixed],
  ['hidden-vector', changeRust('bit', d => { d.item_meta.attr_info.public = false; }),
    'expected an unhosted word vector root'],
  ['unsafe-vector', changeRust('bit', d => { d.signature.is_unsafe = true; }),
    'expected a closed word vector receiver'],
]) {
  const d = load(doc), s = load(spec), rejected = file(name + '.mjs');
  edit(d.mixed_aeneas_text_index, s, name);
  absent(pair(rejected));
  const result = f.invoke(name, emit, ['aeneas', save(file(name + '.json'), JSON.stringify(d)),
    save(file(name + '-spec.json'), s), rejected, flag]);
  refusal(result, name, 'scalar unit refused: ' + message, pair(rejected));
}

const bindings = save(file('bindings.json'), {owned_collections: true});
copyFileSync(runtime, file('scalar.mjs'));
assert.equal(hash(runtime), hash(file('scalar.mjs')));
const legacy = file('legacy.mjs');
f.run('legacy', legacyReference(bin), [llbc, legacy, bindings]);
const native = file('native');
f.run('rustc', 'rustc', ['--edition=2024', '-C', 'overflow-checks=on',
  join(root, 'tools/cli_equivalence/mixed_text_reads_native.rs'), '-o', native]);
const rows = f.run('rows', native, []);
f.receipt.result = check(await moduleAt(js), rows);
assert.deepEqual(f.receipt.result, expected);
assert.deepEqual(check(await moduleAt(legacy), rows), expected);
f.receipt.hashes = Object.fromEntries(['unit.json', 'unit.lean', 'MixedViews.llbc', 'MixedViews.lean', 'Pristine.lean',
  'aeneas.mjs', 'aeneas.d.mts', 'legacy.mjs', 'legacy.d.mts', 'bindings.json', 'scalar.mjs', 'rows.stdout']
  .map(name => [name, hash(file(name))]));
f.receipt.complete = true;
f.save();
console.log('Aeneas independent text and vector reads', f.receipt.result);
