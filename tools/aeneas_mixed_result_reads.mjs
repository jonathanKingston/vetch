// An unchanged two-root module from the original multi-export inventory.
import { llbcDecls } from './llbc.mjs';
import assert from 'node:assert/strict';
import {copyFileSync, mkdirSync} from 'node:fs';
import {join, resolve} from 'node:path';
import {legacyReference} from './aeneas_legacy_reference.mjs';
import {target64} from './aeneas_target64_fixture.mjs';
import {functionalFixture} from './aeneas_functional_fixture.mjs';
import {falseClaim, mutateProgramCertificate, withoutSourceProofs} from './aeneas_certificate.mjs';
import {requireClosedCompletion} from './aeneas_completion.mjs';
import {absent, hash, load, matchPair, moduleAt, pair, read, refusal, root, save} from './cli_parity/checks.mjs';
import {check, expected, names} from './aeneas_mixed_result_reads_cases.mjs';

assert.equal(process.argv.length, 7);
const [stage, bundle, bin, out, runtime] = process.argv.slice(2).map(v => resolve(v));
const file = name => join(out, name);
mkdirSync(out);
const f = functionalFixture({root, stage, bundle, out, lean: 'lean', integrated: true});
const rust = join(root, 'tools/cli_equivalence/mixed_result_reads.rs');
assert.equal(hash(rust), 'a3ad04e014c070332f15f2da41488752abbd70427a92220598d3efc8624ff39e');
f.receipt.extraction = f.extract('MixedReceivers', 'ReadSource', rust, false, 'example');
const {artifacts, header, llbc, flags} = target64(f, file, 'MixedReceivers');
const roots = names.map(name => 'ReadSource.' + name);
const mode = '--mixed-result-reads';
const mixed = 'expected independent Rust Result matches and indexed word reads';
const order = 'expected ordered independent Result and vector exports';
const match = 'expected a direct scalar Rust Result match';
const source = 'Aeneas source artifact byte binding mismatch';
const args = (subset, stem) => f.exportArgs('MixedReceivers', subset, stem, [...flags, mode]);
for (const [label, subset] of [['ResultAlone', [roots[0]]], ['VectorAlone', [roots[1]]]]) {
  f.refused(f.invoke(label, 'lean', args(subset, label)), mixed, 'uncaught exception: ', file(label), ['.json', '.lean']);
}
f.run('export', 'lean', args(roots, 'unit'));
const doc = file('unit.json'), cert = file('unit.lean'), proof = read(cert);
const {mixed_aeneas_result_index: unit} = load(doc);
assert.deepEqual(unit.source_target, header);
assert.deepEqual(unit.functions.map(x => x.name), roots);
const kernel = (label, path) => f.invoke(label, 'lean', [...f.kernel, path]);
requireClosedCompletion(kernel('positive', cert), proof, 'mixed receiver claims', names.length);
// Only the Result observer may split its first argument. The vector read
// has a separate, unconditional statement and must use its own program.
const claims = [...proof.matchAll(/^theorem source_eq(\d+) ([\s\S]*?)(?=^#print axioms)/gm)];
assert.deepEqual(claims.map(m => m[1]), ['0', '1']);
assert.match(claims[0][2], /^  cases p0 <;> scalar_finish \[program0,/m);
assert.match(claims[1][2], /^  scalar_finish \[program1,/m);
assert.doesNotMatch(claims[1][2], /cases p0|\(capacity :/);

// Change one operand in each root. First prove that the modified bytes
// agree with the modified program, then isolate the false source claim.
for (const [index, label, term, operand, edit] of [
  [0, 'Payload', '(.local 0)', ['local', 0], (body, value) => { body[2][1] = value; }],
  [1, 'Selector', '(.param 1)', ['param', 1], (body, value) => { body[2][1][2] = value; }],
]) {
  const wrong = file(label);
  mkdirSync(wrong);
  const changed = load(doc);
  const replacement = ['literal', 1];
  edit(changed.mixed_aeneas_result_index.functions[index].body, replacement);
  save(join(wrong, 'unit.json'), JSON.stringify(changed));
  const forged = mutateProgramCertificate(proof, index, term, '(.literal ⟨1, by decide⟩)',
    JSON.stringify(operand), JSON.stringify(replacement));
  const coherent = withoutSourceProofs(forged);
  const bytes = save(join(wrong, 'Coherent.lean'), coherent);
  requireClosedCompletion(kernel('bytes-' + label, bytes), coherent, label, names.length, 'callee-only');
  for (const [key, text, claim] of [['Forged', forged, 'source_eq' + index], ['Stale', proof, 'json_matches']]) {
    const path = save(join(wrong, key + '.lean'), text);
    falseClaim(kernel(key + label, path), key + label, path, claim);
  }
}

const selection = {roots, exports: names.map((name, i) => ({name, function: i})),
  boundary: 'checked_rust_scalars', source_artifacts: artifacts};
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
const matchId = llbcDecls(load(llbc).translated.fun_decls).findIndex(d =>
  d?.item_meta.is_local && d.item_meta.name.Untagged.elem.Ident[0] === 'flag');
assert(matchId >= 0);
for (const [name, edit, message, flag = mode] of [
  ['wrong-mode', () => {}, 'expected independent vector reads and checked scalar offsets', '--mixed-vector-reads'],
  ['only-result-scope', () => {}, match, '--result-inputs'],
  ['swapped-roots', (_, s) => s.roots.reverse(), mixed],
  ['wrong-owner', (d, s) => { d.functions[1].name = s.roots[1] = 'Other.at'; },
    'expected a single top-level extraction namespace'],
  ['duplicate-slot', (_, s) => { s.exports[1].function = 0; }, order],
  ['duplicate-name', (_, s) => { s.exports[1].name = s.exports[0].name; }, order],
  ['omitted', (_, s) => s.exports.pop(), order],
  ['unbound', (_, s) => { delete s.source_artifacts; }, 'pointer-aware Aeneas requires source_artifacts'],
  ['stale-lean', (_, s) => { s.source_artifacts.lean_module += ' '; }, source],
  ['stale-llbc', (_, s) => { s.source_artifacts.llbc += ' '; }, source],
  ['bad-width', d => { d.source_target.pointer_bytes = 4; },
    'Aeneas pointer admission requires explicit matching 64-bit source and Lean widths'],
  ['wrong-shape', d => { d.functions[0].parameters[0].result.reverse(); }, mixed],
  ['wrong-payload', d => { d.functions[0].body[2] = ['ret', ['param', 1]]; },
    'Aeneas Result match disagrees with the original Rust branches'],
  ['wrong-binder', d => { d.functions[0].body[2][1][1] = 1; }, match],
  ['wrong-selector', d => { d.functions[1].body[2][1][2][1] = 0; },
    'expected a closed live vector read with a checked u32 selector'],
  ['different-offset', d => {
    const body = d.functions[1].body;
    body[2][1][2] = ['local', 0];
    body[3][3][1] = 1;
    d.functions[1].body = ['bind', 'u32', ['add', ['param', 1], ['literal', 1]], body];
  }, 'Aeneas vector read disagrees with its Rust declaration'],
  ['wrong-boundary', (_, s) => { s.boundary = 'checked_rust_options'; }, order],
  ['vector-only', (d, s) => {
    d.functions.shift(); s.roots.shift(); s.exports.shift(); s.exports[0].function = 0;
  }, mixed],
  ['result-only', (d, s) => { d.functions.pop(); s.roots.pop(); s.exports.pop(); }, mixed],
  ['hidden-vector', changeRust('at', d => { d.item_meta.attr_info.public = false; }),
    'expected an unhosted word vector root'],
  ['hidden-match', changeRust('flag', d => { d.item_meta.attr_info.public = false; }),
    'expected a unique public monomorphic payload root'],
  ['unsafe-vector', changeRust('at', d => { d.signature.is_unsafe = true; }),
    'expected a closed word vector receiver'],
  ['unsafe-match', changeRust('flag', d => { d.signature.is_unsafe = true; }),
    'Result input ' + matchId + ': payload requires safe monomorphic Rust value calls'],
]) {
  const d = load(doc), s = load(spec), rejected = file(name + '.mjs');
  edit(d.mixed_aeneas_result_index, s, name);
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
  join(root, 'tools/cli_equivalence/mixed_result_reads_native.rs'), '-o', native]);
const rows = f.run('rows', native, []);
f.receipt.result = check(await moduleAt(js), rows);
assert.deepEqual(f.receipt.result, expected);
assert.deepEqual(check(await moduleAt(legacy), rows), expected);
f.receipt.hashes = Object.fromEntries(['unit.json', 'unit.lean', 'MixedReceivers.llbc', 'MixedReceivers.lean',
  'aeneas.mjs', 'aeneas.d.mts', 'legacy.mjs', 'legacy.d.mts', 'bindings.json', 'scalar.mjs', 'rows.stdout']
  .map(name => [name, hash(file(name))]));
f.receipt.complete = true;
f.save();
console.log('Aeneas independent Result matches and vector reads', f.receipt.result);
