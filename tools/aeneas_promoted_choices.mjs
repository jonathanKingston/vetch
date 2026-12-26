// Use the unchanged promoted-string workload. Preserve the pinned printer
// output alongside the two operands justified by the original globals.
import { llbcDecls } from './llbc.mjs';
import assert from 'node:assert/strict';
import {createHash} from 'node:crypto';
import {copyFileSync, mkdirSync, renameSync, statSync} from 'node:fs';
import {join, resolve} from 'node:path';
import {legacyReference} from './aeneas_legacy_reference.mjs';
import {functionalFixture} from './aeneas_functional_fixture.mjs';
import {falseClaim, mutateProgramCertificate, withoutSourceProofs} from './aeneas_certificate.mjs';
import {requireClosedCompletion} from './aeneas_completion.mjs';
import {requireLeanRejection} from './lean_rejection.mjs';
import {absent, hash, load, matchPair, moduleAt, pair, read, refusal, root, save} from './cli_parity/checks.mjs';
import {promotedChoice} from './aeneas_promoted_printer.mjs';
import {check, names} from './aeneas_promoted_choices_cases.mjs';

assert.equal(process.argv.length, 7);
const [stage, bundle, bin, out, runtime] = process.argv.slice(2).map(v => resolve(v));
const file = name => join(out, name);
mkdirSync(out);
const f = functionalFixture({root, stage, bundle, out, lean: 'lean', integrated: true});
const source = join(root, 'tools/llbc_promoted_str_fixture.rs');
const llbc = file('Promoted.llbc'), raw = file('Raw.lean'), lean = file('Promoted.lean');
f.run('charon', join(bundle, 'charon'), ['rustc', '--preset=aeneas', '--sysroot=default',
  '--no-dedup-serialized-ast', '--dest-file=' + llbc, '--', '--crate-name=promoted', '--crate-type=lib',
  '--edition=2024', '-C', 'overflow-checks=on', source]);
f.run('aeneas', join(bundle, 'aeneas'), ['-backend', 'lean', llbc, '-dest', out, '-namespace', 'Texts']);
renameSync(lean, raw);
const kernel = (label, path) => f.invoke(label, 'lean', [...f.kernel, path]);
const failure = requireLeanRejection(kernel('printer', raw), 'unescaped Lean source');
const line = read(raw).split('\n').findIndex(s => s.includes('then ok (toStr ')) + 1;
assert(line > 0);
assert.equal(failure.trim(), raw + ':' + line + ':22: error: invalid escape sequence');
const original = load(llbc);
const projected = promotedChoice(read(raw), original);
assert.deepEqual(projected.bytes, [[97, 0, 34, 92, 10, 195, 169, 240, 159, 152, 128], []]);
assert.throws(() => promotedChoice(read(raw).replace('a\\000', 'b\\000'), original), /branch mismatch/);
assert.throws(() => promotedChoice(read(raw) + '\ntoStr ""', original), /unmatched source literal/);
const swap = structuredClone(original);
const sourceChoice = doc => llbcDecls(doc.translated.fun_decls).flatMap(fn => fn?.body?.Structured?.body?.statements ?? [])
  .find(s => s.kind.Switch).kind.Switch;
sourceChoice(swap).branches.reverse();
assert.throws(() => promotedChoice(read(raw), swap), /branch mismatch/);
save(lean, projected.source);
f.run('source', 'lean', [...f.kernel, '-o', file('Promoted.olean'), lean]);
f.receipt.extraction = {rust: hash(source), raw: hash(raw), llbc: hash(llbc), Promoted: hash(lean)};
const width = save(file('Width.lean'), 'def main : IO Unit := IO.println System.Platform.numBits\n');
const bits = Number(f.run('width', 'lean', [...f.kernel, '--run', width]).trim());
assert.equal(bits, 64);
assert.equal(original.translated.target_information.length, 1);
const [target] = original.translated.target_information;
assert.equal(target.value.target_pointer_size, 8);
const header = save(file('header.json'), {version: 1, module_name: 'Promoted', target_key: target.key,
  pointer_bytes: 8, lean_pointer_bits: bits, llbc_sha256: hash(llbc), llbc_bytes: statSync(llbc).size,
  lean_sha256: hash(lean), lean_bytes: statSync(lean).size});
const roots = ['Texts.run'];
const mode = ['--source-target64', header, llbc, lean, '--borrowed-text', '--promoted-choices'];
f.run('export', 'lean', f.exportArgs('Promoted', roots, 'unit', mode));
const doc = file('unit.json'), cert = file('unit.lean'), proof = read(cert);
const unit = load(doc).aeneas_promoted_choices;
assert.deepEqual(unit.functions.map(fn => fn.name), [...roots, 'Texts.consume']);
requireClosedCompletion(kernel('positive', cert), proof, 'promoted choices', 2);
const [caller, helper] = unit.functions;
const literal = bytes => ['ret', ['str_literal', bytes]];
assert.deepEqual(caller.body, ['bind', 'str', ['branch', ['param', 0], ...projected.bytes.map(literal)],
  ['call', helper.name, [['local', 0], ['literal', 42]]]]);
assert.deepEqual(helper.body, ['ret', ['param', 1]]);
const wrong = file('wrong');
mkdirSync(wrong);
const old = '["literal",42]', changed = '["literal",43]';
save(join(wrong, 'unit.json'), read(doc).replace(old, changed));
const forged = mutateProgramCertificate(proof, 0, '.literal ⟨42,', '.literal ⟨43,', old, changed);
const coherent = withoutSourceProofs(forged);
requireClosedCompletion(kernel('coherent', save(join(wrong, 'Coherent.lean'), coherent)),
  coherent, 'coherent changed scalar argument', 2, 'callee-only');
const path = save(join(wrong, 'Forged.lean'), forged);
falseClaim(kernel('Forged', path), 'changed scalar argument', path, 'source_eq0');
const stale = file('stale');
mkdirSync(stale);
save(join(stale, 'unit.json'), read(doc).replace('[97,0,34,92', '[98,0,34,92'));
const previous = save(join(stale, 'Stale.lean'), proof);
falseClaim(kernel('Stale', previous), 'changed promoted bytes', previous, 'json_matches');

const selection = {roots, exports: [{name: 'run', function: 0}], boundary: 'checked_rust_scalars',
  source_artifacts: {module_name: 'Promoted', llbc: read(llbc), lean_module: read(lean)}};
const manifest = save(file('selection.json'), selection);
const emit = join(bin, 'scalar-unit-emit'), js = file('aeneas.mjs');
for (const dest of [js, file('repeat.mjs')]) {
  absent(pair(dest));
  f.run('emit-' + dest.split('/').at(-1), emit, ['aeneas', doc, manifest, dest]);
}
matchPair(js, file('repeat.mjs'));
// Rebind the changed metadata to exercise the typed witness after both
// digests match. Stale-file checks alone cannot detect this discrepancy.
function rebind(document, args, edit) {
  const changed = load(llbc);
  edit(changed);
  const bytes = JSON.stringify(changed);
  args.source_artifacts.llbc = bytes;
  document.source_target.llbc_sha256 = createHash('sha256').update(bytes).digest('hex');
  document.source_target.llbc_bytes = Buffer.byteLength(bytes);
}
const invalid = 'expected a bound promoted text choice and scalar consumer';
for (const [label, edit, diagnostic = invalid] of [
  ['changedSelector', (_, s, d) => rebind(d, s, input => {
    const statements = llbcDecls(input.translated.fun_decls).flatMap(f => f?.body?.Structured?.body?.statements ?? []);
    const selector = sourceChoice(input).data.scrutinee.Value.Move.kind.Local;
    const set = statements.find(v => v.kind.Assign?.[0].kind.Local === selector);
    set.kind.Assign[1].Use[0] = {Const: {Untagged: {kind: {Bool: false}, ty: {Untagged: {Scalar: 'Bool'}}}}};
  })],
  ['constantConsumer', (_, s, d) => rebind(d, s, input => {
    const statements = name => llbcDecls(input.translated.fun_decls).find(f =>
      f?.item_meta.name.Untagged.elem.Ident?.[0] === name).body.Structured.body.statements;
    const literal = statements('run').find(v => v.kind.Call).kind.Call.call.args[1];
    statements('consume').find(v => v.kind.Assign).kind.Assign[1].Use[0] = literal;
  })],
  ['publicConsumer', (_, s, d) => rebind(d, s, input => {
    const callee = llbcDecls(input.translated.fun_decls).find(f => f?.item_meta.name.Untagged.elem.Ident?.[0] === 'consume');
    callee.item_meta.attr_info.public = true;
  })],
  ['sourceSwap', (_, s, d) => rebind(d, s, input => sourceChoice(input).branches.reverse())],
  ['length', (_, s, d) => rebind(d, s, input => {
    const global = llbcDecls(input.translated.global_decls).find(g => g?.value?.Untagged.kind.Str);
    global.ptr_metadata.Untagged.kind.Integer.Unsigned[1] = '7';
  }), 'promoted string UTF-8 byte length metadata mismatch'],
  ['swap', ([a]) => { a.body[2].splice(2, 2, ...a.body[2].slice(2).reverse()); }],
  ['byte', ([a]) => { a.body[2][2][1][1][0] = 0x80; }],
  ['missingNul', ([a]) => { a.body[2][2][1][1].splice(1, 1); }],
  ['changedWord', ([a]) => { a.body[3][2][1][1] = 43; }],
  ['wrongBorrow', ([a]) => { a.body[3][2][0][1] = 1; }],
  ['target', ([a]) => { a.body[3][1] = a.name; }],
  ['return', ([, b]) => { b.body = ['ret', ['literal', 42]]; }],
  ['expose', (_, s) => { s.roots.push('Texts.consume'); }],
  ['noSource', (_, s) => { delete s.source_artifacts; }, 'pointer-aware Aeneas requires source_artifacts'],
  ['staleSource', (_, s) => { s.source_artifacts.lean_module += ' '; }, 'Aeneas source artifact byte binding mismatch'],
  ['staleInput', (_, s) => { s.source_artifacts.llbc += ' '; }, 'Aeneas source artifact byte binding mismatch'],
]) {
  const altered = load(doc), args = structuredClone(selection), dest = file(label + '.mjs');
  edit(altered.aeneas_promoted_choices.functions, args, altered.aeneas_promoted_choices);
  absent(pair(dest));
  const result = f.invoke(label, emit, ['aeneas', save(file(label + '.json'), JSON.stringify(altered)),
    save(file(label + '-selection.json'), args), dest]);
  refusal(result, label, 'scalar unit refused: ' + diagnostic, pair(dest));
}
const bindings = save(file('bindings.json'), {export_only: names});
const legacy = file('legacy.mjs');
copyFileSync(runtime, file('scalar.mjs'));
assert.equal(hash(runtime), hash(file('scalar.mjs')));
f.run('legacy', legacyReference(bin), [file('Promoted.llbc'), legacy, bindings]);
const native = file('native');
f.run('rustc', 'rustc', ['--edition=2024', '-Dwarnings', '-C', 'overflow-checks=on',
  join(root, 'tools/aeneas_promoted_choices_native.rs'), '-o', native]);
const results = f.run('rows', native, []);
f.receipt.result = check(await moduleAt(js), results);
assert.deepEqual(check(await moduleAt(legacy), results), f.receipt.result);
f.receipt.hashes = Object.fromEntries(['Raw.lean', 'header.json', 'unit.json', 'unit.lean', 'Promoted.llbc', 'Promoted.lean',
  'aeneas.mjs', 'aeneas.d.mts', 'legacy.mjs', 'legacy.d.mts', 'bindings.json', 'scalar.mjs', 'rows.stdout']
  .map(name => [name, hash(file(name))]));
f.receipt.complete = true;
f.save();
console.log('Aeneas promoted text choices', f.receipt.result);
