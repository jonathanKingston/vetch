// Check the same owned literal as a direct export and through a fresh record.
// Keep the raw spelling, the model-bound source and the exact-byte certificate.
import { llbcDecls } from './llbc.mjs';
import assert from 'node:assert/strict';
import {createHash} from 'node:crypto';
import {copyFileSync, mkdirSync, renameSync} from 'node:fs';
import {join, resolve} from 'node:path';
import {legacyReference} from './aeneas_legacy_reference.mjs';
import {functionalFixture} from './aeneas_functional_fixture.mjs';
import {falseClaim, mutateProgramCertificate, withoutSourceProofs} from './aeneas_certificate.mjs';
import {requireClosedCompletion} from './aeneas_completion.mjs';
import {requireLeanRejection} from './lean_rejection.mjs';
import {absent, hash, load, matchPair, moduleAt, pair, read, refusal, root, save} from './cli_parity/checks.mjs';
import {target64} from './aeneas_target64_fixture.mjs';
import {bindBorrowedText} from './aeneas_borrowed_text_externals.mjs';
import {ownedLiteral} from './aeneas_promoted_printer.mjs';
import {check, names} from './aeneas_owned_literals_cases.mjs';

assert.equal(process.argv.length, 7);
const [stage, bundle, bin, out, runtime] = process.argv.slice(2).map(v => resolve(v));
const file = name => join(out, name);
mkdirSync(out);
const f = functionalFixture({root, stage, bundle, out, lean: 'lean', integrated: true});
const source = join(root, 'tools/llbc_owned_text_fixture.rs');
const llbc = file('Owned.llbc'), raw = file('Raw.lean'), lean = file('Owned.lean');
f.run('charon', join(bundle, 'charon'), ['rustc', '--preset=aeneas', '--sysroot=default',
  '--no-dedup-serialized-ast', '--dest-file=' + llbc, '--', '--crate-name=owned', '--crate-type=lib',
  '--edition=2024', '-C', 'overflow-checks=on', source]);
f.run('aeneas', join(bundle, 'aeneas'), ['-backend', 'lean', llbc, '-dest', out, '-namespace', 'Texts']);
renameSync(lean, raw);
const kernel = (label, path) => f.invoke(label, 'lean', [...f.kernel, path]);
const failure = requireLeanRejection(kernel('printer', raw), 'unescaped Lean source');
const line = read(raw).split('\n').findIndex(s => s.includes('a\\000')) + 1;
assert(line > 0);
assert.equal(failure.trim(), raw + ':' + line + ':7: error: invalid escape sequence');
const original = load(llbc);
const projected = ownedLiteral(read(raw), original);
assert.deepEqual(projected.bytes, [97, 0, 34, 10, 195, 169, 240, 159, 152, 128]);
assert.throws(() => ownedLiteral(read(raw).replace('a\\000', 'b\\000'), original), /promoted String spelling/);
assert.throws(() => ownedLiteral(read(raw) + '\ntoStr ""', original), /unmatched source literal/);
const altered = projected.source.replace('Str → Result String', 'Str → Result Bool');
assert.throws(() => bindBorrowedText(altered), /pinned external declaration/);
const bound = bindBorrowedText(projected.source);
assert.equal(bound.split(':= AeneasBorrowedText.toOwned').length, 2);
save(lean, bound);
f.run('source', 'lean', [...f.kernel, '-o', file('Owned.olean'), lean]);
f.receipt.extraction = {rust: hash(source), raw: hash(raw), llbc: hash(llbc), Owned: hash(lean)};
const {artifacts, header, flags} = target64(f, file, 'Owned');
const roots = names.map(name => 'Texts.' + name);
const mode = [...flags, '--borrowed-text', '--owned-literals'];
// The opaque literal remains outside both the original borrowed-text mode
// and the separately authenticated two-branch mode.
const closed = f.invoke('ordinary', 'lean', f.exportArgs('Owned', roots, 'ordinary', ['--borrowed-text']));
const marker = 'uncaught exception: ';
const reason = 'unsupported scalar expression: Lean.Expr.app';
assert(closed.stderr.startsWith(marker + reason + '\n'));
assert.equal(closed.stdout, '');
requireLeanRejection({...closed, stderr: closed.stderr.slice(marker.length)}, 'ordinary', reason);
assert.match(closed.stderr, /Lean\.Expr\.const `Aeneas\.Std\.toStr \[\]/);
absent([file('ordinary.json'), file('ordinary.lean')]);
const other = f.invoke('other', 'lean', f.exportArgs('Owned', roots, 'other',
  [...flags, '--borrowed-text', '--promoted-choices']));
f.refused(other, 'expected a closed promoted text choice and scalar consumer',
  marker, file('other'), ['.json', '.lean']);
f.run('export', 'lean', f.exportArgs('Owned', roots, 'unit', mode));
const doc = file('unit.json'), cert = file('unit.lean'), proof = read(cert);
const unit = load(doc).aeneas_owned_literals;
assert.deepEqual(unit.source_target, header);
assert.deepEqual(unit.functions.map(fn => fn.name), roots);
requireClosedCompletion(kernel('positive', cert), proof, 'owned literals', 2);
const [maker, wrapper] = unit.functions;
assert.deepEqual(maker.body, ['string_from_str', ['str_literal', projected.bytes]]);
assert.deepEqual(wrapper.body, ['bind', 'string', ['call', maker.name, []],
  ['ret', ['record', 0, [['local', 0]]]]]);
const wrong = file('wrong');
mkdirSync(wrong);
const old = '[97,0,34,10', changed = '[98,0,34,10';
save(join(wrong, 'unit.json'), read(doc).replace(old, changed));
const forged = mutateProgramCertificate(proof, 0, 'Char.ofNat 97,Char.ofNat 0', 'Char.ofNat 98,Char.ofNat 0', old, changed);
const coherent = withoutSourceProofs(forged);
requireClosedCompletion(kernel('coherent', save(join(wrong, 'Coherent.lean'), coherent)),
  coherent, 'coherent changed String', 2, 'callee-only');
const path = save(join(wrong, 'Forged.lean'), forged);
falseClaim(kernel('Forged', path), 'changed String', path, 'source_eq0');
const stale = file('stale');
mkdirSync(stale);
save(join(stale, 'unit.json'), read(doc).replace(old, changed));
const previous = save(join(stale, 'Stale.lean'), proof);
falseClaim(kernel('Stale', previous), 'changed String bytes', previous, 'json_matches');

const selection = {roots, exports: names.map((name, i) => ({name, function: i})),
  boundary: 'checked_rust_text', source_artifacts: artifacts};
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
const invalid = 'expected a bound String literal and optional fresh record';
function statements(doc, name) {
  const fn = llbcDecls(doc.translated.fun_decls).find(d => d?.item_meta.name.Untagged.elem.Ident?.[0] === name);
  return fn.body.Structured.body.statements.map(s => s.kind);
}
for (const [label, edit, diagnostic = invalid] of [
  ['length', (_, s, d) => rebind(d, s, input => {
    const global = llbcDecls(input.translated.global_decls).find(g => g?.value?.Untagged.kind.Str);
    global.ptr_metadata.Untagged.kind.Integer.Unsigned[1] = '7';
  }), 'promoted string UTF-8 byte length metadata mismatch'],
  ['privateRoot', (_, s, d) => rebind(d, s, input => {
    const maker = llbcDecls(input.translated.fun_decls).find(f => f?.item_meta.name.Untagged.elem.Ident?.[0] === 'make');
    maker.item_meta.attr_info.public = false;
  })],
  ['wrongIntrinsic', (_, s, d) => rebind(d, s, input => {
    const call = statements(input, 'make').find(k => k.Call).Call;
    call.call.func.Regular.kind.Fun = statements(input, 'into_record').find(k => k.Call).Call.call.func.Regular.kind.Fun;
  })],
  ['wrongCleanup', (_, s, d) => rebind(d, s, input => {
    statements(input, 'into_record').find(k => k.Drop).Drop.kind = 'Unconditional';
  }), 'string expression requires exact ordered conditional cleanup'],
  ['move', (_, s, d) => rebind(d, s, input => {
    statements(input, 'into_record').find(k => k.Assign?.[1].Aggregate).Assign[1].Aggregate[1][0].Move.kind.Local = 1;
  }), 'returned text requires one local String transfer into its field'],
  ['byte', ([a]) => { a.body[1][1][0] = 0x80; }],
  ['missingNul', ([a]) => { a.body[1][1].splice(1, 1); }],
  ['target', ([, b]) => { b.body[2][1] = b.name; }],
  ['local', ([, b]) => { b.body[3][1][2][0][1] = 1; }],
  ['field', (_, __, d) => { d.records[0].fields[0].name = 'other'; }],
  ['nominal', (_, __, d) => { d.records[0].name += 'Copy'; }],
  ['extraRoot', (_, s) => { s.roots.push('Texts.extra'); }],
  ['noSource', (_, s) => { delete s.source_artifacts; }, 'pointer-aware Aeneas requires source_artifacts'],
  ['staleSource', (_, s) => { s.source_artifacts.lean_module += ' '; }, 'Aeneas source artifact byte binding mismatch'],
  ['staleInput', (_, s) => { s.source_artifacts.llbc += ' '; }, 'Aeneas source artifact byte binding mismatch'],
]) {
  const altered = load(doc), args = structuredClone(selection), dest = file(label + '.mjs');
  edit(altered.aeneas_owned_literals.functions, args, altered.aeneas_owned_literals);
  absent(pair(dest));
  const result = f.invoke(label, emit, ['aeneas', save(file(label + '.json'), JSON.stringify(altered)),
    save(file(label + '-selection.json'), args), dest]);
  refusal(result, label, 'scalar unit refused: ' + diagnostic, pair(dest));
}
const bindings = save(file('bindings.json'), {owned_collections: true, export_only: names});
const legacy = file('legacy.mjs');
copyFileSync(runtime, file('scalar.mjs'));
assert.equal(hash(runtime), hash(file('scalar.mjs')));
f.run('legacy', legacyReference(bin), [file('Owned.llbc'), legacy, bindings]);
const native = file('native');
f.run('rustc', 'rustc', ['--edition=2024', '-Dwarnings', '-C', 'overflow-checks=on',
  join(root, 'tools/aeneas_owned_literals_native.rs'), '-o', native]);
const results = f.run('rows', native, []);
f.receipt.result = check(await moduleAt(js), results);
assert.deepEqual(check(await moduleAt(legacy), results), f.receipt.result);
f.receipt.hashes = Object.fromEntries(['Raw.lean', 'header.json', 'unit.json', 'unit.lean', 'Owned.llbc', 'Owned.lean',
  'aeneas.mjs', 'aeneas.d.mts', 'legacy.mjs', 'legacy.d.mts', 'bindings.json', 'scalar.mjs', 'rows.stdout']
  .map(name => [name, hash(file(name))]));
f.receipt.complete = true;
f.save();
console.log('Aeneas owned literals', f.receipt.result);
