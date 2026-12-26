import { llbcDecls } from './llbc.mjs';
import assert from 'node:assert/strict';
import {copyFileSync, mkdirSync} from 'node:fs';
import {join, resolve} from 'node:path';
import {legacyReference} from './aeneas_legacy_reference.mjs';
import {target64} from './aeneas_target64_fixture.mjs';
import {functionalFixture} from './aeneas_functional_fixture.mjs';
import {requireClosedCompletion} from './aeneas_completion.mjs';
import {checkMoveClaims, checkMoveJavaScript} from './aeneas_text_move_claims.mjs';
import {absent, hash, load, matchPair, moduleAt, pair, read, refusal, root, save} from './cli_parity/checks.mjs';
import {createHash} from 'node:crypto';
import {check, names, rows} from './aeneas_text_moves_cases.mjs';

assert.equal(process.argv.length, 7);
const [stage, bundle, bin, out, runtime] = process.argv.slice(2).map(v => resolve(v));
const file = name => join(out, name);
mkdirSync(out);
const f = functionalFixture({root, stage, bundle, out, lean: 'lean', integrated: true});
f.receipt.positiveSource = hash(join(root, 'tools/aeneas_text_moves.rs'));
f.receipt.extraction = f.extract('Moves', 'MoveSource', join(root, 'tools/fixtures/aeneas-text-move-loan.rs'));
const {artifacts, header, llbc, flags} = target64(f, file, 'Moves');
const roots = names.map(name => 'MoveSource.' + name);
const mode = '--text-values';
f.run('export', 'lean', f.exportArgs('Moves', roots, 'unit', flags));
const doc = file('unit.json');
assert.deepEqual(load(doc).source_target, header);
checkMoveClaims(f, file, names);
const selection = {roots, exports: [2, 1, 0].map(i => ({name: names[i], function: i})),
  boundary: 'checked_rust_text', source_artifacts: artifacts};
const manifest = save(file('selection.json'), selection);
const emit = join(bin, 'scalar-unit-emit'), js = file('aeneas.mjs');
for (const dest of [js, file('repeat.mjs')]) {
  absent(pair(dest));
  f.run('emit-' + dest.split('/').at(-1), emit, ['aeneas', doc, manifest, dest, mode]);
}
matchPair(js, file('repeat.mjs'));
checkMoveJavaScript(f, file, selection);
// The pure functional proof also succeeds for the unchanged state of a
// mutable borrow. That proof cannot authorize the owned public signature.
const loan = ['MoveSource.leave'];
f.run('export-loan', 'lean', f.exportArgs('Moves', loan, 'loan', flags));
const claim = file('loan.lean'), loanDoc = file('loan.json');
requireClosedCompletion(f.invoke('loan-proof', 'lean', [...f.kernel, claim]), read(claim), 'mutable loan', 1);
assert.deepEqual(load(loanDoc).functions, [{...load(doc).functions[0], name: loan[0]}]);
const loanManifest = save(file('loan-spec.json'), {...selection, roots: loan,
  exports: [{name: 'leave', function: 0}]});
const denied = file('loan.mjs');
refusal(f.invoke('loan', emit, ['aeneas', loanDoc, loanManifest, denied, mode]), 'mutable loan',
  'scalar unit refused: expected an owned String input and output', pair(denied));
const mismatch = 'expected an owned String move and matching closed scalar exports';
const badMove = 'expected a String move before the generated conditional release';
// Repair the digest so a missing move or changed cleanup reaches the
// declaration checker. A digest mismatch alone would miss these attacks.
function changeDeclaration(u, s, edit) {
  const raw = JSON.parse(s.source_artifacts.llbc);
  const body = llbcDecls(raw.translated.fun_decls).find(d => d?.item_meta.name.Untagged.elem.Ident?.[0] === 'keep');
  edit(body);
  const text = JSON.stringify(raw);
  s.source_artifacts.llbc = text;
  u.source_target.llbc_bytes = Buffer.byteLength(text);
  u.source_target.llbc_sha256 = createHash('sha256').update(text).digest('hex');
}
for (const [name, edit, message] of [
  ['no-target', u => { delete u.source_target; }, 'pointer-aware Aeneas requires source_target'],
  ['no-source', (_, s) => { delete s.source_artifacts; }, 'expected closed text operations or shared string choices'],
  ['neither', (u, s) => { delete u.source_target; delete s.source_artifacts; },
    'expected closed text operations or shared string choices'],
  ['wrong-source', (_, s) => { s.source_artifacts.lean_module += ' '; }, 'Aeneas source artifact byte binding mismatch'],
  ['offset', u => { u.functions[1].body[2][1] = 2; }, mismatch],
  ['operator', u => { u.functions[1].body[0] = 'sub'; }, mismatch],
  ['alias', (_, s) => { s.exports[0].function = 0; }, mismatch],
  ['partial', (_, s) => s.exports.pop(), mismatch],
  ['private', (u, s) => changeDeclaration(u, s, d => { d.item_meta.attr_info.public = false; }),
    'expected a closed unary text argument'],
  ['receiver', (u, s) => changeDeclaration(u, s, d => { d.signature.inputs = []; }),
    'expected an owned String input and output'],
  ['drop', (u, s) => changeDeclaration(u, s, d => {
    d.body.Structured.body.statements[2].kind.Drop.kind = 'Unconditional';
  }), badMove],
  ['source', (_, s) => { s.source_artifacts.llbc += ' '; }, 'Aeneas source artifact byte binding mismatch'],
  ['width', u => { u.source_target.pointer_bytes = 4; },
    'Aeneas pointer admission requires explicit matching 64-bit source and Lean widths'],
]) {
  const u = load(doc), s = load(manifest), failed = file(name + '.mjs');
  edit(u, s);
  absent(pair(failed));
  const result = f.invoke(name, emit, ['aeneas', save(file(name + '.json'), JSON.stringify(u)),
    save(file(name + '-spec.json'), s), failed, mode]);
  refusal(result, name, 'scalar unit refused: ' + message, pair(failed));
}
const unflagged = file('unflagged.mjs');
refusal(f.invoke('unflagged', emit, ['aeneas', doc, manifest, unflagged]), 'unflagged',
  'scalar unit refused: unused Aeneas source_target/source_artifacts', pair(unflagged));
const bindings = save(file('bindings.json'), {owned_collections: true, export_only: names});
// Only the reference emitter imports the checked scalar runtime.
copyFileSync(runtime, file('scalar.mjs'));
assert.equal(hash(runtime), hash(file('scalar.mjs')));
assert.doesNotMatch(read(js), /\bimport\b/);
const legacy = file('legacy.mjs');
f.run('legacy', legacyReference(bin), [llbc, legacy, bindings]);
const native = file('native');
f.run('rustc', 'rustc', ['--edition=2024', '-C', 'overflow-checks=on',
  join(root, 'tools/aeneas_text_moves_native.rs'), '-o', native]);
const results = f.run('rows', native, []);
const expected = rows(results);
const requests = expected.map(([i, arg]) =>
  i + ' ' + (i ? arg : 'owned:' + Buffer.from(arg).toString('hex')) + '\n').join('');
const raw = f.run('core', join(bin, 'scalar-unit-check'), [mode, 'aeneas', doc, manifest], requests);
assert.deepEqual(raw.trim().split('\n').map(line => line === 'panic' ? line : JSON.parse(line)),
  expected.map(row => row[2]));
f.receipt.result = check(await moduleAt(js), results);
assert.deepEqual(check(await moduleAt(legacy), results), f.receipt.result);
f.receipt.hashes = Object.fromEntries(['unit.json', 'unit.lean', 'loan.json', 'loan.lean', 'Moves.llbc', 'Moves.lean',
  'MoveJavaScript.lean', 'aeneas.mjs', 'aeneas.d.mts', 'legacy.mjs', 'legacy.d.mts', 'bindings.json', 'scalar.mjs', 'rows.stdout']
  .map(name => [name, hash(file(name))]));
f.receipt.complete = true;
f.save();
console.log('Aeneas owned text moves', f.receipt.result);
