// Select the unchanged pass and norm roots. The Pattern-dependent
// functions in this source are outside the scope of this extraction.
import { llbcDecls } from './llbc.mjs';
import assert from 'node:assert/strict';
import {checkViewOffsets} from './aeneas_view_offsets.mjs';
import {copyFileSync, mkdirSync, writeFileSync} from 'node:fs';
import {join, resolve} from 'node:path';
import {legacyReference} from './aeneas_legacy_reference.mjs';
import {createHash} from 'node:crypto';
import {target64} from './aeneas_target64_fixture.mjs';
import {functionalFixture} from './aeneas_functional_fixture.mjs';
import {bindBorrowedText} from './aeneas_borrowed_text_externals.mjs';
import {falseClaim, mutateProgramCertificate, withoutSourceProofs} from './aeneas_certificate.mjs';
import {requireClosedCompletion} from './aeneas_completion.mjs';
import {replaceUnique} from './record_rejection_checks.mjs';
import {absent, hash, load, matchPair, moduleAt, pair, read, refusal, root, save} from './cli_parity/checks.mjs';
import {check, names, rows} from './aeneas_text_projections_cases.mjs';

assert.equal(process.argv.length, 7);
const [stage, bundle, bin, out, runtime] = process.argv.slice(2).map(v => resolve(v));
const file = name => join(out, name);
mkdirSync(out);
const f = functionalFixture({root, stage, bundle, out, lean: 'lean', integrated: true});
const source = join(root, 'tools/cli_equivalence/returned_views.rs');
f.receipt.extraction = f.extract('Views', 'Returned', source, false, 'views', names);
copyFileSync(file('Views.lean'), file('Pristine.lean'));
const linked = bindBorrowedText(read(file('Pristine.lean')));
assert.equal(linked.split(':= AeneasBorrowedText.trim').length, 2);
assert.doesNotMatch(linked, /^axiom /m);
writeFileSync(file('Views.lean'), linked);
f.run('linked', 'lean', [...f.kernel, '-o', file('Views.olean'), file('Views.lean')]);
const {artifacts, header, llbc, flags} = target64(f, file, 'Views');
const roots = names.map(n => 'Returned.' + n);
const opts = ['--borrowed-text','--string-choices'];
f.refused(f.invoke('unbound', 'lean', f.exportArgs('Views', roots, 'unbound', opts)),
  'expected a closed choice between borrowed text parameters', 'uncaught exception: ', 'unbound', ['.json','.lean']);
f.run('export', 'lean', f.exportArgs('Views', roots, 'unit', [...flags, ...opts]));
const doc = file('unit.json'), cert = file('unit.lean');
const unit = load(doc);
assert.deepEqual(unit.source_target, header);
assert.deepEqual(unit.functions.map(x => x.body), [['ret',['param',0]], ['str_trim',['param',0]]]);
const kernel = (label, path) => f.invoke(label, 'lean', [...f.kernel, path]);
requireClosedCompletion(kernel('positive', cert), read(cert), 'returned views', names.length);
const selection = {roots, exports: names.map((name, i) => ({name, function: i})),
  boundary: 'checked_rust_text', source_artifacts: artifacts};
const manifest = save(file('selection.json'), selection);
const mode = '--text-values';
const emit = join(bin,'scalar-unit-emit'), js = file('aeneas.mjs');
for (const dest of [js, file('repeat.mjs')]) {
  absent(pair(dest));
  f.run('emit-' + dest.split('/').at(-1), emit, ['aeneas', doc, manifest, dest, mode]);
}
matchPair(js, file('repeat.mjs'));

// Re-encode a changed trim as an identity. Its bytes alone check, while
// the original source equation and original byte certificate must fail.
const wrong = file('wrong');
mkdirSync(wrong);
const swapped = mutateProgramCertificate(read(cert), 1, '.text .trim ', '.ret ', '"str_trim"', '"ret"');
const forged = replaceUnique(swapped, 'byte_node encode_text_bytes ', 'byte_node encode_ret_bytes ', 'view encoding');
const changed = load(doc);
changed.functions[1].body = changed.functions[0].body;
save(join(wrong, 'unit.json'), JSON.stringify(changed));
const onlyBytes = withoutSourceProofs(forged);
requireClosedCompletion(kernel('coherent', save(join(wrong, 'Coherent.lean'), onlyBytes)),
  onlyBytes, 'coherent view mutation', names.length, 'callee-only');
for (const [label, text, claim] of [['Forged',forged,'source_eq1'],['Stale',read(cert),'json_matches']]) {
  const path = save(join(wrong, label + '.lean'), text);
  falseClaim(kernel(label, path), label, path, claim);
}
function reject(id, data, config, error) {
  const output = file(id + '.mjs');
  absent(pair(output));
  const result = f.invoke(id, emit, ['aeneas', save(file(id + '.json'), JSON.stringify(data)),
    save(file(id + '-selection.json'), config), output, mode]);
  refusal(result, id, 'scalar unit refused: ' + error, pair(output));
}
reject('wrong-view', changed, selection, 'Aeneas view disagrees with the original shared string return');
reject('unlinked', unit, {...selection,source_artifacts:{...artifacts,lean_module:read(file('Pristine.lean'))}},
  'Aeneas source artifact byte binding mismatch');
const bare = load(doc);
delete bare.source_target;
const plain = load(manifest);
delete plain.source_artifacts;
reject('missing-authority', bare, plain, 'expected closed text operations or shared string choices');
// Rebind the digest after each edit so the source check must validate the
// signature and the borrow itself, beyond merely authenticating its bytes.
function editLoan(id, mutate, error) {
  const original = load(llbc);
  const pass = llbcDecls(original.translated.fun_decls).find(d => d?.item_meta.name.Untagged.elem.Ident?.[0] === 'pass');
  const input = pass.signature.inputs[0].Untagged.Ref, result = pass.signature.output.Untagged.Ref;
  assert.deepEqual(input, result);
  assert.equal(result[2], 'Shared');
  mutate(input, result);
  const altered = JSON.stringify(original), rebound = load(doc);
  rebound.source_target.llbc_bytes = Buffer.byteLength(altered);
  rebound.source_target.llbc_sha256 = createHash('sha256').update(altered).digest('hex');
  reject(id, rebound, {...selection, source_artifacts: {...artifacts, llbc:altered}}, error);
}
editLoan('mutable', (_, result) => { result[2] = 'Mut'; }, 'expected a shared str input and output');
editLoan('mutable-input', input => { input[2] = 'Mut'; }, 'expected a shared str input and output');
editLoan('wrong-lifetime', (_, result) => { result[0] = 'Static'; }, 'expected an exact returned text view');

const bindings = save(file('bindings.json'), {owned_collections:true, export_only:names});
copyFileSync(runtime, file('scalar.mjs'));
const legacy = file('legacy.mjs');
f.run('legacy', legacyReference(bin), [llbc, legacy, bindings]);
const native = file('native');
f.run('rustc', 'rustc', ['--edition=2024','-C','overflow-checks=on','--cfg','native_oracle',source,'-o',native]);
const results = f.run('rows', native, []);
const expected = rows(results);
const requests = expected.flatMap(([text]) => names.map((_, i) => i + ' str:' + Buffer.from(text).toString('hex') + '\n'));
const outputs = f.run('core', join(bin,'scalar-unit-check'), [mode,'aeneas',doc,manifest], requests.join(''));
assert.deepEqual(outputs.trim().split('\n').map(line => JSON.parse(line)), expected.flat());
f.receipt.result = check(await moduleAt(js), results);
assert.deepEqual(check(await moduleAt(legacy), results), f.receipt.result);
f.receipt.hashes = Object.fromEntries(['unit.json','unit.lean','Pristine.lean','Views.llbc','Views.lean',
  'aeneas.mjs','aeneas.d.mts','legacy.mjs','legacy.d.mts','bindings.json','scalar.mjs','rows.stdout']
  .map(name => [name,hash(file(name))]));
f.receipt.companions = await checkViewOffsets({stage, bundle, bin, out, runtime, results});
f.receipt.complete = true;
f.save();
console.log('Aeneas returned views', f.receipt.result);
