// An independent Aeneas translation of all public functions in returned_views.
// Charon retains authority for Pattern, local moves, promotions and the Rust ABI.
import assert from 'node:assert/strict';
import {createHash} from 'node:crypto';
import {copyFileSync, mkdirSync} from 'node:fs';
import {dirname, join, resolve} from 'node:path';
import {legacyReference} from './aeneas_legacy_reference.mjs';
import {bindBorrowedText} from './aeneas_borrowed_text_externals.mjs';
import {falseClaim, mutateProgramCertificate, withoutSourceProofs} from './aeneas_certificate.mjs';
import {requireClosedCompletion} from './aeneas_completion.mjs';
import {functionalFixture} from './aeneas_functional_fixture.mjs';
import {check, names, rows} from './aeneas_literal_replacement_cases.mjs';
import {replacementLiterals} from './aeneas_promoted_printer.mjs';
import {target64} from './aeneas_target64_fixture.mjs';
import {specializePatterns} from './aeneas_text_specialization.mjs';
import {absent, hash, load, matchPair, moduleAt, pair, read, refusal, root, save} from './cli_parity/checks.mjs';

assert.equal(process.argv.length, 7);
const [stage, bundle, bin, out, runtime] = process.argv.slice(2).map(v => resolve(v));
const file = name => join(out, name);
mkdirSync(out);
const f = functionalFixture({root, stage, bundle, out, lean: 'lean', integrated: true});
const source = join(root, 'tools/cli_equivalence/returned_views.rs');
const input = file('Views.llbc');
f.run('charon', join(bundle, 'charon'), ['rustc', '--preset=aeneas', '--sysroot=default',
  '--no-dedup-serialized-ast', '--dest-file=' + input, '--', '--crate-name=views', '--crate-type=lib',
  '--edition=2024', '-C', 'overflow-checks=on', source]);
const original = load(input);
const plan = file('plan.json');
const authority = f.run('authority', 'env', ['AENEAS_NAMED_INPUT=' + input, 'AENEAS_PATTERN_PLAN=' + plan,
  'cargo', 'test', '--locked', '--manifest-path', join(root, 'emitter/Cargo.toml'), '--target-dir', dirname(bin),
  '--lib', 'scalar_core::owned_text::prefix::aeneas::exact_borrowed_replace', '--', '--exact', '--ignored'],
  undefined, root);
assert.match(authority, /test result: ok\. 1 passed; 0 failed/);
const witness = load(plan);
assert.deepEqual(Object.keys(witness.roles), ['replace']);
assert.equal(witness.sites.length, 3);
function specialize(checked) {
  const doc = structuredClone(original);
  assert.deepEqual(specializePatterns(doc.translated, checked), {[checked.roles.replace]: 3});
  return JSON.stringify(doc);
}
const missing = structuredClone(witness);
missing.sites.pop();
assert.throws(() => specialize(missing), /unwitnessed pattern instance/);
const projected = save(file('Projected.llbc'), specialize(witness));
function generate(label) {
  const dir = file(label);
  mkdirSync(dir);
  const log = f.run(label, join(bundle, 'aeneas'), ['-backend', 'lean', projected,
    '-dest', dir, '-namespace', 'ViewSource', '-no-progress-bar']);
  assert.doesNotMatch(log + read(file(label + '.stderr')), /partial file|ignoring the body|could not translate/i);
  return read(join(dir, 'Projected.lean'));
}
const raw = generate('extract');
assert.equal(generate('repeat-extract'), raw);
const literals = replacementLiterals(raw, original, witness);
assert.throws(() => replacementLiterals(raw.replace('toStr "old"', 'toStr "new"'), original, witness),
  /unrecognized literal replacement/);
const bound = bindBorrowedText(literals, {directReplace: true});
assert.equal(bound.split(':= AeneasBorrowedText.replace').length, 2);
assert.doesNotMatch(bound, /^axiom |\bsorry(?:Ax)?\b|\badmit\b/m);
const lean = save(file('Views.lean'), bound);
f.run('linked', 'lean', [...f.kernel, '-o', file('Views.olean'), lean]);
const {flags, header, artifacts} = target64(f, file, 'Views');
const roots = names.map(name => 'ViewSource.' + name);
f.run('export', 'lean', f.exportArgs('Views', roots, 'unit', [...flags, '--literal-replacement']));
const doc = file('unit.json'), cert = file('unit.lean'), proof = read(cert);
assert.deepEqual(load(doc).source_target, header);
const positive = f.invoke('positive', 'lean', [...f.kernel, cert]);
requireClosedCompletion(positive, proof, 'replacement', names.length);
const manifest = save(file('selection.json'), {roots, exports: names.map((name, i) => ({name, function: i})),
  boundary: 'checked_rust_text', source_artifacts: artifacts});
const mode = '--text-values', emit = join(bin, 'scalar-unit-emit');
const js = file('aeneas.mjs');
for (const dest of [js, file('repeat.mjs')]) {
  absent(pair(dest));
  f.run('emit-' + dest.split('/').at(-1), emit, ['aeneas', doc, manifest, dest, mode]);
}
matchPair(js, file('repeat.mjs'));

// An invalid Rust witness must still fail when the header is made coherent
// with the edited bytes. Keep malformed payloads separate from source failures.
const bad = 'scalar unit refused: ';
function reject(label, reason, edit, options = [mode]) {
  const dir = file('reject-' + label);
  mkdirSync(dir);
  const docCopy = load(doc), spec = load(manifest);
  edit(docCopy.functions[names.indexOf('change')].body, spec, docCopy.source_target);
  const dest = join(dir, 'rejected.mjs');
  const args = ['aeneas', save(join(dir, 'unit.json'), docCopy), save(join(dir, 'selection.json'), spec), dest];
  refusal(f.invoke('reject-' + label, emit, [...args, ...options]), label, bad + reason, pair(dest));
}
reject('utf8', 'functional Str literal requires valid UTF-8', body => { body[1][1] = [195,40]; });
reject('range', 'Str literal byte out of u8 range', body => { body[2][1] = [256]; });
reject('dynamic', 'expected literal replacement operands', body => { body[1] = ['param',0]; });
reject('swapped', 'expected an owned String move and matching closed scalar exports',
  body => { [body[1],body[2]] = [body[2],body[1]]; });
reject('receiver', 'unknown parameter', body => { body[3] = ['param',2]; });
reject('unbound', 'expected closed text operations or shared string choices',
  (_, spec) => { delete spec.source_artifacts; });
reject('unflagged', 'unsupported Aeneas result/effect node', () => {}, []);
reject('stale', 'Aeneas source artifact byte binding mismatch',
  (_, spec) => { spec.source_artifacts.llbc += ' '; });
const loan = 'expected the original str replacement and literal loans';
for (const [label, reason, change] of [
  ['trait', 'expected the exact literal str pattern instantiation', call => {
    call.func.Regular.generics.trait_refs[0].skip_binder.Untagged.kind.TraitImpl.id = 999;
  }],
  ['region', loan, call => { call.func.Regular.generics.regions[1].Body = 23; }],
  ['copy', 'expected an exact returned text view', call => { call.args[1] = {Copy:call.args[1].Move}; }],
  ['alias', loan, call => { call.args[1] = call.args[0]; }],
]) {
  reject(label, reason, (_, spec, target) => {
    const original = JSON.parse(spec.source_artifacts.llbc);
    const fn = original.translated.fun_decls[witness.sites[0].owner].Ok;
    change(fn.body.Structured.body.statements[9].kind.Call.call);
    const text = JSON.stringify(original);
    target.llbc_bytes = Buffer.byteLength(text);
    target.llbc_sha256 = createHash('sha256').update(text).digest('hex');
    spec.source_artifacts.llbc = text;
  });
}

// Retain byte-coherent altered certificates, then isolate the source and
// exact-byte failures. Independent Charon checks must also reject both.
for (const [i, label] of [[1, 'pattern'], [2, 'replacement']]) {
  const dir = file(label);
  mkdirSync(dir);
  const index = names.indexOf('change');
  const changed = load(doc);
  const node = changed.functions[index].body;
  const old = node[i], next = structuredClone(old);
  assert.equal(old[0], 'str_literal');
  next[1][0]++;
  node[i] = next;
  const term = x => '(String.ofList [' + x[1].map(b => 'Char.ofNat ' + b).join(',') + '])';
  const forged = mutateProgramCertificate(proof, index, term(old), term(next), JSON.stringify(old), JSON.stringify(next));
  const wrong = save(join(dir, 'unit.json'), JSON.stringify(changed));
  const dest = join(dir, 'wrong.mjs');
  refusal(f.invoke(label + '-refusal', emit, ['aeneas', wrong, manifest, dest, mode]), label,
    'scalar unit refused: expected an owned String move and matching closed scalar exports', pair(dest));
  const kernel = (name, path) => f.invoke(label + '-' + name, 'lean', [...f.kernel, path], undefined, dir);
  const coherent = withoutSourceProofs(forged);
  requireClosedCompletion(kernel('coherent', save(join(dir, 'Coherent.lean'), coherent)),
    coherent, label + ' coherent', names.length, 'callee-only');
  for (const [name, text, claim] of [['Forged', forged, 'source_eq' + index], ['Stale', proof, 'json_matches']]) {
    const path = save(join(dir, name + '.lean'), text);
    falseClaim(kernel(name, path), label + ' ' + name, path, claim);
  }
}

const legacy = file('legacy.mjs');
const bindings = save(file('bindings.json'), {owned_collections: true});
copyFileSync(runtime, file('scalar.mjs'));
f.run('reference', legacyReference(bin), [input, legacy, bindings]);
const native = file('native');
f.run('rustc', 'rustc', ['--edition=2024', '-C', 'overflow-checks=on', '--cfg', 'native_oracle', source, '-o', native]);
const results = f.run('rows', native, []);
const expected = rows(results);
const requests = expected.flatMap(([text]) => names.map((_, i) => i + ' str:' + Buffer.from(text).toString('hex') + '\n'));
const outputs = f.run('core', join(bin, 'scalar-unit-check'), [mode, 'aeneas', doc, manifest], requests.join(''));
assert.deepEqual(outputs.trim().split('\n').map(line => JSON.parse(line)), expected.flat());
f.receipt.result = check(await moduleAt(js), results);
assert.deepEqual(check(await moduleAt(legacy), results), f.receipt.result);
f.receipt.source = hash(source);
f.receipt.hashes = Object.fromEntries(['Views.llbc','Projected.llbc','Views.lean','plan.json','unit.json','unit.lean',
  'rows.stdout','bindings.json','selection.json','scalar.mjs','aeneas.mjs','aeneas.d.mts','legacy.mjs','legacy.d.mts']
  .map(name => [name, hash(file(name))]));
f.receipt.complete = true;
f.save();
console.log('Literal replacement checked against native Rust, legacy and Core/Oxc', f.receipt.result);
