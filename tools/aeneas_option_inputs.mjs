// Real Charon selection from the existing scalar Option corpus. Its separate
// function named "some" conflicts with the Option constructor upstream.
import { llbcDecls, llbcPath } from './llbc.mjs';
import assert from 'node:assert/strict';
import {createHash} from 'node:crypto';
import {copyFileSync, mkdirSync} from 'node:fs';
import {join, resolve} from 'node:path';
import {legacyReference} from './aeneas_legacy_reference.mjs';
import {target64} from './aeneas_target64_fixture.mjs';
import {functionalFixture} from './aeneas_functional_fixture.mjs';
import {falseClaim, mutateProgramCertificate, withoutSourceProofs} from './aeneas_certificate.mjs';
import {requireClosedCompletion} from './aeneas_completion.mjs';
import {absent, hash, load, matchPair, moduleAt, pair, read, refusal, root, save} from './cli_parity/checks.mjs';
import * as words from './aeneas_option_input_cases.mjs';
import * as nested from './aeneas_nested_option_cases.mjs';
import * as arithmetic from './aeneas_option_arithmetic_cases.mjs';

const two = process.argv[6] === '--nested';
const add = process.argv[6] === '--arithmetic';
assert.equal(process.argv.length, add ? 8 : two ? 7 : 6);
const {check, lateInvalid, names} = add ? arithmetic : two ? nested : words;
const [stage, bundle, bin, out] = process.argv.slice(2, 6).map(v => resolve(v));
const file = name => join(out, name);
const source = join(root, 'tools/cli_equivalence/scalar_options');
mkdirSync(out);
const f = functionalFixture({root, stage, bundle, out, lean: 'lean', integrated: true});
const controls = two || add ? [] : ['has', 'is_present_i'];
let rust = join(source, 'values.rs'), driver = join(source, 'native.rs');
if (two || add) {
  const corpus = read(join(root, 'tools/cli_equivalence/inventory', add ? 'isolated.jsonl' : 'extra.jsonl'));
  const matches = corpus.trim().split('\n').map(line => JSON.parse(line))
    .filter(row => row.name === (add ? 'sums_5' : 'complex_either'));
  assert.equal(matches.length, 1);
  rust = save(file('example.rs'), matches[0].rust);
  driver = save(file('native.rs'), add ? `include!("example.rs");
fn main() {
    std::panic::set_hook(Box::new(|_| {}));
    assert_eq!(double(None), None);
    println!("none none");
    for value in [0, 1, 7, u32::MAX / 2, u32::MAX / 2 + 1, u32::MAX] {
        match std::panic::catch_unwind(|| double(Some(value))) {
            Ok(Some(result)) => println!("{value} {result}"),
            Err(_) if value > u32::MAX / 2 => println!("{value} panic"),
            _ => panic!("unexpected Option shape or overflow"),
        }
    }
}
` : `include!("example.rs");
fn main() {
    let inputs = [None, Some(false), Some(true)];
    for x in inputs {
        for y in inputs {
            println!("{}", either(x, y));
        }
    }
}
`);
}
f.receipt.extraction = f.extract('Optional', 'OptionSource', rust, false, 'optional', two || add ? [] : [...names, ...controls]);
const {artifacts, header, llbc, flags} = target64(f, file, 'Optional');
const roots = names.map(name => 'OptionSource.' + name);
const mode = '--option-inputs';
const reason = 'expected a checked word Option input and scalar fallback';
for (const name of controls) {
  const r = f.invoke(name, 'lean', f.exportArgs('Optional', ['OptionSource.' + name], name, [...flags, mode]));
  f.refused(r, reason, 'uncaught exception: ', file(name), ['.json', '.lean']);
}
f.run('export', 'lean', f.exportArgs('Optional', roots, 'unit', [...flags, mode]));
const doc = file('unit.json'), cert = file('unit.lean');
const proof = read(cert);
const kernel = (label, path) => f.invoke(label, 'lean', [...f.kernel, path]);
requireClosedCompletion(kernel('positive', cert), proof, 'Option inputs', names.length);
const wrong = file('wrong');
mkdirSync(wrong);
const changed = load(doc);
const unit = changed.live_aeneas_option_input;
assert.deepEqual(unit.source_target, header);
assert.deepEqual(unit.functions.map(fn => fn.name), roots);
if (add) mutateBody(unit);
else {
  const fallback = two ? unit.functions[0].body[2][2][1] : unit.functions[0].body[2][1];
  assert.deepEqual(fallback, two ? ['boolean', false] : ['literal', 7]);
  fallback[1] = two ? true : 8;
}
save(join(wrong, 'unit.json'), JSON.stringify(changed));
const forged = add
  ? mutateProgramCertificate(proof, 0, '(.local 1)', '(.local 0)', '["local",1]', '["local",0]')
  : two
  ? mutateProgramCertificate(proof, 0, '.boolean false', '.boolean true', '["boolean",false]', '["boolean",true]')
  : mutateProgramCertificate(proof, 0, '.literal ⟨7,', '.literal ⟨8,', '["literal",7]', '["literal",8]');
const bytes = withoutSourceProofs(forged);
requireClosedCompletion(kernel('coherent', save(join(wrong, 'Coherent.lean'), bytes)),
  bytes, 'changed Option result', names.length, 'callee-only');
for (const [label, text, claim] of [['Forged', forged, 'source_eq0'], ['Stale', proof, 'json_matches']]) {
  const path = save(join(wrong, label + '.lean'), text);
  falseClaim(kernel(label, path), label, path, claim);
}
const selection = {roots, exports: names.map((name, i) => ({name, function: i})),
  boundary: 'checked_rust_options', source_artifacts: artifacts};
const manifest = save(file('selection.json'), selection);
const emit = join(bin, 'scalar-unit-emit'), js = file('aeneas.mjs');
for (const dest of [js, file('repeat.mjs')]) {
  absent(pair(dest));
  f.run('emit-' + dest.split('/').at(-1), emit, ['aeneas', doc, manifest, dest, mode]);
}
matchPair(js, file('repeat.mjs'));
// Rebind each altered Charon input to a fresh digest. The reader must
// reject the forged authority independently of its ordinary byte guard.
function changeRaw(name, edit) {
  return (unit, spec) => {
    const doc = JSON.parse(spec.source_artifacts.llbc);
    const decls = llbcDecls(doc.translated.fun_decls).filter(d =>
      d?.item_meta.is_local && d.item_meta.name.Untagged.elem.Ident?.[0] === name);
    assert.equal(decls.length, 1);
    edit(decls[0]);
    const bytes = JSON.stringify(doc);
    assert.notEqual(bytes, spec.source_artifacts.llbc);
    spec.source_artifacts.llbc = bytes;
    unit.source_target.llbc_bytes = Buffer.byteLength(bytes);
    unit.source_target.llbc_sha256 = createHash('sha256').update(bytes).digest('hex');
  };
}
function changeCopy(decl) {
  const roles = [];
  JSON.stringify(decl.body, (key, value) => {
    if (key === 'Copy') roles.push(value[1].Untagged.kind.TraitImpl);
    return value;
  });
  assert(roles.length && Number.isSafeInteger(roles[0].id));
  roles[0].id++;
}
const publicRoot = 'expected a closed public Option input root';
for (const [name, edit, message] of [
  ...names.map(name => ['changed-copy-' + name, changeRaw(name, changeCopy), 'invalid Option input Copy witness']),
  ['private-fn', changeRaw(names[0], d => { d.item_meta.attr_info.public = false; }), publicRoot],
  ['unsafe-fn', changeRaw(names[0], d => { d.signature.is_unsafe = true; }), publicRoot],
  ['wrong-owner', changeRaw(names[0], d => { llbcPath(d.item_meta.name)[0].Ident[0] += '_other'; }), publicRoot],
  ['missing', (_, s) => { delete s.source_artifacts; }, 'pointer-aware Aeneas requires source_artifacts'],
  ['stale-source', (_, s) => { s.source_artifacts.lean_module += ' '; }, 'Aeneas source artifact byte binding mismatch'],
  ['stale-witness', (_, s) => { s.source_artifacts.llbc += ' '; }, 'Aeneas source artifact byte binding mismatch'],
  ['wrong-role', (_, s) => { s.boundary = 'checked_rust_scalars'; }, 'expected ordered public Option inputs'],
  ...(add ? [
    ['wrong-local', mutateBody, reason],
    ['wrong-subject', u => { u.functions[0].body[1][1] = 1; }, reason],
    ['wrong-null', u => { u.functions[0].body[2][1][1] = 'bool'; }, reason],
    ['wrong-addend', u => { u.functions[0].body[3][2][2] = ['literal', 0]; }, reason],
    ['wrong-operation', wrongOperation, 'Aeneas Option input disagrees with the checked Rust match'],
  ] : two ? [
    ['wrong-first', u => { u.functions[0].body[1][1] = 1; }, reason],
    ['wrong-second', u => { u.functions[0].body[2][1][1] = 0; }, reason],
    ['wrong-fallback', u => { u.functions[0].body[2][2][1][1] = true; },
      'Aeneas Option input disagrees with the checked Rust match'],
    ['skip-payload', u => { u.functions[0].body[2][3] = ['ret', ['boolean', true]]; }, reason],
    ['repeated-argument', (u, s) => {
      // Rebind both the discriminant and the payload read to argument one.
      // This is still a well-typed match but observes a different receiver.
      const raw = JSON.parse(s.source_artifacts.llbc);
      const decl = llbcDecls(raw.translated.fun_decls).find(d => d?.item_meta.name.Untagged.elem.Ident?.[0] === 'either');
      const second = decl.body.Structured.body.statements[2].kind.Switch;
      for (const place of [second.data.scrutinee.Discriminant,
        second.branches[1].statements[1].kind.Assign[1].Use[0].Copy[0].kind.Projection[0]]) {
        assert.equal(place.kind.Local, 2);
        place.kind.Local = 1;
      }
      const bytes = JSON.stringify(raw);
      s.source_artifacts.llbc = bytes;
      u.source_target.llbc_bytes = Buffer.byteLength(bytes);
      u.source_target.llbc_sha256 = createHash('sha256').update(bytes).digest('hex');
    }, 'Aeneas Option input disagrees with the checked Rust match'],
  ] : [
    ['wrong-order', (_, s) => { s.exports.reverse(); }, 'expected ordered public Option inputs'],
    ['fallback', u => { u.functions[0].body[2][1][1] = 8; }, 'Aeneas Option input disagrees with the checked Rust match'],
    ['wrong-local', u => { u.functions[0].body[3][1][1] = 1; }, reason],
    ['unsigned', u => { u.functions[1].body[2][1] = ['literal', 7]; }, reason],
    ['too-wide', u => { u.functions[1].body[2][1][1] = -2147483649; }, reason],
  ]),
  ['ordinary', null, 'checked Option inputs require LLBC'],
]) {
  const u = load(doc), s = load(manifest), failed = file(name + '.mjs');
  if (edit) edit(u.live_aeneas_option_input, s);
  absent(pair(failed));
  // Keep the exporter envelope byte-for-byte intact on manifest-only tests.
  assert.equal(JSON.stringify(load(doc)), read(doc));
  const result = f.invoke(name, emit, ['aeneas', save(file(name + '.json'), JSON.stringify(u)),
    save(file(name + '-spec.json'), s), failed, ...(edit ? [mode] : [])]);
  refusal(result, name, 'scalar unit refused: ' + message, pair(failed));
}
const bindings = save(file('bindings.json'), {owned_collections: true, export_only: names});
const legacy = file('legacy.mjs');
f.run('legacy', legacyReference(bin), [llbc, legacy, bindings]);
if (add) {
  const runtime = resolve(process.argv[7]);
  copyFileSync(runtime, file('scalar.mjs'));
  assert.equal(hash(runtime), hash(file('scalar.mjs')));
}
const native = file('native');
f.run('rustc', 'rustc', ['--edition=2024', '-C', 'overflow-checks=on', driver, '-o', native]);
const results = f.run('rows', native, []);
f.receipt.result = check(await moduleAt(js), results);
assert.deepEqual(check(await moduleAt(legacy), results), f.receipt.result);
lateInvalid(await moduleAt(legacy), true);
lateInvalid(await moduleAt(js), false);
f.receipt.stricterLateRefusals = 3;
f.receipt.hashes = Object.fromEntries(['unit.json', 'unit.lean', 'Optional.llbc', 'Optional.lean',
  'aeneas.mjs', 'aeneas.d.mts', 'legacy.mjs', 'legacy.d.mts', 'bindings.json', 'rows.stdout',
  ...(add ? ['scalar.mjs'] : [])]
  .map(name => [name, hash(file(name))]));
f.receipt.complete = true;
f.save();
console.log('Aeneas scalar Option inputs', f.receipt.result);

function mutateBody(unit) {
  const local = unit.functions[0].body[3][3][1][1];
  assert.deepEqual(local, ['local', 1]);
  local[1] = 0;
}
function wrongOperation(u, s) {
  // Keep the raw witness and its header coherent while changing the Rust
  // computation to a different checked operation on the same captured value.
  const raw = JSON.parse(s.source_artifacts.llbc);
  const decl = llbcDecls(raw.translated.fun_decls).find(d => d?.item_meta.name.Untagged.elem.Ident?.[0] === 'double');
  const statements = decl.body.Structured.body.statements;
  const present = statements.find(s => s.kind.Switch).kind.Switch.branches[1];
  const operations = present.statements.map(s => s.kind.Assign?.[1].BinaryOp).filter(Boolean);
  assert.equal(operations.length, 1);
  assert.deepEqual(operations[0][0], {Add: 'Panic'});
  operations[0][0] = {Sub: 'Panic'};
  const bytes = JSON.stringify(raw);
  s.source_artifacts.llbc = bytes;
  u.source_target.llbc_bytes = Buffer.byteLength(bytes);
  u.source_target.llbc_sha256 = createHash('sha256').update(bytes).digest('hex');
}
