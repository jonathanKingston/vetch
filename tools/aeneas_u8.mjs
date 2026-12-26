// Fresh Rust → LLBC → Aeneas extraction. The certificate authenticates the
// source/callee trees and document bytes. JS agreement is checked separately.
import {legacyReference} from './aeneas_legacy_reference.mjs';
import assert from 'node:assert/strict';
import {copyFileSync, mkdirSync} from 'node:fs';
import {join, resolve} from 'node:path';
import {functionalFixture} from './aeneas_functional_fixture.mjs';
import {falseClaim, mutateProgramCertificate, withoutSourceProofs} from './aeneas_certificate.mjs';
import {requireClosedCompletion} from './aeneas_completion.mjs';
import {hash, load, matchPair, read, root, save} from './cli_parity/checks.mjs';

const [stage, bundle, bin, out, runtime] = process.argv.slice(2).map(v => resolve(v));
mkdirSync(out);
const file = name => join(out, name);
const f = functionalFixture({root, stage, bundle, out, lean: 'lean', integrated: true});
const names = ['id_u8','widen_u8','narrow_u32','less_u8','at_most_u8',
  'same_u8','larger_u8','add_u8','sub_u8','spread_u8','mul_u8','div_u8','rem_u8'];
const roots = names.map(name => 'ByteSource.' + name);
f.receipt.extraction = f.extract('U8Ops', 'ByteSource', join(root, 'tools/u8_ops.rs'), false, 'u8_ops');
f.run('export', 'lean', f.exportArgs('U8Ops', roots, 'unit', []));
const kernel = (label, path) => f.invoke(label, 'lean', [...f.kernel, path]);
const proof = read(file('unit.lean'));
requireClosedCompletion(kernel('positive', file('unit.lean')), proof, 'byte arithmetic', names.length);
assert.deepEqual(load(file('unit.json')).functions.map(fn => fn.name), roots);

// A coherent swap must check against its new bytes and fail against Rust.
// The original proof must independently reject those same substituted bytes.
for (const [from, to] of [['add','sub'], ['mul','div'], ['div','rem'], ['rem','mul']]) {
  const suffix = from === 'add' ? '' : '-' + from;
  const forged = file('wrong' + suffix);
  mkdirSync(forged);
  const i = names.indexOf(from + '_u8');
  const doc = load(file('unit.json'));
  assert.deepEqual(doc.functions[i].body, ['u8_' + from, ['param',0], ['param',1]]);
  doc.functions[i].body[0] = 'u8_' + to;
  save(join(forged, 'unit.json'), JSON.stringify(doc));
  const swapped = mutateProgramCertificate(proof, i, '.byteArith .' + from, '.byteArith .' + to,
    JSON.stringify('u8_' + from), JSON.stringify('u8_' + to));
  const bytes = withoutSourceProofs(swapped);
  requireClosedCompletion(kernel('coherent' + suffix, save(join(forged, 'Bytes.lean'), bytes)),
    bytes, 'swapped ' + from, names.length, 'callee-only');
  for (const [label, source, claim] of [
    ['Forgery', swapped, 'source_eq' + i], ['Stale', proof, 'json_matches'],
  ]) {
    const path = save(join(forged, label + '.lean'), source);
    falseClaim(kernel(label + suffix, path), label + suffix, path, claim);
  }
}

const llbc = file('U8Ops.llbc');
copyFileSync(runtime, file('scalar.mjs'));
f.run('default', join(bin, 'llbc-emit-js'), [llbc, file('default.mjs'), join(root, 'bindings.json')]);
f.run('legacy', legacyReference(bin), [llbc, file('legacy.mjs'), join(root, 'bindings.json')]);
const emit = join(bin, 'scalar-unit-emit');
for (const [frontend, input, selected] of [['llbc', llbc, names], ['aeneas', file('unit.json'), roots]]) {
  const manifest = save(file(frontend + '.json'), {
    roots: selected, boundary: 'checked_rust_scalars',
    exports: names.map((name, i) => ({name, function: i})),
  });
  for (const suffix of ['', '-repeat']) {
    const id = frontend + suffix;
    f.run(id, emit, [frontend, input, manifest, file(id + '.mjs')]);
  }
  matchPair(file(frontend + '.mjs'), file(frontend + '-repeat.mjs'));
  const probes = ['add_u8 255 1', 'sub_u8 0 1', 'spread_u8 1 0 255', 'spread_u8 0 255 1', 'spread_u8 1 255 1',
    'mul_u8 15 17', 'mul_u8 16 16', 'div_u8 254 3', 'div_u8 0 0', 'rem_u8 254 3', 'rem_u8 0 0'];
  const lines = probes.map(s => s.replace(/^\w+/, name => String(names.indexOf(name)))).join('\n') + '\n';
  const trap = f.run(frontend + '-traps', join(bin, 'scalar-unit-check'),
    ['--trap-kind', frontend, input, manifest], lines);
  assert.equal(trap, 'trap:Overflow\ntrap:Underflow\ntrap:Underflow\ntrap:Overflow\n255\n' +
    '255\ntrap:Overflow\n84\ntrap:DivisionByZero\n2\ntrap:DivisionByZero\n');
}

function reject(label, frontend, input, diagnostic) {
  const src = save(file(label + '.json'), input);
  const r = f.invoke(label, emit, [frontend, src, file(frontend + '.json'), file(label + '.mjs')]);
  f.refused(r, diagnostic, 'scalar unit refused: ', label, ['.mjs', '.d.mts']);
}
const index = names.indexOf('add_u8');
for (const [label, change, diagnostic] of [
  ['word-tag', fn => fn.body[0] = 'add', 'incompatible checked arithmetic operands'],
  ['mixed-width', fn => fn.parameters[1] = 'u32', 'expected two u8 operands for checked byte arithmetic'],
  ['wrong-arity', fn => fn.body.pop(), 'unsupported Aeneas result/effect node'],
]) {
  const input = load(file('unit.json'));
  change(input.functions[index]);
  reject(label, 'aeneas', input, diagnostic);
}
for (const op of ['Add','Mul','Div','Rem']) {
  const name = op.toLowerCase() + '_u8';
  const raw = load(llbc);
  const decl = raw.translated.fun_decls.find(slot => slot.Ok?.item_meta.name.Untagged.elem.Ident?.[0] === name)?.Ok;
  const binary = decl.body.Structured.body.statements.find(s => s.kind.Assign?.[1].BinaryOp).kind.Assign[1].BinaryOp;
  assert.equal(binary[0][op], 'Panic');
  binary[0][op] = 'Wrap';
  // The statement preflight rejects Wrap before scalar expression lowering.
  const label = op === 'Add' ? 'wrong-overflow' : 'wrong-overflow-' + name;
  reject(label, 'llbc', raw, 'scalar Core refuses statement/effect');
  if (op === 'Add') continue;
  const doc = load(file('unit.json'));
  const fn = doc.functions[names.indexOf(name)];
  assert.deepEqual(fn.body, ['u8_' + op.toLowerCase(), ['param',0], ['param',1]]);
  fn.parameters[1] = 'u32';
  reject('mixed-width-' + name,'aeneas',doc,'expected two u8 operands for checked byte arithmetic');
  fn.parameters[1] = 'u8';
  fn.body.pop();
  reject('wrong-arity-' + name,'aeneas',doc,'unsupported Aeneas result/effect node');
}
f.receipt.hashes = Object.fromEntries(['unit.lean', 'unit.json', 'llbc.mjs', 'aeneas.mjs',
  'llbc.d.mts', 'aeneas.d.mts', 'default.mjs', 'default.d.mts', 'legacy.mjs', 'legacy.d.mts', 'scalar.mjs'].map(k => [k, hash(file(k))]));
f.receipt.complete = true;
f.save();
console.log('Checked byte arithmetic, thirteen source/callee pairs, exact document, stale and forged controls.');
