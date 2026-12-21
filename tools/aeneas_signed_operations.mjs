import {replaySelection} from './aeneas_selection_replay.mjs';
import assert from 'node:assert/strict';
import {copyFileSync, mkdirSync} from 'node:fs';
import {join, resolve} from 'node:path';
import {legacyReference} from './aeneas_legacy_reference.mjs';
import {functionalFixture} from './aeneas_functional_fixture.mjs';
import {falseClaim, mutateProgramCertificate, withoutSourceProofs} from './aeneas_certificate.mjs';
import {requireClosedCompletion} from './aeneas_completion.mjs';
import {absent, hash, load, matchPair, moduleAt, pair, read, refusal, root, save} from './cli_parity/checks.mjs';
import * as operations from './aeneas_signed_operations_cases.mjs';

const casts = process.argv[7] === '--casts';
assert.equal(process.argv.length, casts ? 8 : 7);
const {names, samples, check} = casts ? operations.casts : operations;
const [stage, bundle, bin, out, runtime] = process.argv.slice(2, 7).map(v => resolve(v));
const file = name => join(out, name);
mkdirSync(out);
const f = functionalFixture({root, stage, bundle, out, lean: 'lean', integrated: true});
const source = join(root, 'tools/signed_float.rs');
assert.equal(hash(source), '4a2d4b596c09ec1ac8690f3b3eb6240ed88b59dddff2b1d96ee82c7094821788');
// Request the exact integer roots. Leave the float siblings and the
// remainder with its independent Rust overflow witness out of this claim.
const ns = 'OperationSource';
f.receipt.extraction = f.extract('WordBits', ns, source, false, 'signed_float', names);
replaySelection(f, file, bundle, source, 'signed_float', ns, names, file('WordBits.lean'));
const roots = names.map(n => ns + '.' + n);
const kernel = (label, path) => f.invoke(label, 'lean', [...f.kernel, path]);
const flag = casts ? '--signed-casts' : '--word-bits';
const unflagged = f.invoke('unflagged', 'lean', f.exportArgs('WordBits', roots, 'unflagged', []));
f.refused(unflagged, 'unsupported or erased nominal functional type: Aeneas.Std.I32',
  'uncaught exception: ', 'unflagged', ['.json', '.lean']);
f.run('export', 'lean', f.exportArgs('WordBits', roots, 'unit', [flag]));
const doc = file('unit.json'), cert = file('unit.lean'), proof = read(cert);
requireClosedCompletion(kernel('positive', cert), proof, 'signed operations', names.length);
const a = ['param', 0], b = ['param', 1];
if (casts) {
  assert.deepEqual(load(doc), {version: 1, functions: [
    {name: roots[0], parameters: ['i32'], result: 'u32', body: ['ret', ['cast', 'u32', a]]},
    {name: roots[1], parameters: ['u32'], result: 'i32', body: ['ret', ['cast', 'i32', a]]},
  ]});
} else {
  const bodies = [
    ...['add', 'sub', 'mul', 'div'].map(op => [op, a, b]),
    ['negate', a],
    ...['less', 'less_equal', 'equal'].map(op => ['ret', [op, a, b]]),
    ['bind', 'i32', ['sub', a, ['signed_literal', 3]], ['add', ['local', 0], ['signed_literal', -7]]],
  ];
  assert.deepEqual(load(doc), {version: 1, functions: bodies.map((body, i) => ({
    name: roots[i], parameters: ['negate', 'bind'].includes(body[0]) ? ['i32'] : ['i32', 'i32'],
    result: body[0] === 'ret' ? 'bool' : 'i32', body,
  }))});
}
const spec = save(file('selection.json'), {roots, boundary: 'checked_rust_scalars',
  exports: names.map((name, i) => ({name, function: i}))});
const emit = join(bin, 'scalar-unit-emit');
const plain = file('plain.mjs');
absent(pair(plain));
const column = read(doc).indexOf('"i32"') + '"i32"'.length + 1;
refusal(f.invoke('plain', emit, ['aeneas', doc, spec, plain]), 'plain',
  'scalar unit refused: Aeneas scalar JSON: data did not match any variant of untagged enum Scalar at line 1 column ' + column,
  pair(plain));
const js = file('aeneas.mjs');
for (const name of ['aeneas', 'repeat']) {
  const dest = file(name + '.mjs');
  absent(pair(dest));
  f.run('emit-' + name, emit, ['aeneas', doc, spec, dest, flag]);
}
matchPair(js, file('repeat.mjs'));
for (const [label, index, edit] of casts ? [
  ['input', 1, fn => { fn.parameters[0] = 'i32'; }],
  ['output', 1, fn => { fn.result = 'u32'; }],
  ['target', 1, fn => { fn.body[1][1] = 'u32'; }],
  ['operand', 1, fn => { fn.body[1][2] = b; }],
  ['constant', 1, fn => { fn.body[1][2] = ['literal', 0]; }],
] : [
  ['mixed', 0, fn => { fn.parameters[1] = 'u32'; }],
  ['dividend', 3, fn => { fn.body[1] = b; }],
  ['unguarded', 3, fn => { fn.body[0] = 'rem'; }],
  ['comparison-result', 5, fn => { fn.result = 'i32'; }],
  ['read-twice', 6, fn => { fn.body[1][2] = a; }],
  ['stale-local', 8, fn => { fn.body[3][1] = a; }],
  ['too-large', 8, fn => { fn.body[3][2][1] = 2147483648; }],
  ['wrong-width', 8, fn => { fn.body[1] = 'u32'; }],
]) {
  const bad = load(doc), dest = file(label + '.mjs');
  edit(bad.functions[index]);
  absent(pair(dest));
  const r = f.invoke(label, emit, ['aeneas', save(file(label + '.json'), bad), spec, dest, flag]);
  refusal(r, label, casts ? 'scalar unit refused: expected a direct cast between i32 and u32'
    : 'scalar unit refused: expected direct bitwise operations on i32 or u32 parameters', pair(dest));
}
const bindings = save(file('bindings.json'), {export_only: names});
const legacy = file('legacy.mjs');
copyFileSync(runtime, file('scalar.mjs'));
f.run('legacy', legacyReference(bin), [file('WordBits.llbc'), legacy, bindings]);
const native = file('native');
const driver = join(root, 'tools/signed_float_native.rs');
f.run('rustc', 'rustc', ['--edition=2024', '-Dwarnings', '-C', 'overflow-checks=on', driver, '-o', native]);
const inputs = samples().map(row => row.join(' ')).join('\n') + '\n';
const rows = f.run('rows', native, [], inputs);
f.receipt.result = check(await moduleAt(js), rows);
assert.deepEqual(check(await moduleAt(legacy), rows), f.receipt.result);
console.log('Signed operations', f.receipt.result);

// A different, correctly typed operation must fail its source equation
// even after rebuilding its exact document and compositional byte proof.
for (const [label, index, term, changedTerm, before, after] of casts ? [
  ['Operand', 1, '.param 0', '.param 1', '["param",0]', '["param",1]'],
] : [
  ['Product', 2, '.arithmetic .mul', '.arithmetic .div', '"mul"', '"div"'],
  ['Offset', 8, '.signedLiteral (-7)', '.signedLiteral (-6)', '["signed_literal",-7]', '["signed_literal",-6]'],
]) {
  const dir = file('wrong-' + label);
  mkdirSync(dir);
  const forged = mutateProgramCertificate(proof, index, term, changedTerm, before, after);
  const mutated = load(doc), body = JSON.stringify(mutated.functions[index].body);
  assert.equal(body.split(before).length, 2);
  mutated.functions[index].body = JSON.parse(body.replace(before, after));
  save(join(dir, 'unit.json'), JSON.stringify(mutated));
  const coherent = withoutSourceProofs(forged);
  requireClosedCompletion(kernel(label + 'Coherent', save(join(dir, 'Coherent.lean'), coherent)),
    coherent, label, names.length, 'callee-only');
  const path = save(join(dir, 'Forged.lean'), forged);
  falseClaim(kernel(label + 'Forged', path), label, path, 'source_eq' + index);
  const stale = save(join(dir, 'Stale.lean'), proof);
  falseClaim(kernel(label + 'Stale', stale), label + ' bytes', stale, 'json_matches');
}
f.receipt.driver = hash(driver);
f.receipt.hashes = Object.fromEntries(['unit.json', 'unit.lean', 'WordBits.llbc', 'WordBits.lean',
  'aeneas.mjs', 'aeneas.d.mts', 'legacy.mjs', 'legacy.d.mts', 'bindings.json', 'scalar.mjs',
  'selection.json', 'rows.stdout'].map(name => [name, hash(file(name))]));
f.receipt.complete = true;
f.save();
