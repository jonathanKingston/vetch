// Rust Result data is distinct from failure of a selected subtraction.
import assert from 'node:assert/strict';
import {copyFileSync, mkdirSync} from 'node:fs';
import {join, resolve} from 'node:path';
import {legacyReference} from './aeneas_legacy_reference.mjs';
import {functionalFixture} from './aeneas_functional_fixture.mjs';
import {mutateProgramCertificate, withoutSourceProofs} from './aeneas_certificate.mjs';
import {requireClosedCompletion} from './aeneas_completion.mjs';
import {absent, hash, load, matchPair, moduleAt, pair, read, refusal, root, save} from './cli_parity/checks.mjs';
import * as cases from './aeneas_scalar_results_cases.mjs';

const direct = process.argv[7] === '--direct';
assert.equal(process.argv.length, direct ? 8 : 7);
const {check, names} = direct ? cases.direct : cases;
const [stage, bundle, bin, out, runtime] = process.argv.slice(2, 7).map(v => resolve(v));
const file = name => join(out, name);
mkdirSync(out);
const f = functionalFixture({root, stage, bundle, out, lean: 'lean', integrated: true});
f.receipt.extraction = f.extract('Difference', 'Difference', join(root, direct ? 'tools/aeneas_scalar_results_fixture.rs' : 'tools/result_try.rs'));
const flag = '--scalar-results';
const roots = names.map(name => 'Difference.' + name);
const invalid = 'expected a direct or arithmetic scalar Rust Result';
const ordinary = f.invoke('ordinary', 'lean', f.exportArgs('Difference', roots, 'ordinary', []));
// The ordinary mode already handles the scalar prefix. It stops at
// the unit payload or at the nested Result after the scalar ? chain.
f.refused(ordinary, direct ? 'unsupported functional type: Aeneas.Std.core.result.Result Unit Aeneas.Std.U32' :
  'unsupported functional type: Aeneas.Std.core.result.Result (Aeneas.Std.core.result.Result Aeneas.Std.U32 Bool)\n' +
  '  Aeneas.Std.U32',
  'uncaught exception: ', file('ordinary'), ['.json', '.lean']);
f.run('export', 'lean', f.exportArgs('Difference', roots, 'unit', [flag]));
const doc = file('unit.json'), cert = file('unit.lean'), proof = read(cert);
const unit = load(doc).aeneas_scalar_results;
const a = ['param', 0], b = ['param', 1];
const returned = tag => ['ret', [tag, 'u32', ['local', 0]]];
if (direct) {
  const yes = (other, expr) => ['ret', ['result_ok', other, expr]];
  const no = (other, expr) => ['ret', ['result_err', other, expr]];
  assert.deepEqual(unit, {version:1, functions:[
    {name:roots[0], parameters:['u32','bool'], result:{result:['u32','bool']},
     body:['branch', b, yes('bool', a), no('u32', b)]},
    {name:roots[1], parameters:['bool'], result:{result:['unit','u32']},
     body:['branch', a, yes('u32', ['unit']), no('unit', ['literal',3])]},
  ]});
} else assert.deepEqual(unit, {version: 1, records: [
  {name:'Difference.Wide', fields:[{name:'code',ty:'u32'}]},
], functions: [{
  name: roots[0], parameters: ['u32','u32'], result: {result:['u32','u32']},
  body: ['branch', ['less', a, b],
    ['bind', 'u32', ['sub', b, a], returned('result_err')],
    ['bind', 'u32', ['sub', a, b], returned('result_ok')]],
}, {
  name: roots[1], parameters: ['u32', 'u32'], result: 'u32',
  body: ['bind', {result: ['u32', 'u32']}, ['call', roots[0], [a, b]],
    ['match_result', ['local', 0],
      ['branch', ['equal', ['local', 1], ['literal', 0]], ['ret', ['literal', 100]], ['ret', ['local', 1]]],
      ['add', ['local', 1], ['literal', 1000]]]],
}, {
  name: roots[2], parameters: ['u32','u32','u32'], result: {result:['u32','u32']},
  body: ['bind', {result:['u32','u32']}, ['call', roots[0], [a, b]],
    ['match_result', ['local',0],
      ['bind', {result:['u32','u32']}, ['call', roots[0], [['local',1],['param',2]]],
        ['match_result', ['local',2],
          ['bind','u32',['add',['local',1],['local',3]],['ret',['result_ok','u32',['local',4]]]],
          ['ret',['result_err','u32',['local',3]]]]],
      ['ret',['result_err','u32',['local',1]]]]],
}, {
  name: roots[3], parameters: ['u32','u32'], result: {result:[{result:['u32','bool']},'u32']},
  body: ['bind', {result:['u32','u32']}, ['call', roots[0], [a, b]],
    ['match_result', ['local',0],
      ['branch', ['equal',['local',1],['literal',0]],
        ['ret',['result_ok','u32',['result_err','u32',['boolean',true]]]],
        ['ret',['result_ok','u32',['result_ok','bool',['local',1]]]]],
      ['ret',['result_err',{result:['u32','bool']},['local',1]]]]],
}, {
  name: roots[4], parameters: ['u32','u32'], result: {result:['u32',{record:0}]},
  body: ['bind', {result:['u32','u32']}, ['call', roots[0], [a, b]],
    ['match_result', ['local',0], ['ret',['result_ok',{record:0},['local',1]]],
      ['bind',{record:0},['call','Difference.Wide.Insts.CoreConvertFromU32.from',[['local',1]]],
        ['ret',['result_err','u32',['local',2]]]]]],
}, {
  name: 'Difference.Wide.Insts.CoreConvertFromU32.from', parameters: ['u32'], result: {record:0},
  body: ['bind','u32',['add',a,['literal',1]],['ret',['record',0,[['local',0]]]]],
}]});
const kernel = (label, path) => f.invoke(label, 'lean', [...f.kernel, path]);
function complete(label, path, mode, count = unit.functions.length) {
  const result = kernel(label, path);
  requireClosedCompletion(result, read(path), label, count, mode);
  for (const [, axioms] of result.stdout.matchAll(/depends on axioms: \[([^\]]*)\]/g))
    assert(axioms.split(', ').every(name => ['propext', 'Classical.choice', 'Quot.sound'].includes(name)));
}
complete('positive', cert, 'whole');
f.run('ordinary-prefix', 'lean', f.exportArgs('Difference', [roots[0]], 'prefix', []));
assert.deepEqual(load(file('prefix.json')), {version:1, functions:[unit.functions[0]]});
complete('ordinary-kernel', file('prefix.lean'), 'whole', 1);

if (!direct) {
  copyFileSync(join(root, 'tools/fixtures/WordTryControls.lean'), file('WordTryControls.lean'));
  f.run('try-controls', 'lean', [...f.kernel, '-o', file('WordTryControls.olean'), file('WordTryControls.lean')]);
  for (const [name, reason] of [
    ['convert', 'expected unchanged word Result residual'],
    ['nestedConvert', 'expected unchanged word Result residual'],
    ['otherInstance', 'word conversion is outside the selected instance'],
    ['replacedInput', 'expected original residual at word conversion'],
    ['replace', 'expected unchanged word Result residual'],
    ['changedSubject', 'expected immediate word Result branch'],
  ]) {
    const args = f.exportArgs('WordTryControls', ['WordTryControls.' + name], name, [flag]);
    f.refused(f.invoke(name, 'lean', args), reason, 'uncaught exception: ', file(name), ['.json', '.lean']);
  }
  f.run('subtract', 'lean', f.exportArgs('WordTryControls', ['WordTryControls.subtract'], 'subtract', [flag]));
  complete('subtract-proof', file('subtract.lean'), 'whole', 2);
  f.run('bump', 'lean', f.exportArgs('WordTryControls', ['WordTryControls.bump'], 'bump', [flag]));
  complete('bump-proof', file('bump.lean'), 'whole', 3);
}

// Flip the constructor or change a literal without changing its type. Change
// the encoding lemma along with every byte witness, so only source equality
// can distinguish the forgery from a genuine program.
const wrong = file('wrong');
mkdirSync(wrong);
const before = direct ? '["literal",3]' : '"result_err"';
const after = direct ? '["literal",4]' : '"result_ok"';
assert.equal(read(doc).split(before).length, direct ? 2 : 7);
save(join(wrong, 'unit.json'), read(doc).replace(before, after));
const forged = direct
  ? mutateProgramCertificate(proof, 1, '.literal ⟨3, by decide⟩', '.literal ⟨4, by decide⟩', before, after)
  : mutateProgramCertificate(proof, 0, '.resultErr', '.resultOk', before, after)
  .replace('encodeExpr_resultErr_bytes', 'encodeExpr_resultOk_bytes');
complete('coherent', save(join(wrong, 'Coherent.lean'), withoutSourceProofs(forged)), 'callee-only');
const path = save(join(wrong, 'Forged.lean'), forged);
f.checkFalseClaim('Forged', 'changed Rust Result', path, direct ? 'source_eq1' : 'source_eq0');
const stale = save(join(wrong, 'Stale.lean'), proof);
f.checkFalseClaim('Stale', 'stale Result bytes', stale, 'json_matches');

if (!direct) {
  const dir = file('recovery');
  mkdirSync(dir);
  const higher = load(doc);
  higher.aeneas_scalar_results.functions[1].body[3][3][2][1] = 1001;
  save(join(dir, 'unit.json'), JSON.stringify(higher));
  const altered = mutateProgramCertificate(proof, 1, '.literal ⟨1000, by decide⟩',
    '.literal ⟨1001, by decide⟩', '["literal",1000]', '["literal",1001]');
  complete('coherent-recovery', save(join(dir, 'Bytes.lean'), withoutSourceProofs(altered)), 'callee-only');
  const changed = save(join(dir, 'Changed.lean'), altered);
  f.checkFalseClaim('changed-recovery', 'changed error addition', changed, 'source_eq1');

  // The second producer now gets a different in-scope, typed argument.
  // Rebuilding every byte witness isolates the failure at the caller.
  const swapped = file('chain');
  mkdirSync(swapped);
  const other = load(doc);
  other.aeneas_scalar_results.functions[2].body[3][2][2][2][1] = a;
  save(join(swapped, 'unit.json'), JSON.stringify(other));
  const different = mutateProgramCertificate(proof, 2, '.param 2', '.param 0',
    '["param",2]', '["param",0]');
  complete('coherent-chain', save(join(swapped, 'Bytes.lean'), withoutSourceProofs(different)), 'callee-only');
  const wrongCall = save(join(swapped, 'Changed.lean'), different);
  f.checkFalseClaim('changed-chain', 'changed second input', wrongCall, 'source_eq2');

  const nested = file('nested');
  mkdirSync(nested);
  const from = '["boolean",true]', to = '["boolean",false]';
  assert.equal(read(doc).split(from).length, 2);
  save(join(nested, 'unit.json'), read(doc).replace(from, to));
  const flagProof = mutateProgramCertificate(proof, 3, '.boolean true', '.boolean false', from, to);
  complete('coherent-nested', save(join(nested, 'Bytes.lean'), withoutSourceProofs(flagProof)), 'callee-only');
  const changedFlag = save(join(nested, 'Changed.lean'), flagProof);
  f.checkFalseClaim('changed-nested', 'changed nested error', changedFlag, 'source_eq3');

  // Keep every byte consistent with the forged converter. The source
  // failure must be on the actual private implementation, not its caller.
  const conversion = file('conversion');
  mkdirSync(conversion);
  const oldOffset = '["literal",1]', newOffset = '["literal",2]';
  assert.equal(read(doc).split(oldOffset).length, 2);
  save(join(conversion, 'unit.json'), read(doc).replace(oldOffset, newOffset));
  const bumped = mutateProgramCertificate(proof, 5, '.literal ⟨1, by decide⟩',
    '.literal ⟨2, by decide⟩', oldOffset, newOffset);
  complete('coherent-offset', save(join(conversion, 'Bytes.lean'), withoutSourceProofs(bumped)), 'callee-only');
  const offsetProof = save(join(conversion, 'Changed.lean'), bumped);
  f.checkFalseClaim('changed-offset', 'changed private conversion', offsetProof, 'source_eq5');
}

const selection = {roots, exports: names.map((name, i) => ({name, function: i})), boundary: 'checked_rust_scalars'};
const manifest = save(file('selection.json'), selection);
const emit = join(bin, 'scalar-unit-emit'), js = file('aeneas.mjs');
for (const dest of [js, file('repeat.mjs')]) {
  absent(pair(dest));
  f.run('emit-' + dest.split('/').at(-1), emit, ['aeneas', doc, manifest, dest, flag]);
}
matchPair(js, file('repeat.mjs'));
const plain = file('plain.mjs');
absent(pair(plain));
refusal(f.invoke('plain', emit, ['aeneas', doc, manifest, plain]), 'plain',
  'scalar unit refused: Aeneas scalar JSON: unknown field `aeneas_scalar_results`, expected one of ' +
  '`version`, `functions`, `records`, `enums`, `hosts`, `source_target` at line 1 column 24',
  pair(plain));
function reject(label, data, spec, reason = invalid) {
  const dest = file(label + '.mjs');
  absent(pair(dest));
  const r = f.invoke(label, emit, ['aeneas', save(file(label + '.json'), data),
    save(file(label + '.spec.json'), spec), dest, flag]);
  refusal(r, label, 'scalar unit refused: ' + reason, pair(dest));
}
for (const [label, edit] of direct ? [
  ['type', f => { f.result.result[1] = 'u32'; }],
  ['predicate', f => { f.body[1] = a; }],
  ['wrong-unit-payload', (_, u) => { u.functions[1].body[2][1][2] = ['boolean', true]; }],
  ['opposite', f => { f.body[3][1][1] = 'bool'; }],
  ['payload', f => { f.body[2][1][2] = b; }],
] : [
  ['type', fn => { fn.result.result[0] = 'bool'; }],
  ['arm', fn => { fn.body[2][3][1][0] = 'some'; }],
  ['opposite', fn => { fn.body[2][3][1][1] = 'bool'; }],
  ['payload', fn => { fn.body[3][3][1][2] = ['param', 0]; }],
  ['operand', fn => { fn.body[3][2][2] = ['param', 2]; }],
  ['capture', fn => { fn.body[2][3][1][2][1] = 1; }],
  ['bind', fn => { fn.body[2][1] = 'i32'; }],
  ['predicate', fn => { fn.body[1][0] = 'greater'; }],
  ['indirect', fn => { fn.body[2][2] = ['call', roots[0], [a, b]]; }],
  ['wrong-target', (_, u) => { u.functions[1].body[2][1] = roots[1]; }],
  ['wrong-arguments', (_, u) => { u.functions[1].body[2][2].reverse(); }],
  ['wrong-binding', (_, u) => { u.functions[1].body[1].result[1] = 'bool'; }],
  ['wrong-result-slot', (_, u) => { u.functions[1].body[3][1][1] = 1; }],
  ['wrong-tag-slot', (_, u) => { u.functions[1].body[3][2][1][1][1] = 0; }],
  ['wrong-fallback', (_, u) => { u.functions[1].body[3][2][3][1] = a; }],
  ['wrong-error-slot', (_, u) => { u.functions[1].body[3][3][1][1] = 0; }],
  ['oversized-increment', (_, u) => { u.functions[1].body[3][3][2][1] = 2 ** 32; }],
  ['wrong-residual', (_, u) => { u.functions[2].body[3][2][3][3][1][2] = ['local',1]; }],
  ['wrong-residual-tag', (_, u) => { u.functions[2].body[3][3][1][0] = 'result_ok'; }],
  ['wrong-subject', (_, u) => { u.functions[2].body[3][2][3][1] = ['local',0]; }],
  ['reused-result', (_, u) => { u.functions[2].body[3][2][2][2][0] = ['local',0]; }],
  ['future-payload', (_, u) => { u.functions[2].body[3][2][2][2][0] = ['local',3]; }],
  ['wrong-final-tag', (_, u) => { u.functions[2].body[3][2][3][2][3][1][0] = 'result_err'; }],
  ['wrong-final-value', (_, u) => { u.functions[2].body[3][2][3][2][3][1][2] = ['local',1]; }],
  ['nested-type', (_, u) => { u.functions[3].result.result[0].result[1] = 'u32'; }],
  ['nested-subject', (_, u) => { u.functions[3].body[3][1] = ['local',1]; }],
  ['nested-callee', (_, u) => { u.functions[3].body[2][1] = roots[2]; }],
  ['nested-arguments', (_, u) => { u.functions[3].body[2][2].reverse(); }],
  ['nested-error', (_, u) => { u.functions[3].body[3][3][1][2] = a; }],
  ['nested-opposite', (_, u) => { u.functions[3].body[3][3][1][1].result[0] = 'bool'; }],
  ['nested-flag', (_, u) => { u.functions[3].body[3][2][2][1][2][2] = ['boolean',1]; }],
  ['nested-capture', (_, u) => { u.functions[3].body[3][2][3][1][2][2] = b; }],
  ['nested-branch', (_, u) => { u.functions[3].body[3][2][1][1] = ['local',0]; }],
  ['missing-row', (_, u) => { delete u.records; }],
  ['empty-row-list', (_, u) => { u.records = []; }],
  ['null-row-list', (_, u) => { u.records = null; }],
  ['second-row', (_, u) => { u.records.push(u.records[0]); }],
  ['foreign-row', (_, u) => { u.records[0].name = 'Other.Wide'; }],
  ['wrong-field', (_, u) => { u.records[0].fields[0].ty = 'bool'; }],
  ['wrong-error-record', (_, u) => { u.functions[4].result.result[1].record = 1; }],
  ['converted-ok', (_, u) => { u.functions[4].body[3][2][1][2] = a; }],
  ['replaced-residual', (_, u) => { u.functions[4].body[3][3][2][2][0] = b; }],
  ['dropped-conversion', (_, u) => { u.functions[4].body[3][3] = ['ret',['result_err','u32',['local',1]]]; }],
  ['wrong-converter', (_, u) => { u.functions[4].body[3][3][2][1] = roots[0]; }],
  ['unchecked-conversion', (_, u) => { u.functions[5].body[2][0] = 'wrapping_add'; }],
  ['wrong-conversion-argument', (_, u) => { u.functions[5].body[2][1] = b; }],
  ['out-of-range-offset', (_, u) => { u.functions[5].body[2][2][1] = 2 ** 32; }],
  ['wrong-conversion-field', (_, u) => { u.functions[5].body[3][1][2][0] = a; }],
  ['wrong-conversion-role', (_, u) => { u.functions[5].name = 'Difference.Wide.Insts.Other.from'; }],
  ['missing-conversion', (_, u) => { u.functions.pop(); }],
  ['indirect-chain', (_, u) => { u.functions[2].body[2][1] = roots[2]; }],
  ['unknown-helper', (_, u) => { u.functions[2].body[3][2][2][1] = 'Difference.other'; }],
  ['orphan', (_, u) => { u.functions.push({...u.functions[0], name:'Difference.orphan'}); }],
  ['host', (_, u) => { u.hosts = []; }],
  ['version', (_, u) => { u.version++; }],
]) {
  const data = load(doc), u = data.aeneas_scalar_results;
  edit(u.functions[0], u);
  reject(label, data, selection);
}
reject('unwrapped', unit, selection);
reject('private', {private_aeneas_result:unit}, selection);
reject('wrong-root', load(doc), {...selection, roots:roots.map(name => name + '_other')});
reject('reselect', load(doc), {...selection, exports:selection.exports.map(e => ({...e, function:1}))},
  'expected positional scalar Result exports');
reject('boundary', load(doc), {...selection, boundary:'checked_rust_options'},
  'expected a closed scalar Result manifest');

if (!direct) {
  // Select the observer alone. The Result producer stays private, and
  // its declaration must follow the only public root in resolver order.
  f.run('observer', 'lean', f.exportArgs('Difference', [roots[1]], 'observer', [flag]));
  complete('observer-proof', file('observer.lean'), 'whole', 2);
  const observer = load(file('observer.json'));
  assert.deepEqual(observer.aeneas_scalar_results.functions, [unit.functions[1], unit.functions[0]]);
  const spec = {roots:[roots[1]], exports:[{name:'recover', function:0}], boundary:selection.boundary};
  const dest = file('observer.mjs');
  absent(pair(dest));
  f.run('observer-emit', emit, ['aeneas', file('observer.json'), save(file('observer.spec.json'), spec), dest, flag]);
  const api = await moduleAt(dest);
  assert.deepEqual(Object.keys(api), ['recover']);
  assert.equal(api.recover(4, 4), 100);
  assert.equal(api.recover(4, 7), 1003);
  assert.throws(() => api.recover(0, 0xffffffff), {name:'Error', message:'Rust panic'});
  observer.aeneas_scalar_results.functions.pop();
  reject('missing-producer', observer, spec);

  // Select only the nested consumer. Its private producer must remain
  // before the compiler-generated packing functions.
  f.run('nested-only', 'lean', f.exportArgs('Difference', [roots[3]], 'only', [flag]));
  complete('nested-only-proof', file('only.lean'), 'whole', 2);
  const only = load(file('only.json'));
  assert.deepEqual(only.aeneas_scalar_results.functions, [unit.functions[3], unit.functions[0]]);
  const single = {roots:[roots[3]], exports:[{name:'nested', function:0}], boundary:selection.boundary};
  const output = file('only.mjs');
  absent(pair(output));
  f.run('nested-only-emit', emit, ['aeneas', file('only.json'), save(file('only.spec.json'), single), output, flag]);
  const selected = await moduleAt(output);
  assert.deepEqual(Object.keys(selected), ['nested']);
  assert.deepEqual(selected.nested(4, 7), {err:3});
  assert.deepEqual(selected.nested(4, 4), {ok:{err:true}});
  assert.deepEqual(selected.nested(7, 4), {ok:{ok:3}});
  only.aeneas_scalar_results.functions.pop();
  reject('nested-missing-producer', only, single);

  for (const [stem, rootName, name] of [['converted', roots[4], 'widen'], ['bump', 'WordTryControls.bump', 'bump']]) {
    if (stem === 'converted') {
      f.run(stem, 'lean', f.exportArgs('Difference', [rootName], stem, [flag]));
      complete(stem + '-proof', file(stem + '.lean'), 'whole', 3);
      assert.deepEqual(load(file(stem + '.json')).aeneas_scalar_results, {
        version:1, records:unit.records, functions:[unit.functions[4],unit.functions[0],unit.functions[5]],
      });
    }
    const spec = {roots:[rootName], exports:[{name, function:0}], boundary:selection.boundary};
    const dest = file(stem + '.mjs');
    absent(pair(dest));
    f.run(stem + '-emit', emit, ['aeneas', file(stem + '.json'), save(file(stem + '.spec.json'), spec), dest, flag]);
    const api = await moduleAt(dest);
    assert.deepEqual(Object.keys(api), [name]);
    assert.deepEqual(api[name](1, 4), stem === 'bump' ? {err:{reason:10}} : {err:{code:4}});
    assert.deepEqual(api[name](0xffffffff, 0), {ok:0xffffffff});
    assert.throws(() => api[name](0, 0xffffffff), {name:'Error', message:'Rust panic'});
  }
}

const bindings = save(file('bindings.json'), {export_only: names});
const legacy = file('legacy.mjs');
copyFileSync(runtime, file('scalar.mjs'));
assert.equal(hash(runtime), hash(file('scalar.mjs')));
f.run('legacy', legacyReference(bin), [file('Difference.llbc'), legacy, bindings]);
const native = file('native');
f.run('rustc', 'rustc', ['--edition=2024', '-Dwarnings', '-C', 'overflow-checks=on',
  join(root, direct ? 'tools/aeneas_direct_results_native.rs' : 'tools/aeneas_scalar_results_native.rs'), '-o', native]);
const results = f.run('rows', native, []);
f.receipt.result = check(await moduleAt(js), results);
assert.deepEqual(check(await moduleAt(legacy), results), f.receipt.result);
f.receipt.hashes = Object.fromEntries(['unit.json', 'unit.lean', 'Difference.llbc', 'Difference.lean',
  'aeneas.mjs', 'aeneas.d.mts', 'legacy.mjs', 'legacy.d.mts', 'bindings.json', 'scalar.mjs', 'rows.stdout']
  .map(name => [name, hash(file(name))]));
f.receipt.complete = true;
f.save();
console.log('Aeneas scalar arithmetic returning Rust Result', f.receipt.result);
