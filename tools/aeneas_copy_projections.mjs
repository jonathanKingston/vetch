// Only the source exporter needs to know about the generic product.
// The scalar emitter receives a normal return of a checked parameter.
import assert from 'node:assert/strict';
import {copyFileSync, mkdirSync} from 'node:fs';
import {join, resolve} from 'node:path';
import {legacyReference} from './aeneas_legacy_reference.mjs';
import {functionalFixture} from './aeneas_functional_fixture.mjs';
import {falseClaim, mutateProgramCertificate, withoutSourceProofs} from './aeneas_certificate.mjs';
import {requireCheckerMismatch} from './aeneas_checker_mismatch.mjs';
import {requireLeanSuccess} from './lean_rejection.mjs';
import {requireClosedCompletion} from './aeneas_completion.mjs';
import {absent, hash, load, matchPair, moduleAt, pair, read, refusal, root, save} from './cli_parity/checks.mjs';
import {check, names} from './aeneas_copy_projections_cases.mjs';

assert.equal(process.argv.length, 7);
const [stage, bundle, bin, out, runtime] = process.argv.slice(2).map(v => resolve(v));
const file = name => join(out, name);
mkdirSync(out);
const f = functionalFixture({root, stage, bundle, out, lean: 'lean', integrated: true});
f.receipt.extraction = f.extract('Generics', 'Choices', join(root, 'tools/generics.rs'));
const roots = names.map(name => 'Choices.' + name);
const mode = ['--copy-projections'];
const shape = 'expected a closed projection through a local scalar Copy product';
copyFileSync(join(root, 'tools/fixtures/ProjectionControls.lean'), file('ProjectionControls.lean'));
f.run('controls', 'lean', [...f.kernel, '-o', file('ProjectionControls.olean'), file('ProjectionControls.lean')]);
for (const [label, module, selected, flags, diagnostic] of [
  ['exposed', 'ProjectionControls', ['ProjectionControls.exposed'], [], 'unsupported functional type: Choices.Pair Aeneas.Std.U32'],
  ['open', 'Generics', ['Choices.swap'], mode, 'polymorphic source declaration'],
  ...['wrongDictionary', 'foreign', 'wrongPermutation', 'wrongOrder', 'stale', 'unchanged'].map(name =>
    [name, 'ProjectionControls', ['ProjectionControls.' + name], mode, shape]),
]) {
  const result = f.invoke(label, 'lean', f.exportArgs(module, selected, label, flags));
  f.refused(result, diagnostic, 'uncaught exception: ', file(label), ['.json', '.lean']);
}
const kernel = (label, path) => f.invoke(label, 'lean', [...f.kernel, path]);
f.run('renamed', 'lean', f.exportArgs('ProjectionControls', ['ProjectionControls.renamed'], 'other', mode));
assert.deepEqual(load(file('other.json')).functions[0].body, ['ret', ['param', 0]]);
requireClosedCompletion(kernel('other', file('other.lean')), read(file('other.lean')), 'renamed fields', 1);
f.run('export', 'lean', f.exportArgs('Generics', roots, 'unit', mode));
const doc = file('unit.json'), cert = file('unit.lean'), proof = read(cert);
const unit = load(doc);
// Ordinary inlining now eliminates the local product as well. Check both
// extraction paths independently before sharing the same target certificate.
f.run('ordinary', 'lean', f.exportArgs('Generics', roots, 'ordinary', []));
requireClosedCompletion(kernel('ordinaryProof', file('ordinary.lean')), read(file('ordinary.lean')),
  'ordinary inlined projections', roots.length);
assert.equal(read(file('ordinary.json')), read(doc));
assert.deepEqual(unit.functions.map(fn => fn.name), roots);
for (const [i, fn] of unit.functions.entries()) {
  assert.deepEqual(fn.parameters, [fn.result, fn.result]);
  assert.equal(fn.result, ['u32', 'bool'][i]);
  assert.deepEqual(fn.body, ['ret', ['param', 1 - i]]);
  const rewrite = 'conv_rhs => rw [_root_.' + roots[i] + '.eq_def, _root_.Choices.swap.eq_def]';
  assert.equal(proof.split(rewrite).length, 2);
}
copyFileSync(cert, file('PairProof.lean'));
requireClosedCompletion(f.invoke('positive', 'lean', [...f.kernel, '-o', file('PairProof.olean'),
  file('PairProof.lean')]), proof, 'specialized projections', roots.length);
const wrong = file('wrong');
mkdirSync(wrong);
const before = '["param",1]', after = '["param",0]';
save(join(wrong, 'unit.json'), read(doc).replace(before, after));
const forged = mutateProgramCertificate(proof, 0, '.param 1)', '.param 0)', before, after);
const bytes = withoutSourceProofs(forged);
requireClosedCompletion(kernel('coherent', save(join(wrong, 'Coherent.lean'), bytes)),
  bytes, 'changed projection', roots.length, 'callee-only');
const path = save(join(wrong, 'Forged.lean'), forged);
const rejected = kernel('Forged', path);
falseClaim(rejected, 'changed projection', path, 'source_eq0');
const failure = rejected.stdout + rejected.stderr;
assert.match(failure, /^⊢ p0\.bv = p1\.bv$/m);
assert.match(failure, /^'AeneasCallsArtifact\.json_matches' depends on axioms: \[[^\]]+\]$/m);
assert.deepEqual(failure.split('\n').filter(line => line.includes('sorryAx')).map(line => line.split("'")[1]),
  ['AeneasCallsArtifact.source_eq0']);
const stale = save(join(wrong, 'Stale.lean'), proof);
falseClaim(kernel('Stale', stale), 'stale projection bytes', stale, 'json_matches');

const selection = {roots, exports: names.map((name, i) => ({name, function: i})), boundary: 'checked_rust_scalars'};
const manifest = save(file('selection.json'), selection);
const emit = join(bin, 'scalar-unit-emit'), js = file('aeneas.mjs');
for (const dest of [js, file('repeat.mjs')]) {
  absent(pair(dest));
  f.run('emit-' + dest.split('/').at(-1), emit, ['aeneas', doc, manifest, dest]);
}
matchPair(js, file('repeat.mjs'));

// Ask the generic checker to interpret the emitted bytes. A coherent
// replacement module must still fail at the changed export's checker claim.
function certifyJavaScript(dir, index, direct = true) {
  const label = index === undefined ? (direct ? 'jsDirect' : 'js') : 'wrongJs' + index;
  const certificate = join(dir, direct ? 'Direct.lean' : 'GPair.lean');
  const generated = f.run(label + 'Driver', 'lean', ['-j1', '-DwarningAsError=true', '--run',
    join(root, 'proof/ValidateAeneasJsMain.lean'), ...(direct ? ['--direct-kernel'] : []), 'GPair', certificate, 'PairProof',
    file('PairProof.lean'), doc, manifest, 'aeneas.mjs', 'aeneas.mjs', join(dir, 'aeneas.mjs'), 'aeneas.mjs']);
  assert.equal(generated, 'Aeneas exports certified: 2 (' + names.join(', ') + '); not certified: 0.\n');
  const result = f.invoke(label, 'lean', ['-j1', '-M8192', '-DElab.async=false',
    '-DwarningAsError=true', '--root=' + dir, certificate]);
  if (index === undefined) {
    const log = requireLeanSuccess(result, label, "'GPair.e1_swapped_flag_rejects' depends on axioms:");
    const expected = names.flatMap((name, i) => ['agrees', 'rejects'].map(property =>
      'GPair.e' + i + '_' + name + '_' + property));
    assert.deepEqual([...log.matchAll(/^'([^']+)' depends on axioms: \[([^\]]*)\]$/gm)].map(([, claim, axioms]) => {
      assert(axioms.split(', ').every(a => ['propext', 'Classical.choice', 'Quot.sound'].includes(a)));
      return claim;
    }), expected);
    return;
  }
  const diagnostic = requireCheckerMismatch(result, label, certificate, read(certificate), index, names[index]);
  const id = 'e' + index + '_' + names[index];
  assert.deepEqual(diagnostic.split('\n').filter(line => line.includes('sorryAx')).map(line => line.split("'")[1]),
    ['GPair.' + id + '_agrees']);
}
certifyJavaScript(out, undefined, false);
certifyJavaScript(out);
const text = read(js);
const blocks = [...text.matchAll(/(function [\w$]+_block\()([\w$]+), ([\w$]+)(\) \{\s+return )([\w$]+);/g)];
assert.equal(blocks.length, 2);
for (const [i, block] of blocks.entries()) {
  assert.equal(block[5], block[3 - i]);
  assert.notEqual(block[2], block[3]);
  const dir = file('wrongJs' + i);
  mkdirSync(dir);
  // Preserve the complete parameter list and change only the return operand.
  const end = block.index + block[0].length - 1;
  const start = end - block[5].length;
  assert.equal(text.slice(start, end), block[5]);
  save(join(dir, 'aeneas.mjs'), text.slice(0, start) + block[i + 2] + text.slice(end));
  certifyJavaScript(dir, i);
}

for (const [label, edit, message] of [
  ['index', fn => { fn.body[1][1] = 2; }, 'unknown parameter'],
  ['local', fn => { fn.body[1][0] = 'local'; }, 'out-of-scope scalar value'],
  ['argument', fn => { fn.parameters[1] = 'bool'; },
    'Function { function: FunctionId(0), error: TypeMismatch { value: ValueId(1), expected: UInt(U32), actual: Bool } }'],
  ['result', fn => { fn.result = 'bool'; },
    'Function { function: FunctionId(0), error: TypeMismatch { value: ValueId(1), expected: Bool, actual: UInt(U32) } }'],
]) {
  const altered = load(doc), dest = file(label + '.mjs');
  edit(altered.functions[0]);
  absent(pair(dest));
  const result = f.invoke(label, emit, ['aeneas', save(file(label + '.json'), altered), manifest, dest]);
  refusal(result, label, 'scalar unit refused: ' + message, pair(dest));
}
const bindings = save(file('bindings.json'), {export_only: names});
const legacy = file('legacy.mjs');
copyFileSync(runtime, file('scalar.mjs'));
assert.equal(hash(runtime), hash(file('scalar.mjs')));
f.run('legacy', legacyReference(bin), [file('Generics.llbc'), legacy, bindings]);
const native = file('native');
f.run('rustc', 'rustc', ['--edition=2024', '-Dwarnings', '-C', 'overflow-checks=on',
  join(root, 'tools/aeneas_copy_projections_native.rs'), '-o', native]);
const results = f.run('rows', native, []);
f.receipt.result = check(await moduleAt(js), results);
assert.deepEqual(check(await moduleAt(legacy), results), f.receipt.result);
f.receipt.hashes = Object.fromEntries(['ordinary.json', 'ordinary.lean', 'unit.json', 'unit.lean', 'PairProof.lean', 'GPair.lean', 'Direct.lean', 'Generics.llbc', 'Generics.lean',
  'aeneas.mjs', 'aeneas.d.mts', 'legacy.mjs', 'legacy.d.mts', 'bindings.json', 'scalar.mjs', 'rows.stdout']
  .map(name => [name, hash(file(name))]));
f.receipt.complete = true;
f.save();
console.log('Aeneas scalar Copy projections', f.receipt.result);
