// Re-extract the unchanged generic workload. Keep both dispatch tables and
// recursive calls in the certified document, including the fallible additions.
import assert from 'node:assert/strict';
import {copyFileSync, mkdirSync} from 'node:fs';
import {join, resolve} from 'node:path';
import {legacyReference} from './aeneas_legacy_reference.mjs';
import {functionalFixture} from './aeneas_functional_fixture.mjs';
import {falseClaim, mutateProgramCertificate, withoutSourceProofs} from './aeneas_certificate.mjs';
import {requireClosedCompletion} from './aeneas_completion.mjs';
import {requireLeanRejection} from './lean_rejection.mjs';
import {absent, hash, load, matchPair, moduleAt, pair, read, refusal, root, save} from './cli_parity/checks.mjs';
import {check, names} from './aeneas_instances_cases.mjs';

assert.equal(process.argv.length, 7);
const [stage, bundle, bin, out, runtime] = process.argv.slice(2).map(v => resolve(v));
const file = p => join(out, p);
mkdirSync(out);
const f = functionalFixture({root, stage, bundle, out, lean: 'lean', integrated: true});
f.receipt.extraction = f.extract('Generics', 'AuditSource', join(root, 'tools/generics.rs'));
const roots = names.map(name => 'AuditSource.' + name);
const mode = ['--closed-instances'];
const kernel = (label, path) => f.invoke(label, 'lean', [...f.kernel, path]);
copyFileSync(join(root, 'tools/fixtures/InstanceControls.lean'), file('InstanceControls.lean'));
f.run('controls', 'lean', [...f.kernel, '-o', file('InstanceControls.olean'), file('InstanceControls.lean')]);
for (const [label, module, selected, flags, diagnostic] of [
  ['ordinary', 'Generics', roots, [], 'expected monomorphic direct functional call'],
  ['inline', 'Generics', roots, ['--inline-record-calls'], 'expected monomorphic direct functional call'],
  ['open', 'Generics', ['AuditSource.repeat'], mode, 'polymorphic source declaration'],
  ['shadow', 'Generics', [...roots, '_closedInstance0'], mode, 'an internal closed instance cannot be a source root'],
  ['alias', 'InstanceControls', ['InstanceControls.aliasCall'], mode, 'expected a concrete local trait dictionary'],
  ['literal', 'InstanceControls', ['InstanceControls.anonymousRule'], mode, 'expected a named source dictionary'],
  ['imported', 'InstanceControls', ['InstanceControls.importedCall'], mode,
    'instance declaration is outside selected source: AuditSource.repeat'],
]) {
  const result = f.invoke(label, 'lean', f.exportArgs(module, selected, label, flags));
  f.refused(result, diagnostic, 'uncaught exception: ', file(label), ['.json', '.lean']);
}

// Same function and carrier, two different dictionaries. Keying only on
// the concrete type would silently turn the second projection into the first.
f.run('distinct', 'lean', f.exportArgs('InstanceControls', ['InstanceControls.both'], 'both', mode));
const distinct = load(file('both.json')).functions;
assert.equal(distinct.length, 5);
assert.notEqual(distinct[1].name, distinct[2].name);
assert.deepEqual(distinct.slice(1, 3).map(fn => fn.body[1]), ['InstanceControls.left', 'InstanceControls.right']);
requireClosedCompletion(kernel('distinctProof', file('both.lean')), read(file('both.lean')), 'distinct instances', 5);

f.run('export', 'lean', f.exportArgs('Generics', roots, 'unit', mode));
const doc = file('unit.json'), cert = file('unit.lean'), proof = read(cert);
const unit = load(doc);
assert.deepEqual(unit.functions.map(fn => fn.name), [
  ...roots, '_closedInstance0', '_closedInstance1',
  'AuditSource.Square.Insts.GenericsShape.area', 'AuditSource.Rect.Insts.GenericsShape.area',
]);
for (const id of [0, 1]) {
  const {name, body, parameters} = unit.functions[id + 1];
  assert.deepEqual(parameters, [{record: id}, 'u32']);
  const receiver = ['param', 0], count = ['param', 1], zero = ['literal', 0];
  assert.deepEqual(body, ['branch', ['equal', count, zero], ['ret', zero],
    ['bind', 'u32', ['call', unit.functions[id + 3].name, [receiver]],
      ['bind', 'u32', ['sub', count, ['literal', 1]],
        ['bind', 'u32', ['call', name, [receiver, ['local', 1]]],
          ['add', ['local', 0], ['local', 2]]]]]]);
}
requireClosedCompletion(kernel('positive', cert), proof, 'closed recursive calls', 5);

// Pass the computed area instead of the decremented count. The forged
// program has the right types and its entire byte witness is consistent.
const wrong = file('wrong');
mkdirSync(wrong);
const recursion = u => u.functions[1].body[3][3][3][2];
const altered = load(doc);
recursion(altered)[2][1] = ['local', 0];
save(join(wrong, 'unit.json'), JSON.stringify(altered));
const forged = mutateProgramCertificate(proof, 1, '.local 1)', '.local 0)', '["local",1]', '["local",0]');
const bytes = withoutSourceProofs(forged);
requireClosedCompletion(kernel('coherent', save(join(wrong, 'Coherent.lean'), bytes)),
  bytes, 'changed recursive call', 5, 'callee-only');
const path = save(join(wrong, 'Forged.lean'), forged);
const failure = requireLeanRejection(kernel('forged', path), 'changed recursive call');
const lines = forged.split('\n');
const line = lines.findIndex(s => s.startsWith('  scalar_finish [program1,')) + 1;
assert(line > 0 && line <= lines.indexOf('#print axioms source_eq1'));
assert.deepEqual(failure.split('\n').filter(s => s.includes('error:')), [
  path + ':' + line + ':2: error: Tactic `apply` failed: could not unify the conclusion of the term',
]);
assert.match(failure, /AuditSource\.repeat[\s\S]*\{ side := p0\.side \} x\)[\s\S]*AuditSource\.repeat[\s\S]*p0 x_1\)/);
assert.match(failure, /^'AeneasCallsArtifact\.json_matches' depends on axioms: \[[^\]]+\]$/m);
assert.deepEqual(failure.split('\n').filter(s => s.includes('sorryAx')).map(s => s.split("'")[1]),
  ['AeneasCallsArtifact.source_eq1']);
const stale = save(join(wrong, 'Stale.lean'), proof);
falseClaim(kernel('stale', stale), 'stale recursive bytes', stale, 'json_matches');

const selection = {roots, exports: [{name: names[0], function: 0}], boundary: 'checked_rust_scalars'};
const manifest = save(file('selection.json'), selection);
const emit = join(bin, 'scalar-unit-emit'), js = file('aeneas.mjs');
for (const dest of [js, file('repeat.mjs')]) {
  absent(pair(dest));
  f.run('emit-' + dest.split('/').at(-1), emit, ['aeneas', doc, manifest, dest, '--generic-module']);
}
matchPair(js, file('repeat.mjs'));
const mismatch = value => 'Function { function: FunctionId(1), error: TypeMismatch { value: ValueId(' +
  value + '), expected: Record(RecordId(1)), actual: Record(RecordId(0)) } }';
for (const [label, edit, message] of [
  ['unknown', u => { recursion(u)[1] = '_closedInstance99'; }, 'missing functional root/callee'],
  ['carrier', u => { recursion(u)[1] = u.functions[2].name; }, mismatch(15)],
  ['method', u => { u.functions[1].body[3][2][1] = u.functions[4].name; }, mismatch(7)],
  ['arity', u => { recursion(u)[2].pop(); },
    'Function { function: FunctionId(1), error: CallArity { function: FunctionId(1), expected: 2, actual: 1 } }'],
]) {
  const u = load(doc), dest = file(label + '.mjs');
  edit(u);
  absent(pair(dest));
  const result = f.invoke(label, emit, ['aeneas', save(file(label + '.json'), u), manifest, dest, '--generic-module']);
  refusal(result, label, 'scalar unit refused: ' + message, pair(dest));
}
const bindings = save(file('bindings.json'), {export_only: names});
const legacy = file('legacy.mjs');
copyFileSync(runtime, file('scalar.mjs'));
f.run('legacy', legacyReference(bin), [file('Generics.llbc'), legacy, bindings]);
const native = file('native');
f.run('rustc', 'rustc', ['--edition=2024', '-Dwarnings', '-C', 'overflow-checks=on',
  join(root, 'tools/aeneas_instances_native.rs'), '-o', native]);
const rows = f.run('rows', native, []);
f.receipt.result = check(await moduleAt(js), rows);
assert.deepEqual(check(await moduleAt(legacy), rows), f.receipt.result);
f.receipt.hashes = Object.fromEntries(['unit.json', 'unit.lean', 'Generics.llbc', 'Generics.lean',
  'InstanceControls.lean', 'both.json', 'both.lean', 'aeneas.mjs', 'aeneas.d.mts', 'legacy.mjs',
  'legacy.d.mts', 'bindings.json', 'scalar.mjs', 'rows.stdout'].map(name => [name, hash(file(name))]));
f.receipt.complete = true;
f.save();
console.log('Aeneas closed trait instances', f.receipt.result);
