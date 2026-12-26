// Differential and negative controls for proof-producing finite evaluation.
import { llbcDecls, llbcPath } from './llbc.mjs';
import assert from 'node:assert/strict';
import {copyFileSync, mkdirSync, renameSync} from 'node:fs';
import {join, resolve} from 'node:path';
import {legacyReference} from './aeneas_legacy_reference.mjs';
import {functionalFixture} from './aeneas_functional_fixture.mjs';
import {falseClaim, withoutSourceProofs} from './aeneas_certificate.mjs';
import {requireClosedCompletion} from './aeneas_completion.mjs';
import {requireLeanRejection} from './lean_rejection.mjs';
import {absent, hash, load, matchPair, moduleAt, pair, read, root, save} from './cli_parity/checks.mjs';
import {certify, vectorInput} from './aeneas_finite_vector.mjs';
import {check, names} from './aeneas_finite_vector_cases.mjs';

assert.equal(process.argv.length, 7);
const [stage, bundle, bin, base, runtime] = process.argv.slice(2).map(v => resolve(v));
async function exercise(out, crate, control) {
  mkdirSync(out);
  const file = name => join(out, name);
  const f = functionalFixture({root, stage, bundle, out, lean: 'lean', integrated: true});
  const kernel = (label, path) => f.invoke(label, 'lean', [...f.kernel, path]);
  const source = join(root, 'tools', crate + '.rs');
  const llbc = file('Bound.llbc'), raw = file('Raw.lean'), lean = file('Bound.lean');
  f.run('charon', join(bundle, 'charon'), ['rustc', '--preset=aeneas', '--sysroot=default',
    '--no-dedup-serialized-ast', '--dest-file=' + llbc, '--', '--crate-name=' + crate, '--crate-type=lib',
    '--edition=2024', '-C', 'overflow-checks=on', 'tools/' + crate + '.rs'], undefined, root);
  f.run('aeneas', join(bundle, 'aeneas'), ['-backend', 'lean', llbc, '-dest', out, '-namespace', 'VectorSource']);
  renameSync(lean, raw);
  const input = read(raw);
  if (!control) {
    assert.equal(hash(source), '10d32ecc458b025e22f8016e5f8629831ec3c20b815f8db55d0e9c201b5853d0');
    const failure = requireLeanRejection(kernel('printer', raw), 'raw string escape');
    const line = input.split('\n').findIndex(s => s.includes('\\240')) + 1;
    assert(line > 0);
    assert.equal(failure.trim(), raw + ':' + line + ':8: error: invalid escape sequence');
    const data = () => load(llbc);
    const bytes = vectorInput(input, data()).bytes;
    assert.deepEqual(bytes, [[240,159,166,128], [111,110,101,0,116,119,111]]);
    assert.throws(() => vectorInput(input.replace('\\240', '\\241'), data()), /promoted String spelling/);
    assert.throws(() => vectorInput(input.replace('one\\000two', 'one\\000too'), data()), /promoted String spelling/);
    assert.throws(() => vectorInput(input.replace('def make_page ', 'def other '), data()), /wrong literal owner/);
    assert.throws(() => vectorInput(input.replace('Str → Result String', 'Str → Result Bool'), data()), /pinned external declaration/);
    const mutations = [
      (a, b) => { a.item_meta.name = b.item_meta.name; },
      (a, b) => { [a.value, b.value] = [b.value, a.value]; },
      a => { a.ptr_metadata.Untagged.kind.Integer.Unsigned[1] = '0'; },
      (a, b, fn) => { fn('from').signature.is_unsafe = true; },
      (a, b, fn) => { fn('push').signature.inputs[0].Untagged.Ref[2] = 'Shared'; },
      (a, b, fn) => { llbcPath(fn('index').item_meta.name)[2].Impl.Trait.is_negative = true; },
      (a, b, fn) => { fn('observe').signature.inputs[0].Untagged.Scalar = 'U32'; },
      (a, b, fn) => { fn('consume').item_meta.attr_info.public = true; },
    ];
    for (const mutate of mutations) {
      const d = data();
      const [a, b] = llbcDecls(d.translated.global_decls).filter(Boolean);
      const find = key => llbcDecls(d.translated.fun_decls).find(fn => fn?.item_meta.name.Untagged.elem.Ident?.[0] === key &&
        (key !== 'index' || llbcPath(fn.item_meta.name)[1].Ident?.[0] === 'vec'));
      mutate(a, b, find);
      assert.throws(() => vectorInput(input, d), assert.AssertionError);
    }
  }
  const {root: name, entry, doc, proof, values, flags} = certify(f, out);
  assert.deepEqual(values, control ? [11, 101] : [23, 23]);
  const expected = control ? 'sample' : 'observe';
  assert.equal(entry, expected);
  assert.deepEqual(load(doc), {version: 1, functions: [{name, parameters: ['bool'], result: 'u32',
    body: ['branch', ['param', 0], ['ret', ['literal', values[1]]], ['ret', ['literal', values[0]]]]}]});
  if (!control) {
    const unflagged = f.invoke('ordinary', 'lean', f.exportArgs('Bound', [name], 'ordinary', ['--borrowed-text']));
    const marker = 'uncaught exception: ';
    assert(unflagged.stderr.startsWith(marker + 'unsupported scalar expression: Lean.Expr.app\n'));
    assert.equal(unflagged.stdout, '');
    requireLeanRejection({...unflagged, stderr: unflagged.stderr.slice(marker.length)}, 'ordinary', 'Aeneas.Std.toStr');
    absent([file('ordinary.json'), file('ordinary.lean')]);
    const earlier = f.invoke('prior', 'lean', f.exportArgs('Bound', [name], 'prior',
      [...flags, '--borrowed-text', '--owned-literals']));
    f.refused(earlier, 'expected monomorphic direct functional call: Aeneas.Std.alloc.vec.Vec.push',
      marker, 'prior', ['.json', '.lean']);
    const wrong = file('wrong');
    mkdirSync(wrong);
    const changed = read(doc).replace('["literal",23]', '["literal",25]');
    assert.notEqual(read(doc), changed);
    save(join(wrong, 'unit.json'), changed);
    const forged = proof.replace('(.literal 23)', '(.literal 25)');
    const coherent = withoutSourceProofs(forged);
    requireClosedCompletion(kernel('coherent', save(join(wrong, 'Coherent.lean'), coherent)),
      coherent, 'coherent changed scalar', 1, 'callee-only');
    const path = save(join(wrong, 'Forged.lean'), forged);
    const failure = requireLeanRejection(kernel('forged', path), 'changed scalar source');
    const line = forged.split('\n').findIndex(s => s.includes('evalCalls calls [.boolean p]')) + 1;
    assert(line > 0);
    assert.equal(failure.split(': error:').length, 2);
    assert(failure.includes(path + ':' + line + ':') && failure.includes(': error: unsolved goals\ncase true\n⊢ False\n'));
    const stale = save(join(wrong, 'Stale.lean'), proof);
    falseClaim(kernel('stale', stale), 'stale bytes', stale, 'json_matches');
    const altered = save(file('BadCallee.lean'), proof.replace('if key = "' + name, 'if key = "Other.unbound'));
    falseClaim(kernel('callee', altered), 'wrong resolver', altered, 'callee_eq0');
  }
  const selection = save(file('selection.json'), {roots: [name], boundary: 'checked_rust_scalars',
    exports: [{name: entry, function: 0}]});
  const js = file('aeneas.mjs');
  for (const dest of [js, file('repeat.mjs')]) {
    absent(pair(dest));
    f.run('emit-' + dest.split('/').at(-1), join(bin, 'scalar-unit-emit'), ['aeneas', doc, selection, dest]);
  }
  matchPair(js, file('repeat.mjs'));
  const api = await moduleAt(js);
  const native = file('native');
  f.run('rustc', 'rustc', ['--edition=2024', '--cfg', 'native_oracle', '-C', 'overflow-checks=on', source, '-o', native]);
  f.run('native', native, []);
  if (control) {
    assert.deepEqual([api.sample(false), api.sample(true)], values);
  } else {
    const driver = join(root, 'tools/aeneas_finite_vector_native.rs');
    f.run('driver', 'rustc', ['--edition=2024', '-C', 'overflow-checks=on', driver, '-o', file('observe')]);
    const rows = f.run('rows', file('observe'), []);
    const bindings = save(file('bindings.json'), {owned_collections: true, export_only: names});
    copyFileSync(runtime, file('scalar.mjs'));
    const legacy = file('legacy.mjs');
    f.run('legacy', legacyReference(bin), [llbc, legacy, bindings]);
    f.receipt.result = check(api, rows);
    assert.deepEqual(check(await moduleAt(legacy), rows), f.receipt.result);
  }
  f.receipt.source = hash(source);
  f.receipt.hashes = Object.fromEntries(['Bound.llbc', 'Raw.lean', 'Bound.lean', 'Probe.lean', 'Write.lean',
    'Unit.lean', 'unit.json', 'selection.json', 'header.json', 'aeneas.mjs', 'aeneas.d.mts',
    ...(control ? [] : ['bindings.json', 'legacy.mjs', 'legacy.d.mts', 'rows.stdout', 'scalar.mjs'])]
    .map(n => [n, hash(file(n))]));
  f.receipt.complete = true;
  f.save();
  console.log('Aeneas private vector', entry, values);
}
await exercise(base, 'llbc_private_vector_observation_fixture', false);
await exercise(join(base, 'control'), 'aeneas_finite_vector_control', true);
