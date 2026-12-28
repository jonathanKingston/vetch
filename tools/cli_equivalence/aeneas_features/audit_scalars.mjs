// Explicit audit profiles for whole scalar modules and single exports.
// Share immutable extraction. Check every selected document independently.
import assert from 'node:assert/strict';
import {createHash} from 'node:crypto';
import {copyFileSync, mkdirSync} from 'node:fs';
import {join, resolve} from 'node:path';
import {requireClosedCompletion} from '../../aeneas_completion.mjs';
import {functionalFixture} from '../../aeneas_functional_fixture.mjs';
import {Contracts, artifacts, hash, load, matchPair, moduleAt, read, root, run, save, success}
  from '../../cli_parity/checks.mjs';
import {observe} from '../module_link/vectors.mjs';
import {linkMethods, methodProfile, requireGuard} from './audit_methods.mjs';
import {target64} from '../../aeneas_target64_fixture.mjs';
import {checkViews, sliceMode} from './audit_views.mjs';
import {checkGenericSelection, genericProfile, genericRows} from './audit_generics.mjs';
import {checkLayouts, detached, nominalProfiles} from './audit_nominal.mjs';
import {extractIntegers, integerProfile, integers} from './audit_selected.mjs';
import {checkEnumKernel, checkEnumSelection, enumProfile} from './audit_enums.mjs';
import {nativeRows} from './native_scalars.mjs';

assert.equal(process.argv.length, 7, 'expected INPUT BUNDLE CLEAN_BUILD CLI_WORK NEW_DIRECTORY');
const id = process.argv[2];
const enums = ['numeric_enum', 'try_from_enum'].includes(id);
const profiles = {
  numeric_enum: [4, []], try_from_enum: [2, []],
  signed_float: [13, [], true],
  generics: [14, [], false, ['bare']],
  empty_record_fixture: [7, [], false, ['owned']],
  record_value_fixture: [3, [], false, ['owned']],
  aeneas_slice_type_guards: [5, [], true],
  call_frontend_fixture: [4, []], branching: [7, []],
  byte_index: [1, []], guard_order: [4, []],
  wrapping_checked: [23, []],
  scalar_conformance: [26, [], true, ['owned']],
  checked_add: [1, []], unit_fixture: [3, []], bit_ops: [19, ['--word-bits']], generated_scalars: [20, []]
};
assert(Object.hasOwn(profiles, id));
const [count, flags, singles = false, policies = ['bare', 'owned']] = profiles[id];
const [bundle, build, work, out] = process.argv.slice(3).map(p => resolve(p));
const stage = join(build, 'stage');
const scalar = join(stage, 'scalar.mjs');
const oracle = join(build, 'target-reference/debug/llbc-emit-js');
const emitter = join(build, 'target/debug/scalar-unit-emit');
const identity = () => ({
  oracle: hash(oracle), compiler: hash(emitter), translator: hash(join(bundle, 'aeneas')), scalar: hash(scalar),
  charon: hash(join(bundle, 'charon')), exporter: hash(join(stage, 'ExportAeneasScalar.olean'))
});
const initial = identity();
assert.deepEqual(initial, load(join(build, 'replay/report.json')).identities);
const controls = load(join(build, 'controls/checked.json'));
assert.equal(controls.report, hash(join(build, 'replay/report.json')));
assert.deepEqual(controls.rejected, ['source_eq0', 'json_matches', 'callee_eq1']);
const original = join(work, 'inventory');
const history = load(join(original, 'audit.json'));
assert.equal(createHash('sha256').update(JSON.stringify(history)).digest('hex'),
  '9dff05e37f0140ea27026f017ef61f5350b5c75176e7084a078011b31a4765c2');
const list = join(import.meta.dirname, '../inventory/audit.jsonl');
assert.equal(hash(list), '412ff9abcca53dc9326d3f1f89fb8502cc2993bb9e25e44c066883ce822786ff');
const row = read(list).trim().split('\n').map(JSON.parse).find(r => r.name === id);
const prev = join(original, 'audit-' + id);
const input = row.original ? join(work, 'reference/tools', id + '.rs') : join(prev, 'input.rs');
if (row.original) assert.equal(hash(input), row.original);
else assert.equal(read(input), row.rust);

mkdirSync(out);
const file = name => join(out, name);
const f = functionalFixture({root, stage, bundle, out, lean: 'lean'});
const rust = save(file('input.rs'), read(input));
const partial = id === 'signed_float';
const included = mode => !partial || integers.includes(mode.split('.')[0]);
const settings = row.cases.filter(([mode]) => included(mode));
const omitted = row.cases.filter(([mode]) => !included(mode));
assert.equal(omitted.length, partial ? 36 : 0);
const stems = [...new Set(settings.map(([mode]) => mode.split('.')[0]))];
const names = singles ? stems : stems.slice(1);
assert.equal(names.length, count);
assert.equal(stems.includes('module'), !singles);
if (!singles) assert.equal(stems[0], 'module');
assert.deepEqual(settings, stems.flatMap(s => policies.map(policy => [s + '.' + policy])));
const bindings = history.filter(([key]) => key.startsWith('audit/' + id + '/') && included(key.split('/')[2]));
assert.deepEqual(bindings.map(([key]) => key), settings.map(([mode]) => 'audit/' + id + '/' + mode));
const generic = id === 'generics' ? genericRows(f, file, names, rust) : null;
const rows = generic?.rows ?? nativeRows(f, file, read(rust), names, id);
copyFileSync(scalar, file('scalar.mjs'));
const types = new Contracts(out);

const src = partial ? extractIntegers(f, file, bundle, rust, names) : f.extract('Probe', 'AuditSource', rust, false, id);
const llbc = file(partial ? 'Full.llbc' : 'Probe.llbc');
assert.equal(src.rust, hash(input));
const nominal = nominalProfiles(id, f, file, bundle, src);
const methods = id === 'wrapping_checked' ? linkMethods(f, file) : null;
const moduleName = methods ? 'Linked' : 'Probe';
if (!methods) assert.doesNotMatch(read(file('Probe.lean')), /^\s*(?:axiom|opaque)\s|\b(?:sorry|admit|sorryAx)\b/m);
const select = stem => stem === 'module' ? names : [stem];
const roots = stem => select(stem).map(n => 'AuditSource.' + n);
const sized = partial || ['byte_index', 'guard_order', 'aeneas_slice_type_guards'].includes(id);
const target = sized ? target64(f, file, moduleName) : null;
const privateCalls = {
  call_frontend_fixture: {
    module: ['subtract', 'checked_unit', 'consume'], calculate: ['subtract', 'checked_unit', 'consume'],
    even: ['odd'], odd: ['even']
  },
  branching: {
    module: ['rhs', 'Visits.subject'], both: ['rhs'], either: ['rhs'], classify: ['Visits.subject']
  }
};
const profilesByRoot = stems.map(stem => {
  if (enums) return enumProfile(id, stem);
  if (partial) return integerProfile(stem, target);
  if (nominal) return nominal(stem);
  if (stem === 'bytes' && id === 'aeneas_slice_type_guards')
    return {emit: [], export: target.flags, source: target.artifacts, header: target.header, helpers: []};
  if (generic) return genericProfile(stem);
  if (methods) return methodProfile(stem, methods);
  if (target) return sliceMode(stem, names, target);
  return {export: flags, emit: flags, helpers: privateCalls[id]?.[stem] ?? []};
});
const requests = stems.map((stem, i) =>
  f.exportArgs(moduleName, roots(stem), 'Part' + i, profilesByRoot[i].export).slice(3));
f.run('export', 'lean', ['-j1', '-DwarningAsError=true', '--run', join(root, 'proof/RunAeneasScalar.lean'),
  '--batch', moduleName, save(file('requests.json'), requests), file('outcomes.json')], undefined, out, 240000);
assert.deepEqual(load(file('outcomes.json')), stems.map(() => ({exit_code: 0, error: ''})));

const cases = {}, proofs = {};
let comparisons = 0;
for (const [i, stem] of stems.entries()) {
  const base = 'Part' + i;
  const doc = file(base + '.json'), cert = file(base + '.lean');
  const selected = select(stem);
  const profile = profilesByRoot[i];
  const readUnit = (doc, mode) => {
    const raw = load(doc);
    if (!mode.field) return raw;
    assert.deepEqual(Object.keys(raw), [mode.field]);
    if (mode.field !== 'aeneas_enum_results') assert.deepEqual(raw[mode.field].source_target, (methods ?? target).header);
    return raw[mode.field];
  };
  const unit = readUnit(doc, profile);
  if (profile.header) assert.deepEqual(unit.source_target, profile.header);
  const helpers = profile.helpers.map(n => n.startsWith('_closedInstance') ? n : 'AuditSource.' + n);
  const declarations = [...roots(stem), ...helpers];
  assert.deepEqual(unit.functions.map(fn => fn.name), declarations);
  if (i && !singles) {
    const all = readUnit(file('Part0.json'), profilesByRoot[0]);
    const matches = declarations.map(name => all.functions.find(fn => fn.name === name));
    if (enums) checkEnumSelection(stem, unit, all, matches);
    else if (nominal) checkLayouts(unit, all, matches);
    else if (generic) checkGenericSelection(stem, unit, all, matches);
    else {
      if (unit.records) assert.deepEqual(unit.records, all.records);
      assert.deepEqual(unit.functions, matches);
    }
  }
  const kernel = f.invoke('kernel-' + i, 'lean', [...f.kernel, cert], undefined, out, 240000);
  const ledger = requireClosedCompletion(kernel, read(cert), stem, declarations.length);
  if (enums) checkEnumKernel(kernel, read(cert), unit, id, stem);
  requireGuard(read(cert), ledger, selected);
  for (const [, list] of ledger.matchAll(/depends on axioms: \[([^\]]*)\]/g))
    assert(list.split(',').every(a => ['propext', 'Classical.choice', 'Quot.sound'].includes(a.trim())));
  const manifest = save(file(base + '-selection.json'), {roots: roots(stem),
    exports: selected.map((name, index) => ({name, function: index})), boundary: 'checked_rust_scalars',
    ...(profile.source ? {source_artifacts: profile.source} : {})});
  const output = file(base + '.mjs');
  const repeat = file(base + '-repeat.mjs');
  for (const dest of [output, repeat])
    success(run(emitter, ['aeneas', doc, manifest, dest, ...profile.emit], {PATH: ''}), base);
  matchPair(output, repeat);
  proofs[stem] = {roots: selected, declarations, flags: profile.emit, document: hash(doc), certificate: hash(cert), manifest: hash(manifest),
    candidate: artifacts(output)};
  const b = await moduleAt(output);
  const surface = await types.surface(output, selected);
  for (const [key, digest, reference] of bindings.slice(i * policies.length, (i + 1) * policies.length)) {
    const mode = key.split('/')[2];
    const config = file(mode + '.json');
    copyFileSync(join(prev, mode + '.json'), config);
    assert.equal(hash(config), digest);
    assert.deepEqual(load(config), {owned_collections: mode.endsWith('.owned'),
      ...(stem === 'module' ? {} : {export_only: selected})});
    const js = file(mode + '.mjs');
    const result = run(oracle, [llbc, js, config], {PATH: ''});
    assert.equal(success(result, key), '');
    assert.equal(result.stderr, '');
    assert.equal(hash(config), digest);
    assert.equal(hash(llbc), src.llbc);
    assert.deepEqual(artifacts(js).map(a => a.sha256), [reference.js, reference.ts]);
    types.compare(await types.surface(js, selected), surface, Object.fromEntries(selected.map(n => [n, n])));
    const a = await moduleAt(js);
    if (nominal) {
      detached(a, selected);
      detached(b, selected);
    }
    if (generic && stem === 'module') {
      generic.verify(a);
      generic.verify(b);
    }
    let n = 0;
    for (const name of selected) for (const {args, expected} of rows.get(name)) {
      assert.deepEqual(observe(a[name], args), expected, key);
      assert.deepEqual(observe(b[name], args), expected, key);
      n++;
    }
    comparisons += n;
    cases[key] = {bindings: digest, reference, stem, comparisons: n,
      ...(target ? {live: checkViews(a, b)} : {})};
  }
}
types.check();
assert.deepEqual(identity(), initial);
assert.equal(Object.keys(cases).length, settings.length);
assert.equal(comparisons, policies.length * (singles ? 1 : 2) * [...rows.values()].reduce((n, calls) => n + calls.length, 0));
Object.assign(f.receipt, {identities: initial, extraction: src, cases, proofs, comparisons, omitted,
  native: hash(file('answers.stdout')), complete: true});
f.save();
console.log(id, Object.keys(cases).length, 'commands', stems.length, 'proofs', comparisons, 'comparisons');
