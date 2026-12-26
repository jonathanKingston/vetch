// Preserve each original single-export request. A module comparison alone
// cannot catch an extra public helper or an unchecked private dependency.
import assert from 'node:assert/strict';
import {mkdirSync} from 'node:fs';
import {join, resolve} from 'node:path';
import {fixture} from './audit_fixture.mjs';
import {checkedSuite} from './audit_checked.mjs';
import {falseClaim} from '../../aeneas_certificate.mjs';
import {requireClosedCompletion} from '../../aeneas_completion.mjs';
import {target64} from '../../aeneas_target64_fixture.mjs';
import * as vectors from '../../aeneas_finite_vector_cases.mjs';
import * as text from '../../aeneas_owned_literals_cases.mjs';
import * as projection from '../../aeneas_owned_projection_cases.mjs';
import {hash, load, matchPair, read, run, save, success} from '../../cli_parity/checks.mjs';

assert.equal(process.argv.length, 7, 'expected INPUT BUNDLE CLEAN_BUILD CLI_WORK NEW_DIRECTORY');
const id = process.argv[2];
const [bundle, build, work, out] = process.argv.slice(3).map(p => resolve(p));
const roles = new Map([
  ['llbc_private_vector_observation_fixture', [vectors, 'finite_vector_check', 'Bound', ['ordinary', 'prior']]],
  ['llbc_owned_text_fixture', [text, 'owned_literals', 'Owned', ['ordinary', 'other']]],
  ['llbc_app_drop_witness_fixture', [projection, 'owned_projection', 'Projection', []]]
]);
assert(roles.has(id));
const [suite, script, source, negatives] = roles.get(id);
const ctx = fixture(id, bundle, build, work, out);
const {f, file, rust, proofs, compare, install, emitter} = ctx;
const {path, report} = checkedSuite(ctx, bundle, script, negatives, {
  runtime: suite !== projection, control: suite === vectors
});
const llbc = path(source + '.llbc');
assert.equal(report.extraction?.rust ?? report.source, hash(rust));
assert.equal(report.hashes[source + '.llbc'], hash(llbc));
const targets = new Map([['module', path('aeneas.mjs')]]);
proofs.module = {report: hash(path('report.json')), result: report.result,
  stricterLateRefusals: report.stricterLateRefusals ?? 0};

if (suite === vectors) {
  proofs.module.control = hash(path('control/report.json'));
  targets.set('observe', path('aeneas.mjs'));
} else {
  // Kernel-check the same authenticated module in the selector directory.
  for (const suffix of ['.llbc', '.lean']) install(path(source + suffix), file(source + suffix));
  f.run('source', 'lean', [...f.kernel, '-o', file(source + '.olean'), file(source + '.lean')]);
  const target = target64(f, file, source);
  assert.deepEqual(target.header, load(path('header.json')));
  const modes = suite === text ? ['--borrowed-text', '--owned-literals'] :
    ['--private-product-results', '--private-vector-parameters', '--private-enum-parameters', '--private-optional-u32'];
  const flags = suite === text ? [] : ['--owned-projections'];
  const envelope = suite === text ? 'aeneas_owned_literals' : 'private_aeneas_result';
  const ns = suite === text ? 'Texts.' : 'Projected.';
  for (const name of suite.names) {
    if (name === 'retain_task_drop') {
      // A unit-only release has no projection. It uses its own checked role.
      const single = checkedSuite(ctx, bundle, 'consumed', [], {runtime: false});
      assert.equal(single.report.extraction.rust, hash(rust));
      assert.equal(single.report.extraction.llbc, hash(single.path('Consumed.llbc')));
      proofs[name] = {report: hash(single.path('report.json')), result: single.report.result};
      targets.set(name, single.path('aeneas.mjs'));
      continue;
    }
    const roots = [ns + name];
    f.run('export-' + name, 'lean', f.exportArgs(source, roots, name, [...target.flags, ...modes]));
    const doc = file(name + '.json'), cert = file(name + '.lean');
    const unit = load(doc)[envelope];
    assert.deepEqual(unit.source_target, target.header);
    const declarations = unit.functions.map(fn => fn.name);
    assert.deepEqual(declarations, name === 'into_record' ? [...roots, ns + 'make'] : roots);
    const result = f.invoke('kernel-' + name, 'lean', [...f.kernel, cert]);
    const ledger = requireClosedCompletion(result, read(cert), name, declarations.length);
    for (const [, list] of ledger.matchAll(/depends on axioms: \[([^\]]*)\]/g))
      assert(list.split(',').every(a => ['propext', 'Classical.choice', 'Quot.sound'].includes(a.trim())));
    const dir = file('changed-' + name);
    mkdirSync(dir);
    save(join(dir, name + '.json'), read(doc) + ' ');
    const stale = save(join(dir, 'Stale.lean'), read(cert));
    falseClaim(f.invoke('stale-' + name, 'lean', [...f.kernel, stale]), name, stale, 'json_matches');
    const manifest = save(file(name + '-selection.json'), {roots, exports: [{name, function: 0}],
      boundary: 'checked_rust_text', source_artifacts: target.artifacts});
    const js = file(name + '.mjs'), repeat = file(name + '-repeat.mjs');
    for (const dest of [js, repeat]) success(run(emitter, ['aeneas', doc, manifest, dest, ...flags], {PATH: ''}), name);
    matchPair(js, repeat);
    proofs[name] = {declarations, document: hash(doc), certificate: hash(cert), manifest: hash(manifest)};
    targets.set(name, js);
  }
}

const native = read(path('rows.stdout'));
await compare(llbc, suite.names, targets, (api, legacy) => {
  assert.deepEqual(suite.check(api, native), report.result);
  suite.lateInvalid?.(api, legacy);
});
