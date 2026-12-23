// Link the test harness with exactly the ordinary adapter dependencies.
// No extra executable or entry point is added to the command package.
import assert from 'node:assert/strict';
import {mkdirSync} from 'node:fs';
import {dirname, join, resolve} from 'node:path';
import {hash, load, read, run, save, success} from '../../cli_parity/checks.mjs';

assert.equal(process.argv.length, 8, 'expected BUILD PACKAGE DOCUMENT MANIFEST GUARD_EVIDENCE NEW_DIRECTORY');
const [build, pkg, unit, manifest, guards, out] = process.argv.slice(2).map(p => resolve(p));
mkdirSync(out);
const expected = load(join(pkg, 'package.json')).build.ordinary.inputs;
const args = ['--edition=2024', '--test', '-Dwarnings', 'emitter/src/shared_cli.rs'];
const deps = new Set(), found = {};
for (const line of read(join(build, 'baseline.jsonl')).trim().split('\n')) {
  const a = JSON.parse(line);
  if (a.reason !== 'compiler-artifact') continue;
  for (const path of a.filenames) {
    deps.add(dirname(path));
    const name = a.target.name;
    if (!Object.hasOwn(expected, name) || !/\.(rlib|rmeta)$/.test(path)) continue;
    if (path.endsWith('.rlib')) found[name] = hash(path);
    args.push('--extern', name + '=' + path);
  }
}
assert.deepEqual(found, expected);
const test = join(out, 'adapter-test');
success(run('rustc', [...args, ...[...deps].map(d => '-Ldependency=' + d), '-o', test]), 'test adapter');
const name = 'profiles::tests::extracted_loop_add_only';
function control(doc, spec, count) {
  const selected = load(spec);
  const helpers = load(doc).functions.slice(selected.roots.length);
  assert.equal(helpers.length, count);
  assert(helpers.every(fn => fn.body[0] === 'loop'));
  const log = success(run(test, ['--ignored', '--exact', name],
    {VETCH_BOUNDED_DOCUMENT: doc, VETCH_BOUNDED_MANIFEST: spec}), 'bounded restrictions');
  assert(log.includes('test ' + name + ' ... ok'));
  return {log, unit: hash(doc), manifest: hash(spec), helpers: helpers.map(f => f.name)};
}

const file = name => join(guards, name);
const receipt = load(file('report.json'));
assert.equal(receipt.complete, true);
assert.equal(receipt.policy, 'bytes64');
assert.equal(receipt.names.length, 4);
assert.equal(receipt.identity.input, hash(file('Probe.llbc')));
assert.equal(receipt.hashes.source, hash(file('Probe.lean')));
assert.equal(receipt.hashes.document, hash(file('unit.json')));
const selection = save(join(out, 'guard-selection.json'), {
  roots: receipt.names, exports: receipt.names.map((name, i) => ({name: name.slice('AuditSource.'.length), function: i})),
  boundary: 'checked_rust_scalars',
  source_artifacts: {module_name: 'Probe', llbc: read(file('Probe.llbc')), lean_module: read(file('Probe.lean'))},
});
const scanner = control(unit, manifest, 1);
const scalar = control(file('unit.json'), selection, 2);
save(join(out, 'checked.json'), {scanner, scalar, inputs: found});
console.log('Original add-only profile, product and scalar loops, three private subtractions checked');
