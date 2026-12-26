// Source driver for the private, ordered teardown role. Charon keeps unrelated
// bodies in its function table even for --start-from. Making the unreachable
// JSON module opaque avoids a prepass over it. The kernel-side dependency
// allowlist refuses any reachable opaque call beyond the three known imports.
import assert from 'node:assert/strict';
import { spawnSync } from 'node:child_process';
import { createHash } from 'node:crypto';
import { delimiter, join, resolve } from 'node:path';
import { fileURLToPath } from 'node:url';
import { mkdirSync, readFileSync, writeFileSync } from 'node:fs';
import { requireKernelFalseClaim, requireLeanSuccess, requireProcessSuccess } from './lean_rejection.mjs';

const root = fileURLToPath(new URL('..', import.meta.url));
const [stage, bundle, lean, target] = process.argv.slice(2).map(p => resolve(p));
const proof = join(root, 'proof', 'AeneasOrderedRemoval.lean');
const dir = join(stage, 'functional-removal');
const llbc = join(stage, 'todo-dom.llbc');
const bindings = join(stage, 'dom-bindings.json');
const scoped = join(stage, 'revised-teardown-source', 'todo-dom.llbc');
const witness = join(dir, 'schedule.json');
const read = p => readFileSync(p);
const write = (p, s) => writeFileSync(p, s, { flag:'wx' });
const stamp = p => createHash('sha256').update(read(p)).digest('hex');
const env = { ...process.env, ELAN_TOOLCHAIN:read(join(root, 'lean-toolchain')).toString().trim() };
delete env.ORDERED_REMOVAL_WITNESS;

function invoke(label, bin, args, cwd, more = {}) {
  const result = spawnSync(bin, args, {
    encoding:'utf8', cwd, env:{ ...env, ...more }, timeout:300_000, maxBuffer:8 * 1024 * 1024,
  });
  write(join(dir, label + '.log'), String(result.stdout) + '\n' + String(result.stderr));
  return result;
}
function pass(label, ...args) {
  const result = invoke(label, ...args);
  if (result.status !== 0) console.error(result.stdout, result.stderr);
  return requireProcessSuccess(result, label);
}

mkdirSync(dir);
for (const p of [llbc, scoped]) {
  const doc = JSON.parse(read(p));
  assert.equal(doc.has_errors, false);
  assert.equal(doc.charon_version, '0.1.343');
  assert.equal(doc.translated.crate_name, 'todomvc');
  assert.equal(doc.translated.preset, 'Aeneas');
}
const baseline = [llbc, bindings, scoped, proof].map(stamp);
function regenerate(label) {
  const out = join(dir, label);
  mkdirSync(out);
  const log = pass(label, join(bundle,'aeneas'), ['-backend','lean',scoped,'-dest',out,
    '-namespace','TodoMvcModel','-no-progress-bar'], out);
  assert.doesNotMatch(log, /generated the partial file|could not translate|ignoring the body/i);
  const text = read(join(out,'Todo-dom.lean'));
  assert.doesNotMatch(text.toString(), /\bsorry(?:Ax)?\b|\badmit\b/);
  return text;
}
const generated = regenerate('first');
assert.deepEqual(regenerate('repeat'), generated);
const flags = ['-j1','-M8192','-DElab.async=false','-DwarningAsError=true'];
const source = join(dir,'TodoDom.lean');
function compile(label, cwd, input) {
  write(join(cwd,'TodoDom.lean'), input);
  pass(label, lean, [...flags, '-o','TodoDom.olean','TodoDom.lean'], cwd);
}
compile('module', dir, generated);
const moduleFile = join(dir,'TodoDom.olean');
const modules = [source,moduleFile].map(stamp);
function check(label, cwd, candidate) {
  const result = invoke(label, lean, [...flags,'--root='+join(root,'proof'),proof], cwd, {
    LEAN_PATH:[cwd, env.LEAN_PATH].filter(Boolean).join(delimiter),
    ...(candidate ? { ORDERED_REMOVAL_WITNESS:candidate } : {}),
  });
  if (result.status !== 0 && !label.startsWith('reject-')) console.error(result.stdout,result.stderr);
  return result;
}
const extracted = check('source-callees',dir);
requireLeanSuccess(extracted,'ordered source','ordered-removal {');
const line = /^ordered-removal (\{[^\n]*\})\n$/.exec(extracted.stdout);
assert(line, 'missing unique ordered schedule');
write(witness,line[1]);
const checked = check('proof-bytes',dir,witness);
requireLeanSuccess(checked,'ordered byte equality','ordered-removal bytes checked');
assert.equal(read(witness).toString(),line[1]);

const forged = join(dir,'forged.json');
write(forged, line[1] + ' '); // Identical JSON value, different bytes.
requireKernelFalseClaim(check('reject-bytes',dir,forged),'forged schedule bytes');
for (const [label,from,to] of [
  ['stale-app','unlisten app1 root','unlisten app root'],
  ['wrong-index','app.listeners 0#usize','app.listeners 1#usize'],
]) {
  const out = join(dir,label);
  mkdirSync(out);
  const original = generated.toString();
  assert.equal(original.split(from).length,2);
  compile('compile-'+label,out,original.replace(from,to));
  const failure = requireKernelFalseClaim(check('reject-'+label,out,witness),label);
  assert.match(failure,/AeneasOrderedRemoval.lean:/);
}
assert.deepEqual([llbc, bindings, scoped, proof].map(stamp),baseline);
assert.deepEqual([source,moduleFile].map(stamp),modules);
assert.deepEqual(read(witness),Buffer.from(line[1]));
const output = pass('rust','cargo',['test','--locked','--manifest-path','emitter/Cargo.toml',
  '--target-dir',target,'--lib','llbc_unit::aeneas_ordered::functional_teardown_from_checked_schedule',
  '--','--exact','--ignored'],root,{
    LLBC_REVISED_TODO:llbc, LLBC_REVISED_TODO_HOSTS:bindings, AENEAS_ORDERED_REPLAY:dir,
});
assert.match(output,/test result: ok\. 1 passed; 0 failed/);
const artifacts = {};
for (const ext of ['mjs','d.mts']) {
  const file = join(dir,'unmount.'+ext);
  // These precise bytes already ran the production differential and strict TS.
  assert.deepEqual(read(file), read(join(stage,'revised-ordered-removal','shared.'+ext)));
  artifacts[ext] = stamp(file);
}
write(join(dir,'receipt.json'), JSON.stringify({
  llbc:baseline[0],bindings:baseline[1],scoped:baseline[2],proof:baseline[3],
  source:modules[0],object:modules[1],schedule:stamp(witness),artifacts,
},null,2)+'\n');
console.log('Revised Aeneas teardown checked source, callees, bytes, three Lean refusals, five live refusals and repeated Oxc outputs',artifacts);
