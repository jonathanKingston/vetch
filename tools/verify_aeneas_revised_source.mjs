// Joint, unmodified mount + unmount extraction. Unlike the individual
// dependency probes, neither module nor callback bodies may be made opaque.
import assert from 'node:assert/strict';
import { spawnSync } from 'node:child_process';
import { createHash } from 'node:crypto';
import { mkdirSync, readFileSync, writeFileSync } from 'node:fs';
import { join, resolve } from 'node:path';
import { fileURLToPath } from 'node:url';
import {parseChecked} from './aeneas_callback_projection.mjs';
import {requireProcessSuccess} from './lean_rejection.mjs';
import {browserWitness} from './aeneas_browser_witness.mjs';

const root = fileURLToPath(new URL('..', import.meta.url));
// Match the separately built scalar-unit-emit binary. Keep all witnesses,
// rejection controls and exact LLBC parity checks enabled in all modes.
const args = process.argv.slice(2);
const full = args[0] === '--full-input';
if (full) args.shift();
const feature = ['--compact-dispatch', '--compact-control'].includes(args[0])
  ? args.shift().slice(2) : null;
const features = feature ? ['--features', 'backend-js/' + feature] : [];
const [stage,bundle,lean,target,modules=join(root,'node_modules')] = args.map(p=>resolve(p));
const out = join(stage,full?'functional-full':'functional-app');
mkdirSync(out);
const file = name => join(out,name);
const read = path => readFileSync(path);
const stamp = path => createHash('sha256').update(read(path)).digest('hex');
const write = (path,data) => writeFileSync(path,data,{flag:'wx'});
const scoped = full ? join(stage,'todo-dom.llbc') : join(stage,'revised-full-source','todo-dom.llbc');
const bindings = join(stage,'dom-bindings.json');
const inputs = [scoped,bindings].map(stamp);
const original = parseChecked(read(scoped));
if (full) assert(read(scoped).equals(Buffer.from(JSON.stringify(original))), 'lossy full Charon input');
const env = {...process.env, ELAN_TOOLCHAIN:read(join(root,'lean-toolchain')).toString().trim()};
delete env.ORDERED_REMOVAL_WITNESS;
delete env.AENEAS_NAMED_SITES;
delete env.AENEAS_APP_ROLES;

function run(label, cwd, bin, args, extra={}, negative=false) {
  const result = spawnSync(bin,args,{cwd,encoding:'utf8',timeout:300_000,maxBuffer:8*1024*1024,
    env:{...env,...extra}});
  write(file(label+'.log'),String(result.stdout)+'\n'+String(result.stderr));
  if (negative) return result;
  if (result.status!==0) console.error(result.stdout,result.stderr);
  requireProcessSuccess(result,label);
  return result;
}
const rust = (label,name,extra)=>{
  const result = run(label,root,'cargo',['test','--locked',...features,'--manifest-path','emitter/Cargo.toml',
    '--target-dir',target,'--lib',name,'--','--exact','--ignored'],{
      LLBC_REVISED_TODO_HOSTS:bindings,AENEAS_NAMED_INPUT:scoped,...extra});
  assert.match(result.stdout,/test result: ok\. 1 passed; 0 failed/);
};
rust('named','llbc_unit::aeneas_callbacks::checked_named_extraction',{AENEAS_NAMED_PLAN:file('named.json')});
rust('patterns','scalar_core::owned_text::prefix::aeneas::exact_borrowed_patterns',
  {AENEAS_PATTERN_PLAN:file('patterns.json')});
const {checkArtifacts, baseline, namedHash, roleHash, scheduleHash, declarationSelection} =
  browserWitness({original, out, root, full, bundle, lean, run, env});
// Use the same original Charon closure for the live storage and host plan.
// Recheck all inputs around assembly, including both compiled Lean modules.
function checkInputs() {
  assert.deepEqual([scoped,bindings].map(stamp),inputs);
  checkArtifacts();
}
checkInputs();
rust('assemble','llbc_unit::aeneas_app::emit_scoped_application',{AENEAS_APP_CHECKED:out});
checkInputs();
const llbc = env.LLBC_REVISED_BROWSER_OUTPUT || join(stage,'revised-app');
const browser = full ? (env.AENEAS_REVISED_FULL_OUTPUT || join(stage,'revised-functional-full'))
  : (env.AENEAS_REVISED_BROWSER_OUTPUT || join(stage,'revised-functional'));
if (full) {
  const comparison = parseChecked(read(join(llbc,'build.json')));
  assert.equal(comparison.complete,true);
  assert.equal(comparison.frontend,'llbc');
  assert.deepEqual([comparison.source,comparison.bindings],inputs,'different LLBC program or bindings');
}
const hashes = {};
for (const name of ['todo-dom.mjs','todo-dom.d.mts']) {
  const first = read(file('first-app/'+name));
  assert(first.equals(read(file('repeat-app/'+name))),name+' differs on repeat');
  assert(first.equals(read(join(llbc,'dist',name))),name+' differs from independent LLBC build');
  hashes[name] = stamp(file('first-app/'+name));
}
const fixture = run('browser-stage',root,process.execPath,[join(root,'tools/verify_revised_app.mjs'),
  '--checked-functional',out,file('TodoDom.lean'),bindings,join(stage,'dist'),browser,modules]);
checkInputs();
for (const [name,hash] of Object.entries(hashes)) assert.equal(stamp(join(browser,'dist',name)),hash);
const receipt = {original:inputs[0],bindings:inputs[1],projection:baseline[0],source:baseline[1],
  object:baseline[2],callbacks:baseline[3],namedObject:namedHash,roles:roleHash,teardown:scheduleHash,hashes};
if (full) {
  assert.deepEqual(read(file('declaration-selection.json')),Buffer.from(JSON.stringify(declarationSelection)));
  receipt.declarationSelection = declarationSelection;
}
write(file('receipt.json'),JSON.stringify(receipt,null,2)+'\n');
write(join(browser,'receipt.json'),read(file('receipt.json')));
console.log('Aeneas revised whole-source extraction passed both roots, seven callback targets, JSON source and loop controls.');
console.log('Revised checked roles, rejection controls, repeat and LLBC byte parity passed.',fixture.stdout.trim());
