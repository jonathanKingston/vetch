// Check a selected public root from the full, unchanged loop fixture.
// The same selection is passed to both packaged compilers in the comparison.
import {legacyReference} from './aeneas_legacy_reference.mjs';
import assert from 'node:assert/strict';
import {copyFileSync,mkdirSync,readFileSync} from 'node:fs';
import {join,resolve} from 'node:path';
import {functionalFixture} from './aeneas_functional_fixture.mjs';
import {checkLoopExits,selectLoopExits} from './aeneas_outer_break.mjs';
import {check,names,input,expected} from './aeneas_outer_break_cases.mjs';
import {requireClosedCompletion} from './aeneas_completion.mjs';
import {requireLeanSuccess} from './lean_rejection.mjs';
import {falseClaim} from './aeneas_certificate.mjs';
import {forgeLoopCertificate,withoutLoopSourceProofs} from './loop_certificate.mjs';
import {absent,hash,load,matchPair,moduleAt,pair,read,root,save} from './cli_parity/checks.mjs';

assert.equal(process.argv.length,8);
const [stage,bundle,bin,out,runtime,original]=process.argv.slice(2).map(p=>resolve(p));
const file=name=>join(out,name);
mkdirSync(out);
const f=functionalFixture({root,stage,bundle,out,lean:'lean',integrated:true});
const full=file('Full.llbc'), selected=file('Selected.llbc');
copyFileSync(original,full);
const bytes=readFileSync(full);
const view=selectLoopExits(bytes,names);
checkLoopExits(bytes,names,view);
const [{len}]=view.changes;
const [id]=view.witness.roots;
assert.deepEqual(view.changes,[{id:view.witness.roots[0],len,added:1}]);

save(file('selection.json'),{witness:view.witness,changes:view.changes});
save(selected,view.projected.toString());
function changed(b,mutate) {
  const doc=JSON.parse(b);
  const body=doc.translated.fun_decls[id].Ok.body.Structured;
  const nodes=[];
  function visit(block) {
    for(const s of block.statements) {
      nodes.push(s);
      if(s.kind.Loop)visit(s.kind.Loop);
      for(const a of s.kind.Switch?.branches??[])visit(a);
    }
  }
  visit(body.body);
  mutate(body,nodes);
  const result=Buffer.from(JSON.stringify(doc));
  assert(!result.equals(b));
  return result;
}
assert.throws(()=>checkLoopExits(bytes,names,{...view,changes:[]}),/exit layout mismatch/);
assert.throws(()=>checkLoopExits(bytes,names,{...view,witness:{...view.witness,roots:[]}}),/selection witness mismatch/);
for(const mutate of [
  (_,nodes)=>{nodes.find(s=>s.kind.Assign?.[0]?.kind.Local===len).kind.Assign[1].Use[0].Const.Untagged.kind.Integer.Unsigned[1]='17';},
  (_,nodes)=>nodes.find(s=>s.kind.Switch?.data.scrutinee.Value?.Move?.kind.Local===len).kind.Switch.branches.reverse(),
  (_,nodes)=>nodes.find(s=>s.kind.StorageDead===len).kind.StorageDead--,
  (_,nodes)=>nodes.find(s=>s.kind.StorageLive===len).kind.StorageLive--,
  body=>body.locals.locals.pop(),
])assert.throws(()=>checkLoopExits(bytes,names,{...view,projected:changed(view.projected,mutate)}),/projected control mismatch/);
assert.throws(()=>selectLoopExits(changed(bytes,(_,nodes)=>{
  nodes.find(s=>s.kind.StorageLive===0).kind.StorageLive=len;
}),names),/original local out of range/);
for(const mutate of [
  (_,nodes)=>{nodes.find(s=>s.kind.Break===1).kind.Break=2;},
  (_,nodes)=>{nodes.find(s=>s.kind.Continue===1).kind.Continue=2;},
  (_,nodes)=>{nodes.find(s=>s.kind.Continue===0).kind='Return';},
  (_,nodes)=>{nodes.filter(s=>s.kind.Loop)[1].kind.Loop.statements.length=0;},
])assert.throws(()=>selectLoopExits(changed(bytes,mutate),names),/expected an outer break|unsupported outer break scope/);

function recheck() {
  assert.equal(hash(original),view.witness.input);
  assert.equal(hash(full),view.witness.input);
  const recorded=load(file('selection.json'));
  assert.deepEqual(Object.keys(recorded),['witness','changes']);
  checkLoopExits(bytes,names,{...recorded,projected:readFileSync(selected)});
}
recheck();
const law=join(root,'proof/AeneasOuterBreak.lean');
const model=f.invoke('routing','lean',['-j1','-M512','-DElab.async=false','-DwarningAsError=true',law]);
requireLeanSuccess(model,'exit law',"'AeneasOuterBreak.exitLaw' does not depend on any axioms");
requireLeanSuccess(model,'prefix law',"'AeneasOuterBreak.prefixLaw' depends on axioms: [propext]");
const ns='AuditSource';
const raw=file('Selected.lean'), cert=file('unit.lean'), doc=file('unit.json');
f.run('extract',join(bundle,'aeneas'),['-backend','lean',selected,'-namespace',ns,'-dest',out,'-no-progress-bar']);
assert.doesNotMatch(read(raw),/\bsorry(?:Ax)?\b|\badmit\b|^axiom /m);
f.run('source','lean',[...f.kernel,'-o',file('Selected.olean'),raw]);
const roots=names.map(name=>ns+'.'+name);
f.run('export','lean',f.exportArgs('Selected',roots,'unit',[]));
const proof=read(cert), json=read(doc);
const kernel=(label,path)=>f.invoke(label,'lean',[...f.kernel,path]);
requireClosedCompletion(kernel('positive',cert),proof,'outer break',3);
assert.equal(load(doc).functions.filter(d=>d.body[0]==='loop').length,2);
const wrong=file('wrong');
mkdirSync(wrong);
const forged=forgeLoopCertificate(proof,json,'⟨7, by decide⟩','⟨6, by decide⟩','["literal",7]','["literal",6]');
assert.equal(forged.program,2);
save(join(wrong,'unit.json'),forged.json);
const coherent=withoutLoopSourceProofs(forged.certificate);
requireClosedCompletion(kernel('coherent',save(join(wrong,'Coherent.lean'),coherent)),coherent,'changed exit',3,'callee-only');
for (const [label,text,claim] of [['Forged',forged.certificate,'loopStep_eq2'],['Stale',proof,'json_matches']]) {
  const path=save(join(wrong,label+'.lean'),text);
  falseClaim(kernel(label,path),label,path,claim);
}
const manifest=save(file('manifest.json'),{roots,exports:[{name:'nested',function:0}],boundary:'checked_rust_scalars'});
for(const name of ['aeneas','repeat']) {
  const dest=file(name+'.mjs');
  absent(pair(dest));
  f.run(name,join(bin,'scalar-unit-emit'),['aeneas',doc,manifest,dest]);
}
matchPair(file('aeneas.mjs'),file('repeat.mjs'));
const bindings=save(file('bindings.json'),{export_only:names});
copyFileSync(runtime,file('scalar.mjs'));
f.run('legacy',legacyReference(bin),[full,file('legacy.mjs'),bindings]);
const driver=join(root,'tools/loop_native.rs'), native=file('native');
f.run('rustc','rustc',['--edition=2024','-Dwarnings','-C','overflow-checks=on',driver,'-o',native]);
const answers=f.run('rows',native,[],input);
for (const name of ['legacy','aeneas'])assert.deepEqual(check(await moduleAt(file(name+'.mjs')),answers),expected);
recheck();
assert.equal(read(doc),json);
assert.equal(read(cert),proof);
f.receipt.routing=hash(law);
f.receipt.driver=hash(driver);
f.receipt.result=expected;
f.receipt.hashes=Object.fromEntries(['Full.llbc','Selected.llbc','Selected.lean','selection.json','unit.lean','unit.json',
  'bindings.json','manifest.json','legacy.mjs','legacy.d.mts','aeneas.mjs','aeneas.d.mts','scalar.mjs','rows.stdout']
  .map(name=>[name,hash(file(name))]));
f.receipt.complete=true;
f.save();
console.log('Selected nested transfer',expected);
