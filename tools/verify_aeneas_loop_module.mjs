import {legacyReference} from './aeneas_legacy_reference.mjs';
import assert from 'node:assert/strict';
import {copyFileSync,mkdirSync,readFileSync} from 'node:fs';
import {join,resolve} from 'node:path';
import {functionalFixture} from './aeneas_functional_fixture.mjs';
import {selectCycles,checkCycles} from './aeneas_silent_cycle.mjs';
import {check,names,input,expected} from './aeneas_loop_module_cases.mjs';
import {observeCycle} from './observe_silent_cycle.mjs';
import {requireClosedCompletion} from './aeneas_completion.mjs';
import {requireLeanSuccess} from './lean_rejection.mjs';
import {requireReferenceStepLimit} from './loop_rejection_checks.mjs';
import {falseClaim,mutateProgramCertificate} from './aeneas_certificate.mjs';
import {withoutLoopSourceProofs} from './loop_certificate.mjs';
import {absent,hash,load,matchPair,moduleAt,pair,read,root,save} from './cli_parity/checks.mjs';

assert.equal(process.argv.length,8);
const [stage,bundle,bin,base,runtime,original]=process.argv.slice(2).map(p=>resolve(p));
const bytes=readFileSync(original);
const cycles=['endless'];
const lemma=join(root,'proof/AeneasSilentCycle.lean');
mkdirSync(base);
const selected=await replay(join(base,'single'),false);
await replay(base,true);

async function replay(out,whole) {
  if (!whole) mkdirSync(out);
  const file=name=>join(out,name);
  const f=functionalFixture({root,stage,bundle,out,lean:'lean',integrated:true});
  const choose=whole?names:cycles;
  const index=whole?7:0, count=whole?18:2;
  const full=file('Full.llbc'), projected=file('Cycle.llbc');
  copyFileSync(original,full);
  const view=selectCycles(bytes,choose,cycles,whole);
  const {witness,changes,ids}=view;
  assert.deepEqual(ids,[witness.roots[index]]);
  if(whole) {
    assert.deepEqual(witness.hidden,[]);
    assert.equal(changes.length,1);
    assert.equal(changes[0].id,witness.roots[3]);
  }
  save(file('selection.json'),{witness,changes,ids});
  save(projected,view.projected.toString());
  const recheck=()=>{
    for(const path of [original,full])assert.equal(hash(path),witness.input);
    const recorded=load(file('selection.json'));
    assert.deepEqual(recorded,{witness,changes,ids});
    checkCycles(bytes,choose,cycles,whole,{...recorded,projected:readFileSync(projected)});
  };
  recheck();
  adversarial(view,choose,whole);
  const src=file('Cycle.lean'), cert=file('unit.lean'), doc=file('unit.json');
  f.run('extract',join(bundle,'aeneas'),['-backend','lean',projected,'-namespace','AuditSource','-dest',out,'-no-progress-bar']);
  assert.doesNotMatch(read(src),/\bsorry(?:Ax)?\b|\badmit\b|^axiom /m);
  f.run('source','lean',[...f.kernel,'-o',file('Cycle.olean'),src]);
  const roots=choose.map(n=>'AuditSource.'+n);
  f.run('export','lean',f.exportArgs('Cycle',roots,'unit',[]));
  const proof=read(cert), json=read(doc), unit=load(doc);
  assert.equal(unit.functions.length,count);
  assert.deepEqual(unit.functions.slice(0,roots.length).map(f=>f.name),roots);
  assert.equal(unit.functions[index].name,'AuditSource.endless');
  const kernel=(label,path,args=[])=>f.invoke(label,'lean',[...f.kernel,...args,path]);
  requireClosedCompletion(kernel('positive',cert,['-o',file('unit.olean')]),proof,'cycle',count);
  // Only the index of the public function changes for a single export.
  let law=read(lemma);
  for(const key of ['source_eq','callee_eq','program']) {
    assert.equal(law.split(key+'7').length,2);
    law=law.replace(key+'7',key+index);
  }
  const verified=kernel('silent',save(file('Silent.lean'),law));
  for(const name of ['silent','noExit','original','callee','translated']) {
    requireLeanSuccess(verified,name,"'SilentCycle."+name+"' depends on axioms: [propext, Classical.choice, Quot.sound]");
  }
  if(!whole) {
    // Move the actual entry point to the exit state. Require the false
    // source claim itself to fail after proving the altered bytes coherent.
    const wrong=file('wrong');
    mkdirSync(wrong);
    const forged=mutateProgramCertificate(proof,0,'⟨0, by decide⟩','⟨2, by decide⟩','["literal",0]','["literal",2]');
    const bad=JSON.parse(json);
    assert.deepEqual(bad.functions[0].body[2][2],[['literal',0]]);
    bad.functions[0].body[2][2][0][1]=2;
    save(join(wrong,'unit.json'),JSON.stringify(bad));
    const coherent=withoutLoopSourceProofs(forged);
    requireClosedCompletion(kernel('coherent',save(join(wrong,'Coherent.lean'),coherent)),coherent,'exit',count,'callee-only');
    for(const [label,text,claim] of [['Forged',forged,'source_eq0'],['Stale',proof,'json_matches']]) {
      const path=save(join(wrong,label+'.lean'),text);
      falseClaim(kernel(label,path),label,path,claim);
    }
  }
  const manifest=save(file('manifest.json'),{roots,exports:choose.map((name,i)=>({name,function:i})),boundary:'checked_rust_scalars'});
  const runCore=f.invoke('core',join(bin,'scalar-unit-check'),['aeneas',doc,manifest],index+'\n');
  requireReferenceStepLimit(runCore);
  const js=file('aeneas.mjs'), repeat=file('repeat.mjs');
  for(const dest of [js,repeat]) {
    absent(pair(dest));
    f.run(dest===js?'emit':'again',join(bin,'scalar-unit-emit'),['aeneas',doc,manifest,dest]);
  }
  matchPair(js,repeat);
  f.receipt.prefix=observeCycle(read(js));
  const bindings=save(file('bindings.json'),whole?{}:{export_only:cycles});
  copyFileSync(runtime,file('scalar.mjs'));
  f.run('legacy',legacyReference(bin),[full,file('legacy.mjs'),bindings]);
  if(whole) {
    const driver=join(root,'tools/loop_native.rs'), native=file('native');
    f.run('rustc','rustc',['--edition=2024','-Dwarnings','-C','overflow-checks=on',driver,'-o',native]);
    const rows=f.run('rows',native,[],input);
    for(const name of ['legacy','aeneas'])assert.deepEqual(check(await moduleAt(file(name+'.mjs')),rows),expected);
    f.receipt.driver=hash(driver);
    f.receipt.result=expected;
  } else {
    for(const name of ['legacy','aeneas']){
      const m=await moduleAt(file(name+'.mjs'));
      assert.deepEqual(Object.keys(m),cycles);
      assert.equal(typeof m.endless,'function');
      assert.equal(m.endless.length,0);
    }
  }
  recheck();
  assert.equal(read(doc),json);
  assert.equal(read(cert),proof);
  f.receipt.lemma=hash(lemma);
  f.receipt.hashes=Object.fromEntries(['Full.llbc','Cycle.llbc','Cycle.lean','Silent.lean','selection.json','unit.lean','unit.json',
    'bindings.json','manifest.json','legacy.mjs','legacy.d.mts','aeneas.mjs','aeneas.d.mts','scalar.mjs','core.stderr',
    ...(whole?['rows.stdout']:[])].map(name=>[name,hash(file(name))]));
  if(whole)assert.deepEqual(unit.functions.filter(f=>selected.functions.some(g=>g.name===f.name)),selected.functions);
  f.receipt.complete=true;
  f.save();
  console.log('Checked silent cycle',choose.length,'public roots',count,'functional definitions',f.receipt.prefix);
  return unit;
}

function adversarial(view,choose,whole) {
  const change=(input,edit)=>{
    const doc=JSON.parse(input);
    const decl=doc.translated.fun_decls[view.ids[0]].Ok;
    edit(decl.body.Structured.body.statements,decl);
    const result=Buffer.from(JSON.stringify(doc));
    assert(!result.equals(input));
    return result;
  };
  for (const edit of [
    stmts=>stmts[1].kind.Loop.statements.push(stmts[0]),
    stmts=>stmts[1].kind.Loop.statements[0].kind={Break:0},
    stmts=>stmts[1].kind.Loop.statements[0].kind={Continue:1},
    stmts=>stmts.unshift(stmts[0]),
    (_,d)=>d.signature.output.Untagged.Scalar.Integer.Unsigned='U8',
    (_,d)=>d.body.Structured.locals.arg_count++,
  ]) assert.throws(()=>selectCycles(change(bytes,edit),choose,cycles,whole),/expected an isolated silent cycle/);
  // In the joint path, allocating the independent outer-break slot checks
  // every original local before the narrower cycle projection can run.
  assert.throws(()=>selectCycles(change(bytes,s=>s[0].kind.StorageLive++),choose,cycles,whole),
    whole?/original local out of range/:/expected an isolated silent cycle/);
  assert.throws(()=>checkCycles(bytes,choose,cycles,whole,{...view,ids:[]}),/cycle witness mismatch/);
  assert.throws(()=>selectCycles(bytes,choose,['unknown'],whole),/unknown root/);
  for(const edit of [
    stmts=>stmts[1].kind.Assign[1].Use[0].Const.Untagged.kind.Integer.Unsigned[1]='2',
    stmts=>stmts[2].kind.Loop.statements[0].kind.Switch.branches.reverse(),
    stmts=>stmts[2].kind.Loop.statements[0].kind.Switch.branches[1].statements.pop(),
    stmts=>stmts.pop(),
  ])assert.throws(()=>checkCycles(bytes,choose,cycles,whole,{...view,projected:change(view.projected,edit)}),/cycle projection mismatch/);
}
