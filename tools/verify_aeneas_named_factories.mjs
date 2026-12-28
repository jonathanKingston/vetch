import {legacyReference} from './aeneas_legacy_reference.mjs';
import {checkTransfers} from './aeneas_named_transfers.mjs';
import assert from 'node:assert/strict';
import {copyFileSync,mkdirSync} from 'node:fs';
import {dirname,join,resolve} from 'node:path';
import {parseChecked,project} from './aeneas_callback_projection.mjs';
import {readSource,certificate} from './aeneas_named_factory_source.mjs';
import {replay} from './aeneas_named_factory_cases.mjs';
import {falseClaim} from './aeneas_certificate.mjs';
import {functionalFixture} from './aeneas_functional_fixture.mjs';
import {target64} from './aeneas_target64_fixture.mjs';
import {requireLeanSuccess} from './lean_rejection.mjs';
import {callbacks} from './cli_parity/cases.mjs';
import {Contracts,hash,load,matchPair,moduleAt,pair,read,root,save} from './cli_parity/checks.mjs';
import {other,trace} from './cli_equivalence/callbacks/trace.mjs';

assert.equal(process.argv.length,8);
const [stage,bundle,bin,compact,base,runtime] = process.argv.slice(2).map(p=>resolve(p));
const policy=join(root,'emitter/NAMED-CALLBACK-HOSTS.json');
const platform='host-callbacks-platform.mjs', probes=join(root,'tools/cli_equivalence/callbacks');
const types = new Contracts(base);
mkdirSync(base);
const results = {};
for (const repeated of [false,true]) {
  const id=repeated?'repeated':'forwarded', out=join(base,id);
  mkdirSync(out);
  const file=n=>join(out,n);
  const f=functionalFixture({root,stage,bundle,out,integrated:true,lean:'lean'});
  const names=['mount',repeated?'key':'handle'];
  const original=file('Named.llbc');
  const source=repeated?'tools/cli_equivalence/callbacks/other.rs':'tools/host_callbacks.rs';
  f.run('charon',join(bundle,'charon'),['rustc','--preset=aeneas','--sysroot=default',
    '--no-dedup-serialized-ast','--dest-file='+original,'--','--crate-type=lib','--edition=2024',
    '--out-dir='+out,'-C','overflow-checks=on','--crate-name='+(repeated?'other':'host_callbacks'),source],
    undefined,root);
  const originalDoc=parseChecked(read(original));
  const selection={roots:names,exports:names.map((name,i)=>({name,function:i})),boundary:'checked_rust_scalars'};
  const manifest=save(file('manifest.json'),selection);
  const plan=file('plan.json');
  const prepared=f.run('prepare','env',['AENEAS_NAMED_INPUT='+original,'AENEAS_NAMED_AUTHORITY='+policy,
    'AENEAS_NAMED_SELECTION='+manifest,'AENEAS_NAMED_PLAN='+plan,'cargo','test','--locked',
    '--manifest-path','emitter/Cargo.toml','--target-dir',dirname(bin),'--lib',
    'llbc_unit::aeneas_callbacks::checked_factory_extraction','--','--exact','--ignored'],undefined,root,300_000);
  assert.match(prepared,/test result: ok\. 1 passed; 0 failed/);
  const {edits,sites}=load(plan);
  assert.equal(sites.length,repeated?3:2);
  if (repeated) assert.deepEqual(sites[1],sites[2]);
  const input=save(file('Projection.llbc'),project(originalDoc,edits));
  function extract(label) {
    const dir=file(label);
    mkdirSync(dir);
    const output=f.run(label,join(bundle,'aeneas'),['-backend','lean',input,'-namespace','Named','-dest',dir,'-no-progress-bar']);
    assert.doesNotMatch(output,/partial file|ignoring the body|could not translate/i);
    return read(join(dir,'Projection.lean'));
  }
  const text=extract('first');
  assert.equal(extract('second'),text);
  const lean=save(file('Named.lean'),text);
  const model=readSource(text,originalDoc,sites,names);
  f.run('source','lean',[...f.kernel,'-o',file('Named.olean'),lean]);
  const {artifacts,header}=target64(f,file,'Named');
  const {proof,data}=certificate(model,header);
  const unit=save(file('unit.json'),JSON.stringify(data));
  const cert=save(file('Certificate.lean'),proof);
  const kernel=(label,path)=>f.invoke(label,'lean',[...f.kernel,path]);
  const ok=kernel('positive',cert);
  requireLeanSuccess(ok,id,"'FactoryWitness.json_matches' depends on axioms:");
  const ledger=[...ok.stdout.matchAll(/^'FactoryWitness\.(\w+)' depends on axioms: \[([^\]]*)\]/gm)];
  const claims=['source_eq0','source_eq1','json_matches',...sites.map((_,i)=>'callee_eq'+i)];
  if (!repeated) claims.push('forward_eq');
  assert.deepEqual(ledger.map(m=>m[1]).sort(),claims.sort());
  const hosts=[...new Set(data.program.steps.map(s=>s.host))].sort();
  for (const [,name,list] of ledger) {
    const imports=list.split(/,\s*/).filter(x=>!['propext','Quot.sound','Classical.choice'].includes(x));
    assert.deepEqual(imports.sort(),name==='source_eq0'?hosts:name==='forward_eq'?[data.program.steps[0].host]:[]);
  }
  // Check an altered literal with coherent bytes, then the stale byte claim alone.
  const changed=structuredClone(model);
  changed.program.steps[0].action[1]++;
  const mutant=certificate(changed,header);
  const bad=file('wrong');
  mkdirSync(bad);
  save(join(bad,'unit.json'),JSON.stringify(mutant.data));
  for (const [kind,body,obligation] of [['Forged',mutant.proof,'callee_eq0'],['Stale',proof,'json_matches']]) {
    const path=save(join(bad,kind+'.lean'),body);
    const failure=kernel(kind,path);
    falseClaim(failure,kind,path,obligation);
    assert.deepEqual([...failure.stdout.matchAll(/^'FactoryWitness\.(\w+)' depends on axioms: \[([^\]]*sorryAx[^\]]*)\]/gm)].map(m=>m[1]),[obligation]);
    if (kind==='Forged') assert.match(failure.stdout,/^'FactoryWitness\.json_matches' depends on axioms: \[[^\]]+\]$/m);
  }
  if (repeated) {
    // Two visits to the same target must remain two host observations.
    // A token keyed only by function identity would collapse them.
    const duplicate=structuredClone(model);
    const [,first,last]=duplicate.program.steps;
    assert.equal(first.target,last.target);
    assert.notEqual(first.occurrence,last.occurrence);
    last.occurrence=first.occurrence;
    const coalesced=certificate(duplicate,header);
    const dir=file('folded');
    mkdirSync(dir);
    save(join(dir,'unit.json'),JSON.stringify(coalesced.data));
    const path=save(join(dir,'Folded.lean'),coalesced.proof);
    const result=kernel('folded',path);
    falseClaim(result,'reused registration site',path,'source_eq0');
    assert.match(result.stdout,/^'FactoryWitness\.json_matches' depends on axioms: \[[^\]]+\]$/m);
    assert.deepEqual([...result.stdout.matchAll(/^'FactoryWitness\.(\w+)' depends on axioms: \[([^\]]*sorryAx[^\]]*)\]/gm)].map(m=>m[1]),['source_eq0']);
  }
  const selected={...selection,roots:names.map(n=>'Named.'+n),source_artifacts:artifacts};
  const spec=save(file('selection.json'),selected);
  const ordinary=join(bin,'scalar-unit-emit');
  const invoke=(source,doc,selection,dest,auth=policy)=>
    [source,doc,selection,dest,'--host-bindings',auth,source==='llbc'?'--named-callbacks':'--functional-callbacks'];
  const controls=checkTransfers({f,file,data,selected,ordinary,policy,manifest});
  let native;
  if (!repeated) {
    f.run('rustc','rustc',['--edition=2024','-C','overflow-checks=on',join(probes,'native.rs'),'-o',file('native')]);
    native=f.run('native',file('native'),[]).trim().split('\n');
    assert.equal(native.length,64);
  }
  const modules={};
  for (const short of [false,true]) {
    const profile=short?'compact':'ordinary',dir=file(profile);
    mkdirSync(dir);
    const path=n=>join(dir,n), emit=short?compact:ordinary;
    const bindings=save(path('bindings.json'),{...callbacks,readable_locals:short,compact_locals:short});
    const js=path('aeneas.mjs'), llbc=path('llbc.mjs'), legacy=path('legacy.mjs');
    copyFileSync(runtime,path('scalar.mjs'));
    copyFileSync(join(probes,platform),path(platform));
    f.run(profile+'-legacy',legacyReference(bin),[original,legacy,bindings]);
    f.run(profile+'-llbc',emit,invoke('llbc',original,manifest,llbc));
    for (const n of ['aeneas','repeat']) f.run(profile+'-'+n,emit,invoke('aeneas',unit,spec,path(n+'.mjs')));
    matchPair(js,path('repeat.mjs'));
    matchPair(js,llbc);
    const host=await moduleAt(path(platform));
    const compare=await types.surface(legacy,names);
    const identity=Object.fromEntries(names.map(n=>[n,n]));
    let reference;
    for (const [i,output] of [legacy,llbc,js].entries()) {
      const api=await moduleAt(output);
      if (i) types.compare(compare,await types.surface(output,names),identity);
      if (repeated) other(api,host);
      else {
        const rows=trace(api,host,native,i!==0);
        if (!i) reference=rows;
        else assert.deepEqual(rows,reference);
      }
      replay(api,host,repeated);
    }
    modules[profile]=Object.fromEntries([bindings, ...pair(legacy),...pair(llbc),...pair(js),
      path(platform),path('scalar.mjs')].map(p=>[p.slice(dir.length+1),hash(p)]));
  }
  f.receipt.modules=modules;
  f.receipt.controls=controls;
  f.receipt.hashes=Object.fromEntries(['Named.llbc','Projection.llbc','Named.lean','plan.json','Certificate.lean',
    'selection.json','unit.json','manifest.json','wrong/Forged.lean','wrong/Stale.lean',
    ...(repeated?['folded/Folded.lean','folded/unit.json','folded.stdout']:['native.stdout'])].map(n=>[n,hash(file(n))]));
  f.receipt.complete=true;
  f.save();
  results[id]={receipt:hash(file('report.json')),steps:sites.length,profiles:Object.keys(modules),controls:controls};
}
types.check();
save(join(base,'report.json'),{complete:true,results});
console.log('Aeneas named factory profiles',results);
