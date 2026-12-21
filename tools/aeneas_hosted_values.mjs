// Check one document and one generated module containing every public
// typed-host export. No root adapters or alternate emitter in the module.
import assert from 'node:assert/strict';
import {mkdirSync} from 'node:fs';
import {join} from 'node:path';
import {legacyReference} from './aeneas_legacy_reference.mjs';
import {checkHostedValues} from './aeneas_option_value_checks.mjs';
import {falseClaim, mutateProgramCertificate} from './aeneas_certificate.mjs';
import {requireClosedCompletion} from './aeneas_completion.mjs';
import {replaceUnique} from './record_rejection_checks.mjs';
import {Contracts, absent, hash, load, matchPair, moduleAt, pair, read, refusal, root, save} from './cli_parity/checks.mjs';

export async function verifyHostedValues(f,out,bin,compact,platform,{artifacts,header,llbc,flags}) {
  const file = name => join(out,name);
  const names=['find','absent','evaluation_order'];
  const qualified = s=>'TypedSource.'+s;
  const roots=names.map(qualified);
  const mode='--hosted-values';
  const grant=save(file('all-hosts.json'),['query_value','mark'].map(symbol=>({name:qualified(symbol),symbol})));
  const options=[...flags,mode,'--host-declarations',grant];
  f.run('all-export','lean',f.exportArgs('TypedHost',roots,'all',options));
  const doc=file('all.json'),cert=file('all.lean'),text=read(cert),raw=load(doc);
  assert.deepEqual(raw.source_target,header);
  assert.deepEqual(raw.functions.map(d=>d.name),[...roots,qualified('second_if_first')]);
  const kernel=(key,path)=>f.invoke('all-'+key,'lean',[...f.kernel,path]);
  const positive=kernel('positive',cert);
  requireClosedCompletion(positive,text,'all typed host callers',4);
  // All functions use the same resolver. Its two foreign assumptions must
  // appear on each source and callee ledger, and never on the byte theorem.
  const records=[...positive.stdout.matchAll(/'AeneasCallsArtifact\.(\w+)' depends on axioms: \[([^\]]+)\]/g)];
  assert.equal(records.length,9);
  for(const [,key,list] of records) {
    const allowed=['propext','Classical.choice','Quot.sound'];
    if(key!=='json_matches') allowed.push(qualified('query_value'),qualified('mark'));
    assert.deepEqual(list.split(/,\s*/).sort(),allowed.sort(),key);
  }

  const wrong=file('wrong-order');
  mkdirSync(wrong);
  const changed=structuredClone(raw);
  const operand=changed.functions[2].body[3][2][2][0];
  assert.deepEqual(operand,['literal',8]);
  operand[1]=10;
  save(join(wrong,'all.json'),JSON.stringify(changed));
  const forged=mutateProgramCertificate(text,2,'.literal ⟨8,','.literal ⟨10,','["literal",8]','["literal",10]');
  const coherent=forged.replace(/^theorem source_eq2\b[\s\S]*?^#print axioms source_eq2\n/m,'');
  requireClosedCompletion(kernel('coherent',save(join(wrong,'Coherent.lean'),coherent)),coherent,
    'replacement mark argument',4,{kind:'source-excluded',index:2});
  for(const [key,source,claim] of [['WrongTag',forged,'source_eq2'],['StaleTag',text,'json_matches']]) {
    const path=save(join(wrong,key+'.lean'),source);
    falseClaim(kernel(key,path),key,path,claim);
  }
  const wrongArg=replaceUnique(text,'← _root_.TypedSource.mark h0)','← _root_.TypedSource.mark 0#u32)','changed host resolver');
  const decoder=save(file('WrongMark.lean'),wrongArg);
  falseClaim(kernel('WrongMark',decoder),'WrongMark',decoder,'source_eq2');

  const selection={roots,exports:names.map((name,i)=>({name,function:i})),boundary:'checked_rust_options',source_artifacts:artifacts};
  const spec=save(file('all-selection.json'),selection);
  const policy=join(root,'emitter/src/optional-text-host.json');
  const argv=['--host-bindings',policy,mode];
  const emit=join(bin,'scalar-unit-emit');
  const shape='expected checked scalar calls building a fresh word vector';
  function reject(key,d=doc,expected=shape,manifest=spec,args=argv) {
    const js=file('all-'+key+'.mjs');
    absent(pair(js));
    refusal(f.invoke('all-'+key,emit,['aeneas',d,manifest,js,...args]),key,'scalar unit refused: '+expected,pair(js));
  }
  reject('no-mode',doc,'checked Option inputs require LLBC',spec,argv.slice(0,2));
  reject('query-only',doc,'expected a guarded u32 query returning nested optional text',spec,[...argv.slice(0,2),'--host-optional-text']);
  reject('stale',doc,'Aeneas source artifact byte binding mismatch',save(file('all-stale.json'),
    {...selection,source_artifacts:{...artifacts,llbc:artifacts.llbc+' '}}));
  for(const [key,edit] of [
    ['callee',(_,b)=>b[2][1]='TypedSource.absent'],
    ['foreign-tag',(_,b)=>b[2][2][0]=['param',0]],
    ['stale-vector',(_,b)=>b[3][3][3][3][3][2]=['vector_empty','u32']],
    ['vector-escape',(_,b)=>b[3][3][3][3][2][2][0]=['local',3]],
    ['wrong-result',(d)=>d.functions[2].result={vector:'bool'}],
    ['forged-helper',(d)=>d.functions[3].parameters[0]='bool'],
    ['double-call',(_,b)=>b[3][3][3][2][3]=structuredClone(b[2])],
    ['changed-ownership',(_,b)=>b[3][3][3][2][2]=['local',1]],
    ['unused-helper',d=>d.functions.push({...d.functions[3],name:'TypedSource.extra'})],
    ['missing-host',d=>d.hosts.pop()],
  ]) {
    const copy=structuredClone(raw);
    edit(copy,copy.functions[2].body);
    reject(key,save(file('all-'+key+'.json'),copy),key==='unused-helper'?'optional query does not match the original Rust declarations':shape);
  }
  const dir=file('all-contracts');
  mkdirSync(dir);
  const contracts=new Contracts(dir),hashes={unit:hash(doc),certificate:hash(cert)};
  let previous;
  for(const name of ['legacy','readable','ordinary','compact']) {
    const js=file('all-'+name+'.mjs');
    if(name==='legacy'||name==='readable') {
      const readable=name==='readable';
      const config=save(file('all-'+name+'.json'),{...load(policy),owned_collections:true,
        compact_locals:readable,readable_locals:readable});
      f.run('all-'+name,legacyReference(bin),[llbc,js,config]);
    } else {
      const again=file('all-'+name+'-repeat.mjs');
      for(const path of [js,again]) {
        absent(pair(path));
        f.run('emit-'+path.split('/').at(-1),name==='compact'?compact:emit,['aeneas',doc,spec,path,...argv]);
      }
      matchPair(js,again);
    }
    const surface=await contracts.surface(js,names);
    if(previous) contracts.compare(previous,surface,Object.fromEntries(names.map(n=>[n,n])));
    else previous=surface;
    assert.deepEqual(checkHostedValues(await moduleAt(js),platform),{
      presence:{valid:4,invalid:9,histories:3},query:{invalid:9,calls:7},ordered:3,throws:3,nested:1});
    hashes[name]=pair(js).map(hash);
  }
  contracts.check();
  return hashes;
}
