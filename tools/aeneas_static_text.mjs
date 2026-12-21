// The complete, unchanged Rust host crate. Extract once for the original,
// shared LLBC and both opt-in Aeneas artifacts. Only the two externs are opaque.
import { llbcDecls } from './llbc.mjs';
import assert from 'node:assert/strict';
import {copyFileSync, mkdirSync} from 'node:fs';
import {join, resolve} from 'node:path';
import {functionalFixture} from './aeneas_functional_fixture.mjs';
import {target64} from './aeneas_target64_fixture.mjs';
import {checkStaticText} from './aeneas_static_text_checks.mjs';
import {falseClaim, mutateProgramCertificate} from './aeneas_certificate.mjs';
import {requireClosedCompletion} from './aeneas_completion.mjs';
import {replaceUnique} from './record_rejection_checks.mjs';
import {Contracts, absent, hash, load, matchPair, moduleAt, pair, read, refusal, root, save} from './cli_parity/checks.mjs';

assert.equal(process.argv.length,7);
const [stage,bundle,bin,compact,out]=process.argv.slice(2).map(v=>resolve(v));
mkdirSync(out);
const file=name=>join(out,name);
const f=functionalFixture({root,stage,bundle,out,lean:'lean',integrated:true});
f.receipt.extraction=f.extract('CounterHost','CounterSource',join(root,'src/host.rs'),false,'counter_host');
const {artifacts,header,llbc,flags}=target64(f,file,'CounterHost');
const names=['render','panic_if_requested','indexed_value'];
const qualified=s=>'CounterSource.'+s;
const roots=names.map(qualified);
const mode='--static-text-host';
const hosts=['format_count','set_element_text'];
const grant=save(file('hosts.json'),hosts.map(symbol=>({name:qualified(symbol),symbol})));
const args=(stem,extra)=>f.exportArgs('CounterHost',roots,stem,[...flags,...extra]);
for (const [key,options,expected] of [
  ['ordinary',['--host-declarations',grant],'unsupported or erased nominal functional type: Aeneas.Std.Str'],
  ['missing-host',[mode,'--host-declarations',save(file('single-grant.json'),load(grant).slice(0,1))],
    'static text requires the producer and sink declarations'],
]) {
  f.refused(f.invoke(key,'lean',args(key,options)),expected,'uncaught exception: ',key,['.json','.lean']);
}
f.run('export','lean',args('unit',[mode,'--host-declarations',grant]));
const doc=file('unit.json'),cert=file('unit.lean'),text=read(cert),raw=load(doc);
assert.deepEqual(raw.source_target,header);
assert.deepEqual(raw.functions.map(d=>d.name),roots);
assert.deepEqual(raw.functions[0].body,['bind','str',['call',qualified(hosts[0]),[['param',0]]],
  ['call',qualified(hosts[1]),[['str_literal',[...Buffer.from('count')]],['local',0]]]]);
const kernel=(key,path)=>f.invoke(key,'lean',[...f.kernel,path]);
const positive=kernel('positive',cert);
requireClosedCompletion(positive,text,'static text',3);
const records=[...positive.stdout.matchAll(/'AeneasCallsArtifact\.(\w+)' depends on axioms: \[([^\]]+)\]/g)];
assert.equal(records.length,7);
for (const [,key,list] of records) {
  const allowed=['propext','Classical.choice','Quot.sound'];
  if (key!=='json_matches') allowed.push(...hosts.map(qualified));
  assert.deepEqual(list.split(/,\s*/).sort(),allowed.sort(),key);
}

// A coherent replacement for the array literal must fail at the source,
// even when all remaining claims (including the new bytes) are true.
const wrong=file('wrong');
mkdirSync(wrong);
const changed=structuredClone(raw);
const first=changed.functions[2].body[3][1][0];
assert.deepEqual(first,['literal',7]);
first[1]=8;
save(join(wrong,'unit.json'),JSON.stringify(changed));
const forged=mutateProgramCertificate(text,2,'.literal ⟨7,','.literal ⟨8,','["literal",7]','["literal",8]');
const coherent=forged.replace(/^theorem source_eq2\b[\s\S]*?^#print axioms source_eq2\n/m,'');
requireClosedCompletion(kernel('coherent',save(join(wrong,'Coherent.lean'),coherent)),coherent,
  'changed subscript',3,{kind:'source-excluded',index:2});
for (const [key,source,claim] of [['WrongValue',forged,'source_eq2'],['StaleBytes',text,'json_matches']]) {
  const path=save(join(wrong,key+'.lean'),source);
  falseClaim(kernel(key,path),key,path,claim);
}
const badResolver=replaceUnique(text,'← _root_.CounterSource.format_count h0)',
  '← _root_.CounterSource.format_count 0#u32)','changed producer argument');
const decoder=save(file('WrongProducer.lean'),badResolver);
falseClaim(kernel('WrongProducer',decoder),'WrongProducer',decoder,'source_eq0');

const exportsList=names.map((name,i)=>({name,function:i}));
const plain={roots:names,exports:exportsList,boundary:'checked_rust_scalars'};
const selection={...plain,roots,source_artifacts:artifacts};
const spec=save(file('selection.json'),selection);
const policy=join(root,'counter-host-bindings.json');
const argv=['--host-bindings',policy,mode];
const emit=join(bin,'scalar-unit-emit');
const shape='expected an authenticated static text producer and sink';
const mismatch='static text caller disagrees with the checked Rust source';
function reject(key,input,expected,manifest=spec,options=argv) {
  const js=file(key+'.mjs');
  absent(pair(js));
  refusal(f.invoke(key,emit,['aeneas',input,manifest,js,...options]),key,
    'scalar unit refused: '+expected,pair(js));
}
reject('ordinary-emitter',doc,'static-text imports require primitive LLBC lowering',spec,argv.slice(0,2));
reject('unreviewed',doc,'unapproved static-text import table or source crate',spec,
  ['--host-bindings',save(file('policy.json'),read(policy)+' '),mode]);
reject('stale',doc,'Aeneas source artifact byte binding mismatch',save(file('stale.json'),
  {...selection,source_artifacts:{...artifacts,llbc:artifacts.llbc+' '}}));
reject('absent',doc,'static text requires source_artifacts',save(file('absent.json'),{...plain,roots}));
for (const [key,reason,edit] of [
  ['missing',shape,d=>d.hosts.pop()],
  ['spoof',shape,d=>d.hosts[1].name='Other.set_element_text'],
  ['wrong-type',shape,d=>d.hosts[0].result='string'],
  ['changed-label',mismatch,(_,b)=>b[3][2][0][1][0]++],
  ['changed-arg',mismatch,(_,b)=>b[2][2][0]=['literal',1]],
  ['wrong-target',mismatch,(_,b)=>b[3][1]=qualified('format_count')],
  ['swap',mismatch,(_,b)=>b[3][2].reverse()],
  ['bad-local',mismatch,(_,b)=>b[3][2][1][1]++],
  ['escape',mismatch,(_,b)=>b[3]=['ret',['local',0]]],
  ['extra-effect',mismatch,d=>d.functions[1].body=d.functions[0].body],
]) {
  const c=structuredClone(raw);
  edit(c,c.functions[0].body);
  reject(key,save(file(key+'.json'),c),reason);
}

// Refresh both the digest and byte count. A successful hash check alone
// cannot authorize shorter lifetimes or relabel the producer's result.
for (const [key,reason,edit] of [
  ['short-borrow',"static text requires an immutable builtin &'static str result",
    ({producer})=>producer.signature.output.Untagged.Ref[0]={Body:0}],
  ['swapped-borrows',mismatch,({sink})=>sink.call.args.reverse()],
  ['different-global',mismatch,({label})=>label.value.Untagged.kind.Str='other'],
]) {
  const t=load(llbc).translated;
  const find=name=>llbcDecls(t.fun_decls).find(fn=>fn?.item_meta.name.Untagged.elem?.Ident?.[0]===name);
  const statements=find('render').body.Structured.body.statements.map(s=>s.kind);
  const sink=statements.filter(s=>s.Call)[1].Call;
  const promoted=statements.find(s=>s.Assign?.[1]?.Ref?.place.kind.Global).Assign[1].Ref;
  edit({producer:find('format_count'),sink,label:t.global_decls[promoted.place.kind.Global.id].Ok});
  const replacement=save(file(key+'.llbc'),{...load(llbc),translated:t});
  const bound=save(file(key+'-selection.json'),{...selection,source_artifacts:{...artifacts,llbc:read(replacement)}});
  reject(key,save(file(key+'.json'),{...raw,source_target:{...header,llbc_sha256:hash(replacement),
    llbc_bytes:Buffer.byteLength(read(replacement))}}),reason,bound);
}

const single=save(file('render.json'),{...plain,roots:['render'],exports:exportsList.slice(0,1)});
const native=f.run('native',join(bin,'examples/counter-host-reference'),[llbc,single,policy]);
assert.equal(native,'3 native and 12 Core static-text host histories passed\n');
const llbcSpec=save(file('llbc.json'),plain);
const contracts=new Contracts(out);
const hashes={unit:hash(doc),certificate:hash(cert),policy:hash(policy)};
mkdirSync(file('browser'));
mkdirSync(file('dist'));
copyFileSync(join(root,'browser/host.mjs'),file('browser/host.mjs'));
const controls=file('controls');
mkdirSync(join(controls,'browser'),{recursive:true});
mkdirSync(join(controls,'dist'));
save(join(controls,'browser/host.mjs'),[
  'export let formatCount, setElementText;',
  'export function install(f,s) {formatCount=f;setElementText=s;}',
].join('\n'));
let expected;
for (const name of ['legacy','llbc','ordinary','compact']) {
  const js=file('dist/'+name+'.mjs');
  if (name==='legacy') f.run(name,join(bin,'llbc-emit-js'),[llbc,js,join(root,'bindings.json')]);
  else if (name==='llbc') f.run(name,emit,['llbc',llbc,llbcSpec,js,'--host-bindings',policy]);
  else {
    const again=file('dist/'+name+'-repeat.mjs');
    for (const path of [js,again]) {
      absent(pair(path));
      f.run('emit-'+path.split('/').at(-1),name==='compact'?compact:emit,['aeneas',doc,spec,path,...argv]);
    }
    matchPair(js,again);
  }
  const surface=await contracts.surface(js,names);
  if (expected) contracts.compare(expected,surface,Object.fromEntries(names.map(n=>[n,n])));
  else expected=surface;
  const element={};
  globalThis.document={getElementById(id){assert.equal(id,'count');return element;}};
  try {
    assert.deepEqual(checkStaticText(await moduleAt(js),element),{valid:11,panics:5,invalid:23});
  } finally {
    delete globalThis.document;
  }
  const copy=join(controls,'dist',name+'.mjs');
  copyFileSync(js,copy);
  assert.equal(hash(js),hash(copy));
  await effects(controls,copy,name!=='legacy');
  hashes[name]=pair(js).map(hash);
}
contracts.check();
f.receipt.hashes=hashes;
f.receipt.complete=true;
f.save();
console.log('Aeneas static text, panic and subscript matched both original and shared LLBC. Checked imports refused malformed replies.');

// Use the same original input with a controlled import for fault injection.
// Neither the checked-in host nor any compiler artifact is rewritten.
async function effects(out,js,checked) {
  const api=await moduleAt(js);
  const {install}=await moduleAt(join(out,'browser/host.mjs'));
  const trace=[], token={};
  const fail=()=>{throw token;};
  function set(produce,sink) {
    trace.length=0;
    install(i=>{trace.push(['format',i]);return produce(i);},
      (...args)=>{trace.push(['write',...args]);return sink(...args);});
  }
  const poison=new Proxy({},{get(){throw Error('unexpected host projection');}});
  for (const text of ['', '🌱\0', 'a\né', 'e\u0301']) {
    set(()=>text,()=>poison);
    assert.equal(api.render(-0),undefined);
    assert.deepEqual(trace,[['format',-0],['write','count',text]]);
  }
  if (!checked) {
    // Pin the original trusted-host contract. The checked paths must
    // refuse the same malformed reply without invoking the sink.
    set(()=>7,()=>{});
    api.render(2);
    assert.deepEqual(trace,[['format',2],['write','count',7]]);
  } else for(const answer of [undefined,null,false,7,1n,Symbol(),new String('x'),poison,'\ud800','\udc00']) {
    set(()=>answer,fail);
    assert.throws(()=>api.render(2),{name:'TypeError',message:'Expected a Rust string slice'});
    assert.deepEqual(trace,[['format',2]]);
  }
  set(fail,fail);
  assert.throws(()=>api.render(7),e=>e===token);
  assert.deepEqual(trace,[['format',7]]);
  set(String,fail);
  assert.throws(()=>api.render(7),e=>e===token);
  assert.deepEqual(trace,[['format',7],['write','count','7']]);
  set(n=>{if(n===1)api.render(2);return String(n);},()=>{});
  api.render(1);
  assert.deepEqual(trace,[['format',1],['format',2],['write','count','2'],['write','count','1']]);
  set(fail,fail);
  assert.throws(()=>api.render(1n),RangeError);
  assert.deepEqual(trace,[]);
}
