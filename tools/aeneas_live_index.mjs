// Real LLBC and functional modules compiled independently from the same Rust.
import { llbcDecls } from './llbc.mjs';
import assert from 'node:assert/strict';
import {mkdirSync,writeFileSync} from 'node:fs';
import {join,resolve} from 'node:path';
import {isMainThread} from 'node:worker_threads';
import {runIndependentGroups} from './aeneas_parallel.mjs';
import {legacyReference} from './aeneas_legacy_reference.mjs';
import {absent,hash,load,matchPair,moduleAt,pair,read,root,run,save,success} from './cli_parity/checks.mjs';
import {requireLeanRejection} from './lean_rejection.mjs';
import {requireClosedCompletion} from './aeneas_completion.mjs';
import {falseClaim,mutateProgramCertificate,withoutSourceProofs} from './aeneas_certificate.mjs';
import {replaceUnique} from './record_rejection_checks.mjs';
import {bindFrontRemoval} from './aeneas_front_removal.mjs';
import {wrappingControls} from './aeneas_wrapping_store_controls.mjs';
import {arrayCases} from './aeneas_fixed_array_checks.mjs';
import {groups,selection} from './aeneas_live_vector_cases.mjs';
const [bundle,bin,out]=process.argv.slice(2).map(x=>resolve(x));
const emit=join(bin,'scalar-unit-emit'),reference=legacyReference(bin);
const args=['-j1','-M4096','-DElab.async=false','-DwarningAsError=true'];
const driver=join(root,'proof/RunAeneasScalar.lean');
const opts=['--edition=2024','-C','overflow-checks=on'];
const rust={RUSTUP_TOOLCHAIN:read(join(root,'rust-toolchain.toml')).match(/channel = "([^"]+)"/)[1]};
function signedOracle(update,api,rows) {
 // Replay the signed columns of the unchanged numeric-vector source.
 // remove has no checked functional decoder here. Feed its native output
 // to pass and pack and leave the remove and float columns uncounted.
 assert.equal(rows.length,13);
 const signed=rows.filter(r=>r[0]==='signed');
 assert.equal(signed.length,5);
 for(const [,i,x,read,first,removed,packed] of signed){
  assert.equal(x,[-2147483648,-4,0,1,2147483647][i]);
  const receiver=[17,x];
  if(update){
   assert.equal(api.signed_put(receiver,x),undefined);
   assert.equal(receiver[0],removed);
   assert.deepEqual(receiver.slice(1),packed.slice(0,-1));
   const after=packed.slice(0,-1);
   assert.equal(api.signed_pass(after),after);
   assert.equal(api.signed_pack(after,x),after);
   assert.deepEqual(after,packed);
  }else{
   assert.equal(api.signed_read(receiver,1),read);
   assert.equal(api.signed_first(receiver),first);
   assert.deepEqual(receiver,[17,x]);
  }
 }
 return signed.length*(update?3:2);
}
function mixedUpdateOracle(key,api,rows) {
 assert.equal(rows.length,12);
 for(const [n,b,...values] of rows){
  const next=values.pop();
  if(key==='mixedAppends'){
   const [tag,active,other,flag]=values,items=[];
   assert.equal(api.add(items,n),undefined);
   assert.deepEqual(items,[{tag,active}]);
   assert.equal(api.add_flag(items,b),undefined);
   assert.deepEqual(items,[{tag,active},{tag:other,active:flag}]);
  }else{
   const [before,after,packed]=values;
   const x=[!b],y=[!b];
   assert.equal(api.moved(x),x);
   assert.deepEqual(x,before);
   assert.equal(api.put(x,b),undefined);
   assert.deepEqual(x,after);
   assert.equal(api.pack(y,b),y);
   assert.deepEqual(y,packed);
  }
  if(next===null)assert.throws(()=>api.plus(n),{name:'Error',message:'Rust panic'});
  else assert.equal(api.plus(n),next);
 }
 return rows.length*(key==='mixedAppends'?3:4);
}

function updateOracle(key, api, names, rows) {
 const transfers=key==='transfers';
 assert.equal(rows.length,transfers?62:12);
 for(const row of rows){
  const [x,y,z]=row;
  const inputs=transfers?[[[...x]],[[...x],y],[[...x],y]]:[
   [[z],x,y],[[x],x,y],[[],x!==0],[[y],x,y,z],
  ];
  assert.equal(inputs.length,names.length);
  for(const [i,name] of names.entries()){
   const args=inputs[i],v=args[0];
   const result=api[name](...args);
   assert.equal(result,transfers&&i!==1?v:undefined,name+' result');
   assert.deepEqual(v,transfers?(i===0?x:z):row[i+3],name+' native');
  }
 }
 return rows.length*names.length;
}

function fixedNative({names,file,source,ok,api}){
 assert.deepEqual(names,Object.keys(arrayCases));
 const rows=names.flatMap(name=>arrayCases[name].map(args=>({name,args})));
 const harness=save(file('native.rs'),[
  '#[path='+JSON.stringify(source)+'] mod fixture;',
  'fn main(){std::panic::set_hook(Box::new(|_| {}));',
  ...rows.map(({name,args})=>'match std::panic::catch_unwind(|| fixture::'+name+'('+args.join(',')+
    ')){Ok(x)=>println!("{x}"),Err(_)=>println!("null"),}'),
  '}',
 ].join('\n'));
 ok('native-build','rustc',[...opts,harness,'-o',file('native')],rust);
 const results=ok('native',file('native'),[]).trim().split('\n').map(JSON.parse);
 assert.equal(results.length,160);
 assert.equal(results.length,rows.length);
 save(file('rows.json'),results);
 for(const [i,{name,args}] of rows.entries()){
   const call=()=>api[name](...args);
   if(results[i]===null)assert.throws(call,{name:'Error',message:'Rust panic'});
   else assert.equal(call(),results[i]);
 }
 return results.length;
}

async function group(key,checkpoint) {
 const {names,mode,exportMode,envelope,mixedUpdate,update,fixed,signed,optional,real,removal,source:filename}=selection(key);
 const d=join(out,key);mkdirSync(d);
 const file=x=>join(d,x);
 const env={LEAN_PATH:d+':'+process.env.LEAN_PATH};
 const invoke=(tag,exe,argv,e={})=>{
  const r=run(exe,argv,e);
  for(const k of ['stdout','stderr'])save(file(tag+'.'+k),r[k]??'');
  if(r.error||r.signal)console.error(key,tag,r.status,r.signal,r.error);
  checkpoint({record,command:{key,tag,exe,argv,status:r.status,signal:r.signal,error:r.error?.message}});
  return r;
 };
 const ok=(tag,exe,argv,e)=>success(invoke(tag,exe,argv,e),tag);
 const source=join(root,'tools/cli_equivalence',filename);
 const input=file('IndexInput.llbc'),lean=file('IndexInput.lean'),header=file('target.json');
 const doc=file('unit.json'),cert=file('Artifact.lean'),manifest=file('manifest.json');
 const roots=names.map(x=>'Live.'+x),unit=load.bind(null,doc);
 const record={source:hash(source),roots,refusals:[]};
 ok('charon',join(bundle,'charon'),['rustc','--preset=aeneas','--sysroot=default','--no-dedup-serialized-ast','--dest-file='+input,'--','--crate-type=lib','--out-dir='+d,...opts,source],rust);
 ok('extract',join(bundle,'aeneas'),['-backend','lean',input,'-dest',d,'-namespace','Live'],rust);
 if(removal){
  const raw=read(lean);
  save(file('Pristine.lean'),raw);record.pristine=hash(lean);
  const linked=bindFrontRemoval(raw);
  writeFileSync(lean,linked);
 }
 const kernel=[...args,'--root='+d];
 ok('source','lean',[...kernel,'-o',file('IndexInput.olean'),lean],env);
 const width=save(file('Width.lean'),'def main : IO Unit := IO.println System.Platform.numBits\n');
 const bits=Number(ok('width','lean',[...kernel,'--run',width],env).trim());
 const translated=load(input).translated;
 assert.equal(bits,64);assert.equal(translated.target_information.length,1);
 const [target]=translated.target_information;assert.equal(target.value.target_pointer_size,8);
 const binding={version:1,module_name:'IndexInput',target_key:target.key,pointer_bytes:8,lean_pointer_bits:bits,
  llbc_sha256:hash(input),llbc_bytes:Buffer.byteLength(read(input)),lean_sha256:hash(lean),lean_bytes:Buffer.byteLength(read(lean))};
 save(header,binding);
 const targetArgs=['--source-target64',header,input,lean];
 const exportArgs=(list,json,proof,flags,bindingName='unit.json')=>['-j1','-DwarningAsError=true','--run',driver,'IndexInput',list.join(','),json,proof,bindingName,'--closed-calls',...flags];
 const flags=fixed?[]:[mode];
 ok('export','lean',exportArgs(roots,doc,cert,[...targetArgs,...(exportMode?[exportMode]:flags)]),env);
 const checked=(label,p,completion='whole')=>{
  const r=invoke(label,'lean',[...kernel,p],env);
  if (r.status!==0)success(r,label);
  requireClosedCompletion(r,read(p),label,names.length,completion);
  for(const [,axioms] of r.stdout.matchAll(/depends on axioms: \[([^\]]*)\]/g))
    assert(axioms.split(',').every(a=>['propext','Classical.choice','Quot.sound'].includes(a.trim())));
 };
 checked('proof',cert);
 const original=read(doc),body=fixed||exportMode?unit():unit()[envelope];
 if(!fixed&&!exportMode)assert.deepEqual(Object.keys(unit()),[envelope]);
 assert.deepEqual(body.source_target,binding);
 assert.deepEqual(body.functions.map(x=>x.name),roots);
 // The packaged LLBC path emits in declaration order, independent of
 // the export filter order. Keep proof slots fixed and select the same
 // public order by original declaration identity for both byte comparisons.
 const declared=llbcDecls(translated.fun_decls).filter(d=>d?.src==='Normal'&&d.item_meta.is_local)
   .map(d=>d.item_meta.name.Untagged.elem.Ident?.[0]).filter(name=>names.includes(name));
 assert.deepEqual([...declared].sort(),[...names].sort());
 const policy={roots,exports:declared.map(name=>({name,function:names.indexOf(name)})),boundary:'checked_rust_scalars',
   source_artifacts:{module_name:'IndexInput',llbc:read(input),lean_module:read(lean)}};
 save(manifest,policy);
 const config=save(file('bindings.json'),{owned_collections:true,export_only:names});
 for(const label of ['legacy','aeneas','repeat']){
  const js=file(label+'.mjs');
  absent(pair(js));
  if(label==='legacy')ok(label,reference,[input,js,config],{PATH:''});
  else ok(label,emit,['aeneas',doc,manifest,js,...flags],{PATH:''});
  record[label]=pair(js).map(hash);
 }
 matchPair(file('aeneas.mjs'),file('repeat.mjs'));

 record.document=hash(doc);record.certificate=hash(cert);
 const api=await moduleAt(file('aeneas.mjs'));
 if(fixed){
  record.native=fixedNative({names,file,source,ok,api});
 }else{
  const oracle=mixedUpdate?'mixed_oracle':key==='recordOffsets'?'offset_oracle':key==='mixedProjections'?'projection_oracle':'native_oracle';
  ok('native-build','rustc',[...opts,'--cfg',oracle,source,'-o',file('native')],rust);
  const lines=ok('native',file('native'),[]).trim().split('\n');
  const rows=key==='rows'||key==='rowWrites'||key==='nestedRows'||key==='recordOptions'||key==='recordOffsets'?lines.map(l=>l.split(' ').map(JSON.parse)):lines.map(JSON.parse);
  save(file('rows.json'),rows);
  if(mixedUpdate){
   record.native=mixedUpdateOracle(key,api,rows);
  }else if(key==='wrappingStore'){
   assert.equal(rows.length,12);
   for(const [tag,active,saved,sibling,offset] of rows){
    const sample={tag,active};
    assert.equal(api.inc(sample),undefined);
    assert.deepEqual(sample,{tag:saved,active:sibling});
    if(offset===null)assert.throws(()=>api.plus(tag),{name:'Error',message:'Rust panic'});
    else assert.equal(api.plus(tag),offset);
   }
   record.native=2*rows.length;
  }else if(key==='wordReload'||key==='boolReload'){
   assert.equal(rows.length,12);
   for(const [n,b,answer,tag,active,increment,x,y] of rows){
    if(key==='wordReload'){
     const pixel={x:n,y:~n>>>0};
     if(increment===null)assert.throws(()=>api.add_one(pixel),{name:'Error',message:'Rust panic'});
     else assert.equal(api.add_one(pixel),increment);
     assert.deepEqual(pixel,{x,y});
    }else{
     const sample={tag:n,active:!b};
     assert.equal(api.toggle(sample,b),answer);
     assert.deepEqual(sample,{tag,active});
    }
   }
   record.native=rows.length;
  }else if(key==='recordOptions'||key==='recordOffsets'){
   assert.equal(rows.length,12);
   for(const [tag,active,x,y,present,a,b,offset] of rows){
    if(key==='recordOffsets'){
     if(offset===null)assert.throws(()=>api.plus(tag),{name:'Error',message:'Rust panic'});
     else assert.equal(api.plus(tag),offset);
    }
    const item={value:{tag,active}};
    const result=api.build(tag,active);
    assert.deepEqual(result,present?item:null);
    assert.deepEqual([api.opt(item),api.enabled(item),api.opt(result),api.enabled(result)],[x,y,a,b]);
   }
   record.native=(key==='recordOffsets'?6:5)*rows.length;
  }else if(key==='mixedProjections'){
   assert.equal(rows.length,12);
   for(const [n,b,...expected] of rows){
    const items=[{tag:n,active:!b},{tag:0,active:b}],matrix=[[n],[0,1,n+1]];
    assert.deepEqual([api.tags(items),api.inner(matrix),api.plus(n),api.active(items),
      api.nested(matrix),api.flag([[!b,b]])],expected);
   }
   record.native=6*rows.length;
  }else if(key==='nestedRows'){
   assert.equal(rows.length,12);
   for(const [n,b,x,y,z] of rows){
    const input=[[n],[14,5,(n+1)>>>0]],flags=[[!b,b]];
    assert.equal(api.nested(input),x);
    assert.equal(api.inner(input),y);
    assert.equal(api.flag(flags),z);
    assert.deepEqual(input,[[n],[14,5,(n+1)>>>0]]);
    assert.deepEqual(flags,[[!b,b]]);
   }
   record.native=3*rows.length;
  }else if(key==='rowWrites'){
   assert.equal(rows.length,12);
   for(const [n,b,x,y,tag1,active1,tag2,active2] of rows){
    const input=[];
    assert.equal(api.add(input,n),undefined);
    assert.deepEqual(input,[{tag:tag1,active:active1}]);
    assert.equal(api.add_flag(input,b),undefined);
    assert.deepEqual(input,[{tag:tag1,active:active1},{tag:tag2,active:active2}]);
    assert.deepEqual([input[0].tag,input[1].active],[x,y]);
   }
   record.native=2*rows.length;
  }else if(key==='rows'){
   assert.equal(rows.length,12);
   for(const [n,b,x,y,tag1,active1,tag2,active2] of rows){
    assert.deepEqual([n,b],[x,y]);
    const input=[{tag:tag1,active:active1},{tag:tag2,active:active2}],before=structuredClone(input);
    assert.equal(api.tags(input),x);
    assert.equal(api.active(input),y);
    assert.deepEqual(input,before);
   }
   record.native=2*rows.length;
  }else if(optional){
   assert.equal(rows.length,key==='optionalWords'?12:4);
   for(const [n,m,a,b,c,d] of rows){
    const wrapper=Object.freeze({value:Object.freeze([n,m])});
    assert.equal(api.first(wrapper),a);assert.equal(api.next(wrapper),b);
    assert.equal(api.first(null),c);assert.equal(api.next(null),d);
   }
   record.native=rows.length*4;
  }else if(removal){
   if(key==='pushFront'){
    assert.equal(rows.length,12);
    for(const [x,y,result,after] of rows){
     const v=[y];assert.equal(api.update(v,x),result);assert.deepEqual(v,after);
    }
    record.native=rows.length;
   }else if(key==='wordFront'||key==='ownedFront'){
    // The Rust oracle compares take with shift, including panic. Only the
    // mutable loan has a Rust-visible remainder. The owned JS boundary
    // also splices the original, checked separately against the reference.
    const remove=key==='ownedFront'?api.take:api.shift;
    assert.equal(rows.length,24);
    for(const [values,result,after] of rows){
     const input=values.slice();
     if(result===null)assert.throws(()=>remove(input),{name:'Error',message:'Rust panic'});
     else assert.equal(remove(input),result);
     assert.deepEqual(input,after);
    }
    record.native=rows.length;
   }else{
    const used=rows.filter(r=>r[0]===0);
    assert.equal(rows.length,20);assert.equal(used.length,10);
    for(const [,n,enabled,x,y,z,k] of used){
     const item={enabled,position:n},rest={enabled:!enabled,position:5},v=[item,rest];
     const removed=api.front(v);assert.equal(removed,item);assert.equal(v[0],rest);
     assert.deepEqual(removed,{enabled:x,position:y});assert.deepEqual(v,[{enabled:z,position:k}]);
    }
    record.native=used.length;
   }
  }else if(real){
   assert.equal(rows.length,13);
   const values=rows.filter(r=>r[0]==='real');
   assert.equal(values.length,8);
   const fromBits=s=>Buffer.from(s,'hex').readDoubleBE();
   for(const [,,x,read,first] of values){
    const v=Object.freeze([-0,fromBits(x)]);
    assert.equal(api.real_read(v,1),fromBits(read));
    assert.equal(api.real_first(v),fromBits(first));
   }
   record.native=2*values.length;
  }else if(signed){
   record.native=signedOracle(update,api,rows);
  }else if(update){
   record.native=updateOracle(key,api,names,rows);
  }else{
   assert.equal(rows.length,{index:36,offsets:48,field:12,paired:240}[key]);
   const compared=names.map(()=>0);
   for(const row of rows) for(const [i,name] of names.entries()){
    let args,expected;
    if(key==='paired'){
     // Only sum and difference retain both index observations in the source.
     if(row[0]!==[0,2][i])continue;
     args=[row[1]];expected=row[2];
    }else if(key==='field'){
     args=[i===0?{numbers:[row[0],4]}:{bits:[!row[1],row[1]]}];expected=row[i+2];
    }else{
     const start=key==='index'?1:2;
     args=name==='shared'?[row[0]]:[name==='flag'?row[1]:row[0],row[start]];
     expected=row[start+1+i];
    }
    const call=()=>api[name](...args);
    const before=structuredClone(args);
    if(expected===null)assert.throws(call,{name:'Error',message:'Rust panic'});
    else assert.equal(call(),expected);
    assert.deepEqual(args,before);compared[i]++;
   }
   assert.deepEqual(compared,names.map(()=>({index:36,offsets:48,field:12,paired:48}[key])));
   record.native=compared.reduce((a,b)=>a+b,0);
  }
 }
 const typings=save(file('compare.mts'),['legacy','aeneas'].map(x=>"import * as "+x+" from './"+x+".mjs';").join('\n')+
    '\nconst a:typeof legacy=aeneas,b:typeof aeneas=legacy;\n');
 ok('typescript',join(root,'node_modules/.bin/tsc'),['--noEmit','--strict','--module','NodeNext','--target','ES2022',typings]);
 await controls({key,file,doc,cert,original,policy,manifest,invoke,env,kernel,checked,record,exportArgs,roots,targetArgs});
 assert.equal(hash(doc),record.document);assert.equal(hash(cert),record.certificate);
 return record;
}

// Opaque LLBC provenance alone is insufficient. Rebind it to a contradictory
// ownership witness so these checks reach the typed Rust resolver.
function contradictoryWitness(file,original,policy,envelope,reject){
 return (label,change,reason)=>{
  const value=JSON.parse(original),spec=structuredClone(policy);
  const input=JSON.parse(spec.source_artifacts.llbc);
  const decls=llbcDecls(input.translated.fun_decls).filter(d=>d?.item_meta.is_local);
  const byName=name=>decls.find(d=>d.item_meta.name.Untagged.elem.Ident[0]===name);
  change(byName);
  const revised=save(file(label+'.llbc'),input);
  spec.source_artifacts.llbc=read(revised);
  const header=value[envelope].source_target;
  header.llbc_sha256=hash(revised);
  header.llbc_bytes=Buffer.byteLength(spec.source_artifacts.llbc);
  reject(label,save(file(label+'.json'),JSON.stringify(value)),save(file(label+'-manifest.json'),spec),reason);
 };
}

function checkCapacity({file,cert,invoke,env,kernel,record},counts) {
 const proof=read(cert);
 const claims=proof.split('\n').filter(l=>l.startsWith('theorem source_eq'));
 assert.equal(claims.length,counts.length);
 for(const [i,count] of counts.entries()){
  const domain='(capacity : p0.val.length + '+count+' ≤ 4294967295)';
  if(count)assert(claims[i].endsWith(' '+domain+' :'));
  else assert(!claims[i].includes('capacity'));
 }
 record.pushCounts=counts;
 if(counts[0]){
  // Drop just the first source theorem's capacity assumption, including
  // its derived facts. No stale proof names may cause the refusal.
  const first=proof.slice(proof.indexOf('theorem source_eq0 '),proof.indexOf('#print axioms source_eq0'));
  const wide=first.replace(' (capacity : p0.val.length + '+counts[0]+' ≤ 4294967295)','')
    .replace(/^  have room[01] : .+\n/gm,'').replace(counts[0]===1?'[room0,':'[room0,room1,','[');
  assert(!/capacity|room[01]/.test(wide));
  const invalid=save(file('NoCapacity.lean'),replaceUnique(proof,first,wide,'append domain'));
  falseClaim(invoke('no-capacity','lean',[...kernel,invalid],env),'unbounded pushes',invalid,'source_eq0');
 }
}

function updateControls({key,file,doc,cert,original,policy,invoke,env,kernel,checked,record,reject,refusedExport}){
 const transfers=key==='transfers';
 const document=JSON.parse(original).live_aeneas_update;
 checkCapacity({file,cert,invoke,env,kernel,record},transfers?[0,1,1]:[2,3,2,4]);
 if(transfers){
  // Identical functional state expressions have different Rust ABIs.
  assert.deepEqual(document.functions[1].body,document.functions[2].body);
  refusedExport('Live.bit',['--live-vector-updates'],'expected monomorphic direct functional call');
 }
 const contradictory=contradictoryWitness(file,original,policy,'live_aeneas_update',reject);
 const root=transfers?'moved':'append';
 contradictory('private-root',get=>get(root).item_meta.attr_info.public=false,'expected an unhosted word vector root');
 if(transfers){
  contradictory('wrong-effect',get=>{
   const a=get('moved'),b=get('pack');
   [a.item_meta.name,b.item_meta.name]=[b.item_meta.name,a.item_meta.name];
  },'functional vector update does not match its Rust ownership or push schedule');
 }
 checkChangedOperand({file,doc,cert,original,document,invoke,env,kernel,checked},transfers?0:1,2);
}

function checkChangedOperand({file,doc,cert,original,document,invoke,env,kernel,checked},slot,replacement){
 // Change one source operand and every corresponding encoding witness.
 // The callee and JSON proofs must pass before rejecting the source equation.
 const proof=read(cert);
 const from=JSON.stringify(['param',slot]),to=JSON.stringify(['param',replacement]);
 const forged=mutateProgramCertificate(proof,0,'.param '+slot,'.param '+replacement,from,to);
 const bad=save(file('WrongInput.lean'),forged);
 const coherent=save(file('BytesOnly.lean'),withoutSourceProofs(forged));
 // A borrowed push and an owned push can share the exact same tree.
 // Anchor the mutation to its declaration, including the unique root name.
 const first=JSON.stringify(document.functions[0]);
 const changed=replaceUnique(first,from,to,'source argument');
 writeFileSync(doc,replaceUnique(original,first,changed,'first function'));
 try{
  checked('coherent-bytes',coherent,'callee-only');
  falseClaim(invoke('forged-source','lean',[...kernel,bad],env),'wrong argument',bad,'source_eq0');
  falseClaim(invoke('stale-bytes','lean',[...kernel,cert],env),'stale argument document',cert,'json_matches');
 }finally{writeFileSync(doc,original)}
 checked('restored',cert);
}

// A fixed array exists only inside the function. Its extent comes from
// the typed list. Out-of-range selectors are runtime panics, never refusals.
function fixedControls({file,doc,cert,original,policy,manifest,invoke,env,kernel,checked,record,reject}){
 const document=JSON.parse(original);
 const change=(label,mutate,reason)=>{
  const unit=JSON.parse(original);
  mutate(unit.functions[0].body[3],unit);
  assert.notDeepEqual(unit,document);
  reject(label,save(file(label+'.json'),unit),manifest,reason);
 };
 const length='expected 1 to 256 private u32 array elements';
 const item='expected a literal, parameter or local array element';
 change('empty-array',a=>a[1]=[],length);
 change('oversize-array',a=>a[1]=Array(257).fill(['literal',0]),length);
 change('nonarray',a=>a[1]={},length);
 change('wrong-element-type',a=>a[1][0]=['local',0],'fixed array element must be u32');
 change('computed-item',a=>a[1][0]=['cast','u32',['param',0]],item);
 change('array-call',a=>a[1][0]=['call','Live.repeat',[]],item);
 change('narrow-index',a=>a[2]=['param',2],'fixed array index must be usize');
 change('wrong-width',(_,u)=>u.source_target.pointer_bytes=4,'Aeneas pointer admission requires explicit matching 64-bit');
 change('missing-header',(_,u)=>delete u.source_target,'pointer-aware Aeneas requires source_target');
 for(const role of ['lean_module','llbc']){
   const spec=structuredClone(policy);
   spec.source_artifacts[role]+=' ';
   reject('stale-'+role,doc,save(file('wrong-'+role+'.json'),spec),'Aeneas source artifact byte binding mismatch');
 }
 const unbound=structuredClone(policy);
 delete unbound.source_artifacts;
 reject('missing-bindings',doc,save(file('unbound.json'),unbound),'unsupported Aeneas result/effect node');
 assert.equal(record.refusals.length,12);
 checkChangedOperand({file,doc,cert,original,document,invoke,env,kernel,checked},0,1);
}

function reloadControls({key,file,doc,cert,original,policy,manifest,invoke,env,kernel,checked,reject,roots,exportArgs,targetArgs}) {
 const word=key==='wordReload';
 const name=word?'add_one':'toggle';
 const shape='expected an exact single-field state pair';
 const bodyError='expected a transfer with reset or two checked writes and a return';
 const witness=contradictoryWitness(file,original,policy,'live_aeneas_pair',reject);
 const forge=(label,mutate,reason='expected a closed scalar field update')=>witness(label,get=>{
  const f=get(name);
  mutate(f,f.body.Structured.body.statements);
 },reason);
 forge('shared-receiver',f=>f.signature.inputs[0].Untagged.Ref[2]='Shared');
 forge('binder',f=>f.generics.regions[0].late_bound=false);
 forge('hosted',f=>f.item_meta.is_extern=true,'standalone updates require an unhosted source');
 forge('missing-reload',(_,s)=>s.splice(word?4:5,1),'invalid word update storage or value');
 const change=(label,mutate,reason)=>{
  const next=JSON.parse(original),u=next.live_aeneas_pair;
  mutate(u,u.functions[0].body);
  assert.notDeepEqual(next,JSON.parse(original));
  reject(label,save(file(label+'.json'),JSON.stringify(next)),manifest,reason);
 };
 change('wrong-width',u=>u.source_target.pointer_bytes=4,'Aeneas pointer admission requires explicit matching 64-bit');
 change('wrong-field',u=>u.records[0].fields[0].name='other','functional product does not match the original Rust record');
 change('pair-order',u=>u.records[1].fields.reverse(),shape);
 change('stale-result',(_,b)=>(word?b[3]:b)[1][2][0]=['field',0,word?0:1,['param',0]],bodyError);
 change('stale-update',(_,b)=>(word?b[3]:b)[1][2][1][2][word?0:1]=['field',0,word?0:1,['param',0]],bodyError);
 if(word)change('different-target',(_,b)=>{
  b[2][1][2]=1;
  b[3][1][2][1][2]=[['field',0,0,['param',0]],['local',0]];
 },'state pair disagrees with the checked store or reload');
 const privateDoc=file('private.json'),privateProof=file('Private.lean');
 const r=invoke('private-export','lean',exportArgs(roots,privateDoc,privateProof,[...targetArgs,'--private-product-results'],'private.json'),env);
 success(r,'private-export');
 checked('private-proof',privateProof);
 assert.deepEqual(load(privateDoc).private_aeneas_result,JSON.parse(original).live_aeneas_pair);
 reject('private-envelope',privateDoc,manifest,shape);
 // Bind a false increment or sibling to its exact bytes. Only the
 // original source equation can reject the byte-coherent artifact.
 const [a,b,from,to]=word?
  ['.literal ⟨1, by decide⟩','.literal ⟨2, by decide⟩','["literal",1]','["literal",2]']:
  ['.field 0 0 (.param 0)','.literal ⟨0, by decide⟩','["field",0,0,["param",0]]','["literal",0]'];
 const changed=mutateProgramCertificate(read(cert),0,a,b,from,to);
 // A literal is a leaf. Its byte witness uses rfl in place of the field rule.
 const forged=word?changed:replaceUnique(changed,'byte_node encodeExpr_field_bytes [bytes_chunk1]','rfl','sibling encoding');
 const bad=save(file('WrongStore.lean'),forged);
 const coherent=save(file('BytesOnly.lean'),withoutSourceProofs(forged));
 writeFileSync(doc,replaceUnique(original,from,to,'reload operand'));
 try{
  checked('coherent-bytes',coherent,'callee-only');
  falseClaim(invoke('forged-source','lean',[...kernel,bad],env),'wrong store',bad,'source_eq0');
  falseClaim(invoke('stale-bytes','lean',[...kernel,cert],env),'stale reload document',cert,'json_matches');
  reject('wrong-operand',doc,manifest,word?'state pair disagrees with the checked store or reload':bodyError);
 }finally{writeFileSync(doc,original)}
 checked('restored',cert);
}

// Re-hashing the original module after changing a dictionary cannot
// authorize the scalar root in either mixed collection mode.
function changeOffsetCopy(get) {
 const steps=get('plus').body.Structured.body.statements;
 const [step]=steps.filter(s=>s.kind.Assign?.[1]?.BinaryOp);
 const role=step.kind.Assign[1].BinaryOp[1].Copy[1].Untagged.kind.TraitImpl;
 assert(Number.isSafeInteger(role.id));
 role.id++;
}
function mixedUpdateControls({key,mode,file,cert,invoke,env,kernel,record,doc,original,policy,manifest,envelope,malformed,reject,refusedExport}){
 const rows=key==='mixedAppends';
 const updates='expected live vector updates and independent checked scalar offsets';
 const offset='Aeneas checked offset disagrees with its Rust declaration';
 // The capacity domain belongs only to actual pushes. The offset and
 // identity transfer remain unconditional, even in a combined file.
 checkCapacity({file,cert,invoke,env,kernel,record},rows?[1,0,1]:[1,0,0,1]);
 refusedExport('Live.plus',[mode],updates,'OnlyOffset');
 refusedExport(rows?'Live.add':'Live.put',[mode],updates,'OnlyPush');
 reject('update-only',doc,manifest,'expected closed live vector transfers or push chains',['--live-vector-updates']);
 reject('read-only',doc,manifest,'expected independent vector reads and checked scalar offsets',['--mixed-vector-reads']);
 malformed('changed-constant',u=>u.functions[1].body[2][1]++,offset);
 malformed('changed-arithmetic',u=>u.functions[1].body[0]='sub',offset);
 malformed('unchecked-offset',u=>u.functions[1].body[0]='mul','expected a checked u32 offset');
 malformed('changed-element',u=>u.functions[0].parameters[0].vector='u32');
 const contradictory=contradictoryWitness(file,original,policy,envelope,reject);
 contradictory('wrong-offset-copy',changeOffsetCopy,offset);
 contradictory('private-offset',get=>get('plus').item_meta.attr_info.public=false,'expected an unhosted word vector root');
 if(rows){
  const mismatch='Aeneas row operation disagrees with the Rust vector, projection or initializer';
  malformed('changed-flag',u=>u.functions[0].body[3][2][1][1]=true,mismatch);
  malformed('wrong-record',u=>u.records[0].name='Live.Other',mismatch);
  contradictory('lost-loan',get=>{
   get('add').body.Structured.body.statements[2].kind.Assign[1].Ref.kind='Shared';
  },'word vector move, borrow or result mismatch');
 }else{
  const {functions}=JSON.parse(original)[envelope];
  assert.deepEqual(functions[0].body,functions[3].body);
  // The two push bodies are identical in functional IR. Keep the Rust
  // witness for borrowed put separate from the two owning operations.
  malformed('lost-move',u=>u.functions[2].body=['ret',['param',1]]);
  contradictory('wrong-effect',get=>{
   const a=get('moved'),b=get('pack');
   [a.item_meta.name,b.item_meta.name]=[b.item_meta.name,a.item_meta.name];
  },'functional vector update does not match its Rust ownership or push schedule');
 }
}

async function controls({key,file,doc,cert,original,policy,manifest,invoke,env,kernel,checked,record,exportArgs,roots,targetArgs}) {
 const {mode,envelope,mixedUpdate,update,fixed,signed,optional,real,removal}=selection(key);
 const options=key==='recordOptions'||key==='recordOffsets';
 const mismatch='Aeneas optional record disagrees with the checked Rust caller';
 const invalid=options?'expected a direct optional field read or fresh conditional record':removal?'expected a checked vector front removal':real?'expected direct f64 vector reads':update||mixedUpdate?'expected closed live vector transfers or push chains':'expected a closed live vector read with a checked u32 selector';
 const reject=(name,input,spec=manifest,reason=invalid,flags=fixed?[]:[mode])=>{
  const js=file(name+'.mjs');absent(pair(js));
  const r=invoke(name,emit,['aeneas',input,spec,js,...flags],{PATH:''});
  const expected='scalar unit refused: '+reason;
  requireLeanRejection(r,key+'/'+name+' expected '+expected+'\n'+r.stderr,expected);
  assert.equal(r.stdout,'');
  if(key==='wrappingStore')assert.equal(r.stderr,expected+'\n');
  else if(reason===invalid)assert.equal(r.stderr.trim(),expected);
  absent(pair(js));record.refusals.push(name);
 };
 // The batch process itself must succeed. Only its single, exact
 // semantic refusal is evidence and neither artifact may exist.
 const refusedExport=(name,flags,reason,tag='refused',args=targetArgs,context=env)=>{
  const failed=[file(tag+'.json'),file(tag==='refused'?'Refused.lean':tag+'.lean')];
  absent(failed);
  const requests=save(file(tag+'-requests.json'),[
   exportArgs([name],...failed,[...args,...flags]).slice(4),
  ]);
  const outcomes=file(tag+'-outcomes.json');
  const proc=invoke(tag+'-export','lean',['-j1','-DwarningAsError=true','--run',driver,'--batch','IndexInput',requests,outcomes],context);
  success(proc,'refused export batch');
  assert.equal(proc.stdout,'');assert.equal(proc.stderr,'');
  assert.deepEqual(load(outcomes),[{exit_code:1,error:reason}]);
  absent(failed);record.refusals.push(name);
 };
 if(key==='wrappingStore'){
  wrappingControls({file,doc,cert,original,policy,manifest,invoke,env,kernel,checked,reject,refusedExport});
  return;
 }
 if(fixed){
  fixedControls({file,doc,cert,original,policy,manifest,invoke,env,kernel,checked,record,reject});
  return;
 }
 reject('ordinary',doc,manifest,'Aeneas scalar JSON:',[]);
 if(key==='wordReload'||key==='boolReload'){
  reloadControls({key,file,doc,cert,original,policy,manifest,invoke,env,kernel,checked,record,reject,roots,exportArgs,targetArgs});
  return;
 }
 const projected=key==='mixedProjections';
 const independent='expected independent vector reads and checked scalar offsets';
 reject('private',save(file('private.json'),original.replace(envelope,'private_aeneas_result')),
   manifest,projected?independent:mixedUpdate?'expected live vector updates and independent checked scalar offsets':invalid);
 const malformed=(name,mutate,reason)=>{
  const value=JSON.parse(original);mutate(value[envelope]);
  assert.notDeepEqual(value,JSON.parse(original));
  reject(name,save(file(name+'.json'),JSON.stringify(value)),manifest,reason);
 };
 malformed('bad-width',u=>u.source_target.pointer_bytes=4,'Aeneas pointer admission requires explicit matching 64-bit');
 malformed('hidden',u=>u.functions.push({...u.functions[0],name:'Live.extra'}));
 if(removal)malformed('other-root',u=>u.functions[0].name='Live.extra');
 else malformed('misordered',u=>u.functions.reverse());
 if(!options)malformed('result',u=>u.functions[0].result=key==='optionalFlags'?'u32':'bool');
 const sink=u=>key==='index'?u.functions[0].body:u.functions[0].body[3];
 if(optional){
  const root=u=>u.functions[0],read=u=>root(u).body[3];
  malformed('bare',u=>root(u).parameters[0]=root(u).parameters[0].option);
  malformed('extra',u=>root(u).parameters.push('u32'));
  malformed('wrong-vector',u=>root(u).parameters[0].option.vector=key==='optionalFlags'?'u32':'bool');
  malformed('extra-payload',u=>root(u).parameters[0].option.other=1,'Aeneas scalar JSON:');
  malformed('wrong-fallback',u=>root(u).body[2][1]=key==='optionalFlags'?['literal',0]:['boolean',false]);
  malformed('bad-fallback',u=>root(u).body[2][1][1]=key==='optionalFlags'?1:2**32);
  malformed('wrong-subject',u=>root(u).body[1]=['local',0]);
  malformed('outside',u=>read(u)[3][2][1]=2**32);
  malformed('max-index',u=>read(u)[3][2][1]=0xffffffff);
  malformed('wrong-index-width',u=>read(u)[3][1]='u32');
  malformed('not-a-local',u=>read(u)[2]=['param',0]);
  malformed('bad-slot',u=>read(u)[2]=['local',1]);
  malformed('swapped-arms',u=>root(u).body.splice(2,2,read(u),root(u).body[2]));
 }else if(removal){
  const pushed=key==='pushFront',owned=key==='ownedFront';
  const item=u=>pushed?u.functions[0].body[3]:owned?u.functions[0].body[2]:u.functions[0].body;
  const contradictory=contradictoryWitness(file,original,policy,envelope,reject);
  contradictory('shared-receiver',get=>{
   const inputs=get(roots[0].split('.')[1]).signature.inputs;
   if(owned)inputs[0]=structuredClone(get('shift').signature.inputs[0]);
   const receiver=inputs[0].Untagged.Ref;
   assert.equal(receiver[2],'Mut');
   receiver[2]='Shared';
  },'expected a closed word vector receiver');
  malformed('wrong-product',u=>item(u)[2]=3);
  malformed('wrong-vector',u=>item(u)[3]=pushed?['param',0]:['local',0]);
  malformed('wrong-element',u=>item(u)[1]='bool');
  malformed('returned-item',u=>u.records.at(-1).fields[0].name='snd');
  malformed('lost-remainder',u=>u.records.at(-1).fields[1].ty='u32');
  malformed('hidden-record',u=>u.records.push(structuredClone(u.records[0])));
  if(pushed){
   malformed('moved-argument',u=>u.functions[0].body[2][3][1]=0);
   malformed('wrong-order',u=>u.functions[0].body[2][0]='vector_remove_front');
  }else{
   const abi='Aeneas removal disagrees with the Rust vector or call order';
   if(owned||key==='wordFront'){
    // Identical Remove(0) actions cannot substitute for each other's
    // original Rust receiver or returned functional product.
    const unit=JSON.parse(original),spec=structuredClone(policy);
    spec.roots[0]=unit[envelope].functions[0].name=owned?'Live.shift':'Live.take';
    reject(owned?'borrowed-root':'owned-root',save(file('swap.json'),JSON.stringify(unit)),save(file('swap-spec.json'),spec),abi);
    if(owned){
     malformed('returned-tail',u=>u.functions[0].body[3][1][2]=1);
     malformed('wrong-local',u=>u.functions[0].body[3][1][3][1]=1);
     malformed('wrong-slot',u=>u.functions[0].body[1].record=1);
     malformed('unprojected',u=>u.functions[0].body=item(u));
     malformed('wrong-owner',u=>u.functions[0].body[3][1][1]=1);
    }
   }else{
    malformed('wrong-nominal',u=>u.records[0].name='Live.Other',abi);
    malformed('wrong-field',u=>u.records[0].fields[0].name='other',abi);
    malformed('reordered',u=>u.records[0].fields.reverse(),abi);
   }
   const retag=JSON.parse(original),selected=structuredClone(policy);
   selected.roots[0]=retag[envelope].functions[0].name='Live.second';
   reject('other-index',save(file('other.json'),JSON.stringify(retag)),save(file('second.json'),selected),abi);
  }
 }else if(real){
  const wrong='expected a closed live vector read with a checked u32 selector';
  const mismatch='Aeneas f64 read disagrees with Rust element or selector';
  reject('ordinary-vector',doc,manifest,wrong,['--live-vector-reads']);
  malformed('swapped-type',u=>u.functions[0].parameters[0].vector='i32');
  malformed('selector-type',u=>u.functions[0].parameters[1]='f64');
  malformed('bad-cast',u=>u.functions[0].body[2][1][1]='u32',wrong);
  malformed('rebound',u=>u.functions[0].body[3][3][1]=1,wrong);
  malformed('changed-selector',u=>u.functions[1].body[3][2][1]=3,mismatch);
  malformed('wrong-result-type',u=>u.functions[1].result='i32');
  // Preserve the complete Rust witness and its hashes. A different Rust
  // root with the same index but a signed payload must still fail.
  const retag=JSON.parse(original),selection=structuredClone(policy);
  selection.roots[0]=retag[envelope].functions[0].name='Live.signed_read';
  reject('signed-witness',save(file('signed-witness.json'),JSON.stringify(retag)),
    save(file('signed-manifest.json'),selection),mismatch);
 }else if(signed){
  const body=u=>u.functions[0].body;
  const op=u=>update?body(u):body(u)[3];
  malformed('unsigned-tag',u=>op(u)[1]='u32');
  malformed('unsigned-array',u=>u.functions[0].parameters[0].vector='u32');
  malformed('unsigned-payload',u=>u.functions[0].parameters[1]=update?'u32':'i32');
  malformed('swapped-role',u=>op(u)[2]=['param',1]);
  malformed('bad-index-or-item',u=>op(u)[3]=['param',0]);
  malformed('float-vector',u=>u.functions[0].parameters[0].vector='f64','Aeneas scalar JSON:');
  const plain=save(file('unwrapped.json'),JSON.parse(original)[envelope]);
  reject('unwrapped',plain,manifest,'Aeneas scalar JSON:',[]);
 }else if(mixedUpdate){
  mixedUpdateControls({key,mode,file,cert,invoke,env,kernel,record,doc,original,policy,manifest,envelope,malformed,reject,refusedExport});
 }else if(key==='rowWrites'){
  const mismatch='Aeneas row operation disagrees with the Rust vector, projection or initializer';
  reject('wrong-mode',doc,manifest,'expected a closed live vector read with a checked u32 selector',['--live-vector-reads']);
  const call=u=>u.functions[0].body;
  const init=u=>call(u)[3][2];
  malformed('extra-parameter',u=>u.functions[0].parameters.push('u32'));
  malformed('substituted-vector',u=>u.functions[1].parameters[0].vector='bool');
  malformed('changed-constant',u=>init(u)[1][1]=true,mismatch);
  malformed('changed-number',u=>u.functions[1].body[3][2][0][1]=18,mismatch);
  malformed('wrong-layout',u=>u.records[0].name='Live.Other',mismatch);
  malformed('renamed',u=>u.records[0].fields[0].name='other',mismatch);
  malformed('lost-argument',u=>init(u)[0]=['literal',7]);
  malformed('duplicate-argument',u=>init(u)[1]=['param',1]);
  malformed('bad-slot',u=>init(u)[0][1]=0);
  malformed('wrong-operand',u=>call(u)[2][1]=1);
  malformed('wrong-record',u=>call(u)[3][1]=1);
  malformed('wrong-element',u=>call(u)[1].record=1);
  malformed('hidden-record',u=>u.records.push(structuredClone(u.records[0])));
  malformed('computed-field',u=>init(u)[0]=['add',['param',1],['literal',0]]);
  malformed('overflow',u=>u.functions[1].body[3][2][0][1]=2**32);
  malformed('non-boolean',u=>init(u)[1][1]=0);
  malformed('unexpected-call',u=>call(u)[3]=['call','Live.extra',[]]);
  const contradictory=contradictoryWitness(file,original,policy,envelope,reject);
  const stmt=(get,name,n)=>get(name).body.Structured.body.statements[n].kind;
  contradictory('changed-rust-literal',get=>{
   stmt(get,'add_flag',6).Assign[1].Aggregate[1][0].Const.Untagged.kind.Integer.Unsigned[1]='18';
  },mismatch);
  contradictory('wrong-copy',get=>{
   stmt(get,'add',5).Assign[1].Use[0].Copy[1].Untagged.kind.TraitImpl.id=99999;
  },'word vector move, borrow or result mismatch');
  contradictory('wrong-loan',get=>{
   stmt(get,'add_flag',2).Assign[1].Ref.kind='Shared';
  },'word vector move, borrow or result mismatch');
  contradictory('wrong-release',get=>{
   stmt(get,'add',7).StorageDead=3;
  },'word vector move, borrow or result mismatch');
 }else if(update){
  reject('wrong-mode',doc,manifest,'expected a closed live vector read with a checked u32 selector',['--live-vector-reads']);
  malformed('unexpected-call',u=>u.functions[0].body=['call','Live.extra',[]]);
  malformed('element',u=>u.functions[0].parameters[0].vector='u8');
  if(key==='transfers'){
   malformed('borrowed-result',u=>u.functions[0].body=['ret',['param',1]]);
   malformed('wrong-slot',u=>u.functions[1].body[3][1]=0);
  }else{
   malformed('bad-base',u=>u.functions[0].body[3][2]=['param',0]);
   malformed('stale',u=>u.functions[1].body[3][3][2]=['local',0]);
   malformed('missing-slot',u=>u.functions[0].body[3][3]=['param',1]);
   malformed('wrong-binder',u=>u.functions[0].body[1].vector='bool');
   malformed('swap',u=>{
    const first=u.functions[0].body;
    first[2][3][1]=2;first[3][3][1]=1;
   },'functional vector update does not match its Rust ownership or push schedule');
  }
 }else if(options){
  malformed('wrong-identity',u=>u.records[0].name='Live.Other',mismatch);
  malformed('renamed',u=>u.records[0].fields[1].name='visible',mismatch);
  malformed('fallback',u=>u.functions[0].body[5][1][1]=4,mismatch);
  malformed('projection',u=>{
   const f=u.functions[0];f.result='bool';
   f.body[4][1][2]=1;f.body[5][1]=['boolean',false];
  },mismatch);
  malformed('swapped-result',u=>{
   const op=u.functions[2].body;
   [op[2],op[3]]=[op[3],op[2]];
  },mismatch);
  malformed('constant-field',u=>u.functions[2].body[2][1][3][2][1]=['boolean',false],mismatch);
  malformed('wrong-shape',u=>u.functions[0].body[2][1]='u32','functional optional record layout mismatch');
  const contradictory=contradictoryWitness(file,original,policy,envelope,reject);
  if(key==='recordOffsets'){
   malformed('changed-increment',u=>u.functions[3].body[2][1]=2,mismatch);
   malformed('substituted-addition',u=>u.functions[3].body[0]='sub',mismatch);
   refusedExport('Live.plus',[mode],invalid,'ScalarOnly');
   contradictory('wrong-offset-copy',changeOffsetCopy,'invalid optional record Copy witness');
   contradictory('private-companion',get=>get('plus').item_meta.attr_info.public=false,
    'expected a closed public optional record source');
   contradictory('unsafe-companion',get=>get('plus').signature.is_unsafe=true,
    'expected a closed public optional record source');
  }
  contradictory('unsafe',get=>get('opt').signature.is_unsafe=true,'expected a closed public optional record source');
  contradictory('wrong-copy',get=>{
   const arm=get('opt').body.Structured.body.statements[1].kind.Switch.branches[1].statements;
   arm[2].kind.Assign[1].Use[0].Copy[1].Untagged.kind.TraitImpl.id=99999;
  },'invalid optional record Copy witness');
 }else if(projected){
  const row='Aeneas row operation disagrees with the Rust vector, projection or initializer';
  const nested='Aeneas nested read disagrees with the Rust row, leaf or selectors';
  malformed('changed-field',u=>{u.functions[0].body[3][1][2]=1;u.functions[0].result='bool'},row);
  malformed('changed-nominal',u=>u.records[0].name='Live.Other',row);
  malformed('outer-index',u=>u.functions[1].body[2][3][2][1]=2,nested);
  malformed('inner-index',u=>u.functions[1].body[3][3][2][1]=1,nested);
  malformed('changed-offset',u=>u.functions[2].body[0]='mul','expected a checked u32 offset');
  const offsetError='Aeneas checked offset disagrees with its Rust declaration';
  malformed('changed-constant',u=>u.functions[2].body[2][1]++,offsetError);
  malformed('changed-arithmetic',u=>u.functions[2].body[0]='sub',offsetError);
  malformed('cross-root',u=>u.functions[2].body=['call','Live.tags',[['param',0]]],'expected a checked u32 offset');
  malformed('stale-row',u=>u.functions[4].body[3][2]=['param',0]);
  malformed('wrong-width',u=>u.functions[5].body[3][3][1]='u32');
  const contradictory=contradictoryWitness(file,original,policy,envelope,reject);
  contradictory('wrong-offset-copy',changeOffsetCopy,offsetError);
  contradictory('wrong-release',get=>{
   get('tags').body.Structured.body.statements[8].kind.Drop.fn_ptr.generics.regions[0].Body=8;
  },'word vector release or unwind mismatch');
  contradictory('wrong-receiver',get=>{
   get('inner').body.Structured.body.statements[7].kind.Assign[1].Ref.place.kind.Projection[0].kind.Local=5;
  },'word vector move, borrow or result mismatch');
 }else if(key==='nestedRows'){
  const mismatch='Aeneas nested read disagrees with the Rust row, leaf or selectors';
  const first=u=>u.functions[1].body[2],second=u=>u.functions[1].body[3];
  malformed('outer-index',u=>first(u)[3][2][1]=2,mismatch);
  malformed('inner-index',u=>second(u)[3][2][1]=1,mismatch);
  malformed('bad-vector',u=>u.functions[0].parameters[0].vector.vector='u8');
  malformed('bad-row',u=>u.functions[1].body[1].vector='bool');
  malformed('outer-type',u=>first(u)[1].vector='bool');
  malformed('inner-type',u=>second(u)[1]='bool');
  malformed('outer-operand',u=>first(u)[2][1]=1);
  malformed('inner-operand',u=>second(u)[2]=['param',0]);
  malformed('stale-local',u=>second(u)[2][1]=1);
  malformed('outer-width',u=>first(u)[3][1]='u32');
  malformed('inner-width',u=>second(u)[3][1]='u32');
  malformed('outer-limit',u=>first(u)[3][2][1]=0xffffffff);
  malformed('inner-limit',u=>second(u)[3][2][1]=0xffffffff);
  malformed('negative',u=>second(u)[3][2][1]=-1);
  malformed('overflow',u=>first(u)[3][2][1]=2**32);
  malformed('malformed-leaf',u=>u.functions[2].result='u32');
  malformed('extra-operand',u=>u.functions[0].parameters.push('u32'));
  malformed('unused-record',u=>u.records=[{name:'Live.Unused',fields:[{name:'tag',ty:'u32'}]}]);
  const contradictory=contradictoryWitness(file,original,policy,envelope,reject);
  const flow='word vector move, borrow or result mismatch';
  const call='word vector call or instantiation mismatch';
  for(const [id,change,reason] of [
    ['receiver',s=>{s[7].Assign[1].Ref.place.kind.Projection[0].kind.Local=5;},flow],
    ['index-outer',s=>{s[6].Call.call.func.Regular.generics.regions[0].Body=1;},call],
    ['index-inner',s=>{s[9].Call.call.func.Regular.generics.regions[0].Body=10;},call],
    ['width',s=>{s[9].Call.call.args[1].Const.Untagged.kind.Integer.Unsigned[0]='U32';},call],
    ['cleanup',s=>{s[9].Call.on_unwind.statements[0].kind.Drop.fn_ptr.generics.regions[0].Body=16;},
      'word vector release or unwind mismatch'],
    ['copy',s=>{s[10].Assign[1].Use[0].Copy[1].Untagged.kind.TraitImpl.id=99999;},flow],
    ['release',s=>{s[14].Drop.place.kind.Local=4;},'word vector release or unwind mismatch'],
  ]){
   contradictory('wrong-'+id,get=>change(get('inner').body.Structured.body.statements.map(s=>s.kind)),reason);
  }
 }else if(key==='rows'){
  const mismatch='Aeneas row operation disagrees with the Rust vector, projection or initializer';
  const body=u=>u.functions[0].body;
  const index=u=>body(u)[2][3];
  malformed('changed-index',u=>index(u)[2][1]=1,mismatch);
  malformed('changed-field',u=>{body(u)[3][1][2]=1;u.functions[0].result='bool'},mismatch);
  malformed('wrong-layout',u=>u.records[0].name='Live.Other',mismatch);
  malformed('renamed',u=>u.records[0].fields[0].name='other',mismatch);
  malformed('max-index',u=>index(u)[2][1]=0xffffffff);
  malformed('outside',u=>index(u)[2][1]=2**32);
  malformed('negative',u=>index(u)[2][1]=-1);
  malformed('wrong-width',u=>index(u)[1]='u32');
  malformed('wrong-record',u=>body(u)[1].record=1);
  malformed('wrong-row',u=>body(u)[2][1].record=1);
  malformed('wrong-operand',u=>body(u)[2][2][1]=1);
  malformed('wrong-projection',u=>body(u)[3][1][1]=1);
  malformed('wrong-local',u=>body(u)[3][1][3][1]=1);
  malformed('unknown-field',u=>body(u)[3][1][2]=2);
  const contradictory=contradictoryWitness(file,original,policy,envelope,reject);
  const stmt=(get,name,n)=>get(name).body.Structured.body.statements[n].kind;
  contradictory('wrong-copy',get=>{
   stmt(get,'active',6).Assign[1].Use[0].Copy[1].Untagged.kind.TraitImpl.id=99999;
  },'word vector move, borrow or result mismatch');
  contradictory('wrong-release',get=>{
   stmt(get,'tags',8).Drop.fn_ptr.generics.regions[0].Body=8;
  },'word vector release or unwind mismatch');
 }else if(key==='paired'||key==='field'){
  const read=u=>key==='paired'?u.functions[0].body[2]:u.functions[0].body;
  malformed('literal-width',u=>read(u)[3][1]='u32');
  malformed('max-index',u=>read(u)[3][2][1]=0xffffffff);
  malformed('outside',u=>read(u)[3][2][1]=2**32);
  malformed('non-literal',u=>read(u)[3][2]=['param',1]);
  malformed('wrong-item',u=>read(u)[1]='bool');
  if(key==='paired'){
   malformed('wrong-index',u=>read(u)[2][1]=2);
   malformed('reused',u=>u.functions[0].body[3][3][2][1]=0);
   malformed('reversed',u=>u.functions[1].body[3][3]=['sub',['local',1],['local',0]]);
   malformed('wrapping',u=>u.functions[0].body[3][3][0]='wrapping_add');
   malformed('computed-second',u=>u.functions[0].body[3][2][3][2]=['local',0]);
   malformed('wrong-binder',u=>u.functions[0].body[3][1]='bool');
  }else{
   malformed('wrong-layout',u=>read(u)[2][1]=1);
   malformed('wrong-field',u=>read(u)[2][2]=1);
   malformed('wrong-base',u=>read(u)[2][3][1]=1);
   malformed('other-record',u=>u.functions[0].parameters[0].record=1);
   malformed('payload',u=>u.records[0].fields[0].ty.vector='bool');
   malformed('extra-field',u=>u.records[0].fields.push({name:'more',ty:'u32'}));
   malformed('extra-layout',u=>u.records.push({...u.records[0],name:'Live.Other'}));
   malformed('magic',u=>u.records[0].fields[0].name='__proto__','unsupported functional record field');
  }
 }else{
  malformed('index-width',u=>u.functions[0].parameters[1]='usize');
  malformed('element',u=>u.functions[0].parameters[0].vector='bool');
  malformed('wrong-receiver',u=>sink(u)[3][2][1]=1);
  malformed('wrong-index',u=>sink(u)[3][3][1]=23);
  malformed('narrow-cast',u=>sink(u)[2][1][1]='u32');
  malformed('different-index',u=>sink(u)[2][1][2]=['literal',4]);
 }
 const manifestCases=[
  ['no-artifacts',m=>delete m.source_artifacts,'pointer-aware Aeneas requires source_artifacts'],
  ['wrong-module',m=>m.source_artifacts.module_name='Other','Aeneas source module identity mismatch'],
  ['stale-source',m=>m.source_artifacts.lean_module+=' ','Aeneas source artifact byte binding mismatch'],
  ['stale-llbc',m=>m.source_artifacts.llbc+=' ','Aeneas source artifact byte binding mismatch'],
  removal?['out-of-range-export',m=>m.exports[0].function=1]:
    ['repeated-export',m=>m.exports[1].function=m.exports[0].function],['unused-root',m=>m.exports.pop()],
  ['wrong-boundary',m=>m.boundary='checked_rust_text']
 ];
 for(const [tag,alter,reason=options?mismatch:'expected an unhosted word vector root'] of manifestCases){
  const changed=structuredClone(policy);alter(changed);
  reject(tag,doc,save(file(tag+'.json'),changed),reason);
 }
 if(removal){
  const pushed=key==='pushFront',row=key==='rowFront',product=row?1:0,item=row?{record:0}:'u32';
  if(!pushed)refusedExport('Live.second',[mode],'expected remove at zero');
  else {
   // Recompile under the original name and refresh the digests. Neither
   // an opaque declaration nor an implementation that silently forces
   // index zero is the pinned polymorphic operation.
   const changed=replaceUnique(read(file('IndexInput.lean')),'@AeneasVectorRemove.removeOwned T',
     'fun v _ => @AeneasVectorRemove.removeOwned T v 0#usize','changed removal linkage');
   for(const [folder,tag,body,reason] of [
    ['unbound','Unlinked',read(file('Pristine.lean')),'expected linked Vec::remove definition'],
    ['fixed-index','FixedIndex',changed,'unexpected Vec::remove linkage'],
   ]){
    const dir=file(folder);mkdirSync(dir);
    const raw=save(join(dir,'IndexInput.lean'),body);
    const context={LEAN_PATH:dir+':'+process.env.LEAN_PATH};
    const staged=invoke(folder+'-source','lean',[...args,'--root='+dir,
       '-o',join(dir,'IndexInput.olean'),raw],context);
    success(staged,folder+' source');
    const header=save(join(dir,'target.json'),{...load(targetArgs[1]),
      lean_sha256:hash(raw),lean_bytes:Buffer.byteLength(read(raw))});
    refusedExport(roots[0],[mode],reason,tag,['--source-target64',header,targetArgs[2],raw],context);
   }
  }
  const term='.vectorRemoveFront '+(row?'(.record 0)':'.u32')+' ';
  const start=JSON.stringify(['vector_remove_front',item]).slice(0,-1)+',';
  const owned=key==='ownedFront';
  const from=owned?'["field",0,0,["local",0]]':start+product+',';
  const to=owned?'["field",0,1,["local",0]]':start+'7,';
  const forged=mutateProgramCertificate(read(cert),0,
    owned?'.field 0 0 (.local 0)':term+product+' ',
    owned?'.field 0 1 (.local 0)':term+'7 ',from,to);
  const bad=save(file('WrongSlot.lean'),forged);
  const coherent=save(file('BytesOnly.lean'),withoutSourceProofs(forged));
  writeFileSync(doc,replaceUnique(original,from,to,owned?'product projection':'product identity'));
  try{
   checked('coherent-bytes',coherent,'callee-only');
   falseClaim(invoke('forged-source','lean',[...kernel,bad],env),owned?'wrong product projection':'wrong product identity',bad,'source_eq0');
   falseClaim(invoke('stale-bytes','lean',[...kernel,cert],env),'stale removal bytes',cert,'json_matches');
  }finally{writeFileSync(doc,original)}
  checked('restored',cert);
  return;
 }
 if(real){
  refusedExport('Live.real_read',['--live-vector-reads'],'polymorphic source declaration');
  refusedExport('Live.signed_read',[mode],'expected one implicit F64 type','SignedAsReal');
 }
 if(signed){
  const document=JSON.parse(original)[envelope];
  const claims=read(cert).split('\n').filter(l=>l.startsWith('theorem source_eq'));
  assert.equal(claims.length,roots.length);
  assert.deepEqual(claims.map(l=>l.includes('(capacity : p0.val.length + 1 ≤ 4294967295)')),
    update?[true,true,false]:[false,false]);
  if(update)assert.deepEqual(document.functions[0].body,document.functions[1].body);
  checkChangedOperand({file,doc,cert,original,document,invoke,env,kernel,checked},1,0);
  return;
 }
 if(key==='rowWrites'){
  checkCapacity({file,cert,invoke,env,kernel,record},[1,1]);
  refusedExport('Live.tags',[mode],'expected monomorphic direct functional call');
 }else if(update){
  await updateControls({key,file,doc,cert,original,policy,manifest,invoke,env,kernel,checked,record,reject,refusedExport});
  return;
 }
 if(optional){
  refusedExport('Live.first',[],'unsupported option payload type');
 }
 if(projected){
  refusedExport('Live.tags',[mode],independent,'NoScalar');
  refusedExport('Live.inner',[mode],independent,'NoScalarNested');
 }
 if(key==='rows'){
  refusedExport('Live.add',[mode],'expected monomorphic direct functional call');
 }
 if(key==='paired'){
  // A single pure binder cannot determine how often JavaScript should read.
  const source=read(file('IndexInput.lean')).split('def twice ')[1].split('def difference ')[0];
  assert.equal(source.match(/alloc\.vec\.Vec\.index/g)?.length,1);
  assert.match(source,/\bi \+ i\b/);
  refusedExport('Live.twice',[mode],invalid);
 }
 if(key==='index'){
  refusedExport('Live.shared',['--private-product-results','--private-vector-parameters','--private-vector-index'],
    "unsupported scalar expression: Lean.Expr.app\n  (Lean.Expr.app\n    (Lean.Expr.const `Aeneas.Std.Usize.ofNat [])\n    (Lean.Expr.app\n      (Lean.Expr.app\n        (Lean.Expr.app (Lean.Expr.const `OfNat.ofNat [Lean.Level.zero]) (Lean.Expr.const `Nat []))\n        (Lean.Expr.lit (Lean.Literal.natVal 0)))\n      (Lean.Expr.app (Lean.Expr.const `instOfNatNat []) (Lean.Expr.lit (Lean.Literal.natVal 0)))))\n  (Lean.Expr.const `Live.shared._proof_1 [])");
  return;
 }
 if(key==='offsets'){
  malformed('wrapping',u=>u.functions[0].body[2][0]='wrapping_add');
  malformed('stale-selector',u=>sink(u)[2][1][2]=['param',1]);
  malformed('overflow',u=>u.functions[0].body[2][2][1]=2**32);
  malformed('negative',u=>u.functions[0].body[2][2][1]=-1);
  malformed('unexpected-call',u=>u.functions[0].body[2]=['call','Live.after',[]]);
 }
 // The first optional word arm uses zero for both the fallback and
 // selector. Alter the second selector alone, keeping both fallbacks.
 const append=key==='rowWrites',nested=projected||key==='nestedRows',slot=key==='recordOffsets'?3:optional||real||append||nested||mixedUpdate?1:0;
 // The inner lookup uses a distinct literal so changing it cannot also
 // change the outer lookup in the forged source and encoding proofs.
 const proof=read(cert),n=key==='recordOffsets'||mixedUpdate?1:options?3:append?17:nested?2:key==='offsets'||optional?1:0,other=key==='recordOffsets'||mixedUpdate?2:options?4:append?18:key==='offsets'?2:3;
 const from=JSON.stringify(['literal',n]),to=JSON.stringify(['literal',other]);
 const forged=mutateProgramCertificate(proof,slot,'.literal ⟨'+n+', by decide⟩','.literal ⟨'+other+', by decide⟩',from,to);
 const bad=save(file('WrongIndex.lean'),forged);
 const coherent=save(file('BytesOnly.lean'),withoutSourceProofs(forged));
 const first=JSON.stringify(JSON.parse(original)[envelope].functions[slot].body);
 const changed=replaceUnique(first,from,to,'selected literal');
 writeFileSync(doc,replaceUnique(original,first,changed,'selected function'));
 try{
  checked('coherent-bytes',coherent,'callee-only');
  falseClaim(invoke('forged-source','lean',[...kernel,bad],env),mixedUpdate?'wrong checked offset':append?'wrong row initializer':'wrong selector',bad,'source_eq'+slot);
  falseClaim(invoke('stale-bytes','lean',[...kernel,cert],env),mixedUpdate?'stale offset document':append?'stale row document':'stale selector document',cert,'json_matches');
 }finally{writeFileSync(doc,original)}
 checked('restored',cert);
}
const groupKeys=Object.keys(groups);
const report=isMainThread && {
 revision:success(run('git',['rev-parse','HEAD']),'revision').trim(),
 compiler:hash(emit),exporter:hash(join(root,'proof/ExportAeneasScalar.lean')),complete:false,
 commands:[],groups:{},
};
// A single writer retains every command, including failed invocations. Keep
// the historical group and command order even when a later group wins a race.
const logs=new Map(groupKeys.map(key=>[key,[]]));
function checkpoint(){
 report.commands=groupKeys.flatMap(key=>logs.get(key));
 writeFileSync(join(out,'report.json'),JSON.stringify(report,null,2)+'\n');
}
if(isMainThread){
 mkdirSync(out);
 checkpoint();
}
await runIndependentGroups({
 entry:import.meta.url,keys:groupKeys,run:group,
 onStart(key,count){
  report.groups[key]=undefined;
  console.log(`[validation] live-index: ${count}/${groupKeys.length} groups complete; running ${key}`);
 },
 onCheckpoint(key,{record,command}){
  report.groups[key]=record;
  logs.get(key).push(command);
  checkpoint();
 },
 onFinish(key,record,count,seconds){
  report.groups[key]=record;
  checkpoint();
  console.log(key,record.native,'native comparisons, Aeneas proofs and repeat output');
  console.log(`[validation] live-index: ${count}/${groupKeys.length} groups complete; ${key} passed in ${seconds.toFixed(1)}s`);
 },
});
if(isMainThread){
 report.complete=true;
 checkpoint();
}
