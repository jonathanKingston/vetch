// Keep floating-point tests lossless across the diagnostic boundary.
// Rust supplies exact bit patterns. JS checks signed zero and the NaN
// class, since a JS implementation need not retain a NaN payload.
import { llbcDecls } from '../../llbc.mjs';
import assert from 'node:assert/strict';
import {spawnSync} from 'node:child_process';
import {join,resolve} from 'node:path';
import {absent,artifacts,Contracts,hash,load,matchPair,moduleAt,pair,refusal,run,save,success}
  from '../../cli_parity/checks.mjs';

const [work,build,check,out]=process.argv.slice(2).map(p=>resolve(p));
const file=name=>join(out,'float-'+name);
const reference=join(work,'target-reference/debug/llbc-emit-js');
const candidates=['shared','standalone','reviewed'].map(name=>join(build,'package/llbc-emit-js-'+name));
const names=['read_f','has_f','make_f'];
const contracts=new Contracts(out);
const profile=save(file('options.json'),{owned_collections:true});
const ordinary=save(file('ordinary.json'),{export_only:['read_f']});
const manifest=save(file('spec.json'),{boundary:'checked_rust_options',roots:names,
  exports:names.map((name,i)=>({name,function:i}))});
const report={reference:hash(reference),candidates:candidates.map(p=>hash(p)),native:hash(file('native')),
  modules:{},refused:[],rows:0,histories:0,cuts:0,stricter:0};
const invalid={name:'TypeError',message:'Invalid Rust value'};
function fromBits(bits){
  const bytes=new DataView(new ArrayBuffer(8));
  bytes.setBigUint64(0,BigInt(bits));
  return bytes.getFloat64(0);
}
const rows=success(run(file('native'),[]),'native').trim().split('\n').map(line=>{
  const [raw,enabled,wrapped,read,has]=line.split(' ');
  const x=fromBits(raw),flag=JSON.parse(enabled);
  const input=wrapped==='none'?null:{value:fromBits(wrapped)};
  return {x,flag,input,read:fromBits(read),has:JSON.parse(has)};
});
assert.equal(rows.length,22);
function token(x){return Object.is(x,-0)?'-0':String(x);}
const queries=rows.flatMap(({x,flag,input,read,has})=>{
  const arg=input===null?'none':'some:'+token(x);
  return [['0 '+arg,read],['1 '+arg,has],['2 '+token(x)+' '+flag,input]];
});
function diagnostic(value){
  if(typeof value==='string') {
    assert(['-0','Infinity','-Infinity','NaN'].includes(value));
    return Number(value);
  }
  if(value!==null&&typeof value==='object') {
    assert.deepEqual(Object.keys(value),['value']);
    return {value:diagnostic(value.value)};
  }
  return value;
}
function observe(api,name,late,cut=0) {
  const trace=[],fault={};
  const mark=k=>{trace.push(k);if(trace.length===cut) throw fault;};
  let n=0;
  const input=new Proxy({value:0},{
    getOwnPropertyDescriptor(t,k){mark('own '+k);return Reflect.getOwnPropertyDescriptor(t,k);},
    get(t,k){mark('get '+k);return ++n===1?0:late;}
  });
  let result;
  try{result=api[name](input);}
  catch(e){assert.equal(e,fault);result='thrown';}
  if(cut)assert.equal(result,'thrown');
  return {trace,result};
}
function compare(old,api) {
  for(const {x,flag,input,read,has} of rows){
    for(const mod of [old,api]){
      assert.equal(mod.read_f(input),read);
      assert.equal(mod.has_f(input),has);
      const made=mod.make_f(x,flag);
      assert.deepEqual(made,input);
      if(made!==null)assert.notEqual(made,mod.make_f(x,flag));
    }
    report.rows+=3;
  }
  for(const mod of [old,api]){
    for(const v of [undefined,false,1,[],Object.create({value:3}),{value:1n},{value:'1'},
        {value:null},{value:new Number(0)}]){
      assert.throws(()=>mod.read_f(v),invalid);
      assert.throws(()=>mod.has_f(v),invalid);
    }
  }
  for(const name of ['read_f','has_f'])for(const late of [-0,NaN,Infinity,-Infinity,Number.MIN_VALUE]){
    const expected=observe(old,name,late);
    assert.deepEqual(expected,{trace:name==='read_f'?['own value','get value','get value']:
      ['own value','get value'],result:name==='read_f'?late:true});
    assert.deepEqual(observe(api,name,late),expected);
    report.histories++;
    for(let i=1;i<=expected.trace.length;i++){
      assert.deepEqual(observe(api,name,late,i),observe(old,name,late,i));
      report.cuts++;
    }
  }
  const late=()=>{let n=0;return {get value(){return ++n===1?0:'invalid';}};};
  assert.equal(old.read_f(late()),'invalid');
  assert.throws(()=>api.read_f(late()),invalid);
  report.stricter++;
}

function emit(bin,src,path) {
  absent(pair(path));
  const r=run(bin,[src,path,profile],{PATH:''});
  assert.equal(success(r,path),'');
  assert.equal(r.stderr,'');
  return artifacts(path);
}
function reject(label,src,config,reason) {
  const path=file(label+'.mjs');
  absent(pair(path));
  refusal(run(candidates[0],[src,path,config],{PATH:''}),label,'LLBC emission failed: '+reason,pair(path));
  report.refused.push(label);
}
for(const width of ['host','wasm32']){
  const src=file(width+'.llbc'),digest=hash(src);
  const core=spawnSync(check,['llbc',src,manifest],{encoding:'utf8',timeout:60000,
    input:queries.map(([q])=>q+'\n').join('')});
  const results=success(core,width+' Core').trim().split('\n').map(s=>diagnostic(JSON.parse(s)));
  assert.equal(core.stderr,'');
  assert.deepEqual(results,queries.map(([,want])=>want));
  const path=side=>file(width+'-'+side+'.mjs');
  const original=emit(reference,src,path('legacy'));
  const generated=emit(candidates[0],src,path('shared'));
  for(const [i,bin] of candidates.entries()) {
    emit(bin,src,path(i));
    matchPair(path('shared'),path(i));
  }
  contracts.compare(await contracts.surface(path('legacy'),names),await contracts.surface(path('shared'),names),
    Object.fromEntries(names.map(n=>[n,n])));
  compare(await moduleAt(path('legacy')),await moduleAt(path('shared')));
  const forged=load(src);
  llbcDecls(forged.translated.type_decls).find(t=>t?.item_meta.lang_item==='Option').kind.Enum[1].name='Other';
  reject(width+'-forged',save(file(width+'-forged.llbc'),forged),profile,'invalid standard Option declaration');
  for(const [index,role] of [[1,'payload'],[2,'local']]){
    const doc=load(src);
    const read=llbcDecls(doc.translated.fun_decls).find(f=>f?.item_meta.name.Untagged.elem.Ident?.[0]==='read_f');
    const arm=read.body.Structured.body.statements[1].kind.Switch.branches[1].statements;
    const witness=arm[index].kind.Assign[1].Use[0].Copy[1].Untagged;
    if(role==='payload')witness.kind.TraitImpl.id=99999;
    else witness.trait_decl_ref.generics.types[0]={Untagged:{Scalar:'Bool'}};
    const label=width+'-wrong-copy-'+role;
    reject(label,save(file(label+'.llbc'),doc),profile,'invalid f64 Copy witness');
  }
  reject(width+'-ordinary',src,ordinary,'unsupported Option payload type');
  assert.equal(hash(src),digest);
  report.modules[width]={input:digest,original,generated};
}
contracts.check();
assert.equal(report.rows,132);
assert.equal(report.cuts,50);
assert.equal(report.histories,20);
assert.equal(report.refused.length,8);
save(file('report.json'),report);
console.log('Floating Options',report.rows,'native/Core comparisons,',report.histories,'histories,',
  report.cuts,'exception cuts and',report.refused.length,'refusals');
