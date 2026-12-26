import { llbcDecls } from '../../llbc.mjs';
import assert from 'node:assert/strict';
import {spawnSync} from 'node:child_process';
import {join,resolve} from 'node:path';
import {absent,artifacts,Contracts,hash,load,matchPair,moduleAt,pair,refusal,root,run,save,success}
  from '../../cli_parity/checks.mjs';

const [work,build,check,dir]=process.argv.slice(2).map(p=>resolve(p));
const file=name=>join(dir,name);
const before=join(work,'target-reference/debug/llbc-emit-js');
const after=join(build,'package/llbc-emit-js-shared');
const types=new Contracts(dir);
const names=['read','read_i','read_b','add','has','unused','twice','late','some','some_b','some_u','cross','is_present','is_present_i','double','invert','rebox'];
const output={reference:hash(before),package:hash(after),native:hash(file('native')),profiles:{},refusals:[]};
assert.equal(output.package,load(join(build,'package/package.json')).sha256);
const manifest={roots:names,exports:names.map((name,i)=>({name,function:i})),boundary:'checked_rust_options'};
const spec=save(file('unit.json'),manifest);
// Keep the earlier refusal at the public boundary even though the larger
// module now also contains a boolean wildcard refused earlier in lowering.
const oldRoots=names.slice(0,11);
const oldSpec=save(file('unit-scalars.json'),{roots:oldRoots,exports:manifest.exports.slice(0,11),
  boundary:'checked_rust_scalars'});
const fullSpec=save(file('unit-full-scalars.json'),{...manifest,boundary:'checked_rust_scalars'});

const lines=success(run(file('native'),[]),'native').trimEnd().split('\n').map(line=>line.split('\t'));
assert.equal(lines.length,109);
const input=lines.map(([args])=>args+'\n').join('');
const rows=lines.map(([args,expected])=>{
  const [id,...values]=args.split(' ');
  const decoded=values.map(t=>t==='none'?null:t.startsWith('some:')?{value:JSON.parse(t.slice(5))}:JSON.parse(t));
  return [names[id],decoded,JSON.parse(expected)];
});
const plain=save(file('plain.json'),{export_only:oldRoots});
const unselected=save(file('unselected.json'),{});
const owned=save(file('owned.json'),{owned_collections:true});
const invalid={name:'TypeError',message:'Invalid Rust value'};
const panic={name:'Error',message:'Rust panic'};

function compile(bin,args,js) {
  absent(pair(js));
  const result=run(bin,args,{PATH:''});
  assert.equal(success(result,js),'');
  assert.equal(result.stderr,'');
  return artifacts(js);
}
function reject(label,bin,args,js,message) {
  absent(pair(js));
  refusal(run(bin,args,{PATH:''}),label,message,pair(js));
  output.refusals.push(label);
}
function observed(api,name,extra,failAt) {
  const events=[],stop={};
  function mark(kind) {
    events.push(kind);
    if(events.length===failAt) throw stop;
  }
  let count=0;
  const value=new Proxy({value:0},{
    getOwnPropertyDescriptor(obj,key) {
      mark('own:'+String(key));
      return Reflect.getOwnPropertyDescriptor(obj,key);
    },
    get(obj,key) {
      mark('get:'+String(key));
      ++count;
      return name==='read_b'||name==='is_present'||name==='invert'?count===2:count;
    }
  });
  try {return {value:api[name](value,...(name==='cross'?[value]:extra)),events}}
  catch(e) {
    if (e===stop) return {stopped:true,events};
    assert(e.constructor===RangeError || e.constructor===Error);
    return {error:e.message,events};
  }
}
function compare(old,fresh) {
  let histories=0;
  for(const [name,count,expected,extra=[]] of [
    ['read',4,{value:4}],['read_i',5,{value:5}],['read_b',2,{value:true}],
    ['cross',8,{value:15}],['is_present',1,{value:true}],['is_present_i',4,{value:true}],
    ['has',3,{value:true}],['unused',3,{value:7}],['twice',5,{value:9}],
    ['double',4,{value:{value:8}}],['invert',2,{value:{value:false}}],['rebox',5,{value:{value:5}}],
    ['add',4,{value:6},[2]],['late',4,{value:7},[2]],
    ['add',3,{error:'Expected a Rust u32'},[-1]],
    ['late',3,{error:'Rust panic'},[0xffffffff]],
  ]) {
    const events=['own:value',...Array(count).fill('get:value')];
    if (name==='cross') events.splice(4,0,'own:value');
    for(let i=0;i<=events.length;i++) {
      const prior=observed(old,name,extra,i);
      assert.deepEqual(prior,i?{stopped:true,events:events.slice(0,i)}:{events,...expected});
      assert.deepEqual(observed(fresh,name,extra,i),prior,name+' '+i);
      histories++;
    }
  }
  for(const api of [old,fresh]){
    for(const [name,args,result] of rows) assert.deepEqual(api[name](...args),result,name);
    for(const value of [undefined,true,1,[],Object.assign([],{value:1}),Object.create({value:1}),
      {},{value:0n},{value:-1},{value:2**32},{value:0.5},{value:Infinity},{value:NaN}]){
      assert.throws(()=>api.read(value),invalid);
    }
    assert(Object.is(api.read({value:-0}),-0));
    for(const value of [-0,-2147483649,2147483648,0n]) assert.throws(()=>api.read_i({value}),invalid);
    assert.throws(()=>api.read_b({value:0}),invalid);
    assert.throws(()=>api.some(-0),{name:'RangeError',message:'Expected a Rust i32'});
    assert.throws(()=>api.twice({value:0xffffffff}),panic);
    assert.throws(()=>api.add({value:0xffffffff},1),panic);
    assert.throws(()=>api.late(null,0xffffffff),panic);
    assert.notEqual(api.some_b(true),api.some_b(true));
    for(const [name,v] of [['double',11],['invert',false],['rebox',-1]]) {
      const input=Object.freeze({value:v,extra:1});
      const one=api[name](input),two=api[name](input);
      assert.notEqual(one,input);
      assert.notEqual(one,two);
      assert.deepEqual(Object.keys(one),['value']);
      assert.equal(api[name](null),null);
    }
    assert.throws(()=>api.double({value:0x80000000}),panic);
    assert.deepEqual(api.double({value:0x7fffffff}),{value:0xfffffffe});
    assert.throws(()=>api.invert({value:0}),invalid);
    assert.throws(()=>api.rebox({value:-0}),invalid);
    assert(Object.is(api.some_u(-0,true).value,-0));
  }
  // The old helper allows an unchecked late projection. Preserve the
  // counterexample and require stronger rejection outside the valid domain.
  const alternating=()=>{let i=0; return {get value(){return ++i===4?-1:0}}};
  assert.equal(old.read(alternating()),-1);
  assert.throws(()=>fresh.read(alternating()),invalid);
  assert.throws(()=>fresh.double(alternating()),invalid);
  return histories;
}

for(const width of ['host','wasm32']) {
  const src=file(width+'.llbc');
  const digest=hash(src);
  const core=spawnSync(check,['llbc',src,spec],{encoding:'utf8',input,timeout:60000});
  assert.equal(success(core,width+' Core'),lines.map(([,value])=>value+'\n').join(''));
  assert.equal(core.stderr,'');
  const wrong=file(width+'-old-boundary.mjs');
  const direct=join(build,'strict/scalar-unit-emit');
  reject(width+'-old-boundary',direct,['llbc',src,oldSpec,wrong],wrong,'scalar unit refused: UnsupportedSignature');
  const bare=file(width+'-unowned.mjs');
  reject(width+'-unowned',after,[src,bare,plain],bare,'LLBC emission failed: unsupported shared public signature');
  const full=file(width+'-wildcard.mjs');
  const wildcard='Some arm requires an immediate move of its nominal record payload';
  reject(width+'-old-wildcard',direct,['llbc',src,fullSpec,full],full,'scalar unit refused: '+wildcard);
  reject(width+'-unowned-wildcard',after,[src,full,unselected],full,'LLBC emission failed: '+wildcard);
  const stale=file(width+'-host.mjs');
  reject(width+'-host',after,[src,stale,owned,'--host-bindings',join(root,'counter-host-bindings.json')],
    stale,'LLBC emission failed: unused shared rename, import or host authority');
  const forwarded=file(width+'-forwarded.mjs');
  const optionInputOnly=save(file(width+'-plain-fresh.json'),{export_only:['double','invert','rebox']});
  reject(width+'-fresh-unowned',after,[src,forwarded,optionInputOnly],forwarded,
    'LLBC emission failed: unsupported shared public signature');
  const forged=load(src);
  const option=llbcDecls(forged.translated.type_decls).find(t=>t?.item_meta.lang_item==='Option');
  assert.equal(option.kind.Enum[1].name,'Some');
  option.kind.Enum[1].name='Other';
  const bad=file(width+'-forged.mjs');
  reject(width+'-forged',after,[save(file(width+'-forged.llbc'),forged),bad,owned],bad,
    'LLBC emission failed: invalid standard Option declaration');
  const changed=load(src);
  const read=llbcDecls(changed.translated.fun_decls).find(d=>d?.item_meta.name.Untagged.elem.Ident?.[0]==='read');
  let edits=0;
  read.body=JSON.parse(JSON.stringify(read.body,(key,v)=>{
    if (key==='Field' && v[0]===1 && v[1]===0) {
      edits++;
      return [1,1];
    }
    return v;
  }));
  assert.equal(edits,1);
  const wrongField=file(width+'-field.mjs');
  reject(width+'-field',after,[save(file(width+'-field.llbc'),changed),wrongField,owned],wrongField,
    'LLBC emission failed: Some arm requires an immediate copy of its u32 payload');
  for(const [mode,flags] of [['strict',{}],['dispatch',{readable_locals:true}],
    ['control',{readable_locals:true,compact_locals:true}]]) {
    const id=width+'-'+mode;
    const config=save(file(id+'.json'),{owned_collections:true,...flags});
    const js=side=>file(id+'-'+side+'.mjs');
    const legacy=compile(before,[src,js('old'),config],js('old'));
    const shared=compile(after,[src,js('new'),config],js('new'));
    compile(after,[src,js('again'),config],js('again'));
    compile(join(build,mode,'scalar-unit-emit'),['llbc',src,spec,js('unit')],js('unit'));
    matchPair(js('new'),js('again'));
    matchPair(js('new'),js('unit'));
    compile(join(build,'package/llbc-emit-js-standalone'),[src,js('standalone'),config],js('standalone'));
    matchPair(js('new'),js('standalone'));
    types.compare(await types.surface(js('old'),names),await types.surface(js('new'),names),
      Object.fromEntries(names.map(n=>[n,n])));
    const observations=compare(await moduleAt(js('old')),await moduleAt(js('new')));
    output.profiles[id]={source:digest,legacy,shared,observations,stable:rows.length};
  }
  assert.equal(hash(src),digest);
}
for(const [label,bin,reason] of [
  ['escape-old',before,'escape: copies of non-scalar places are outside the subset'],
  ['escape-new',after,'UnsupportedSignature']]) {
  const js=file(label+'.mjs');
  reject(label,bin,[file('escape.llbc'),js,owned],js,'LLBC emission failed: '+reason);
}
types.check();
assert.equal(output.refusals.length,18);
save(file('report.json'),output);
console.log('Scalar options',Object.keys(output.profiles).length,'profiles,',lines.length,
  'native cases per profile,',Object.values(output.profiles).reduce((a,r)=>a+r.observations,0),
  'observation histories,',output.refusals.length,'refusals');
