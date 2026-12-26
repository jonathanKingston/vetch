import { llbcDecls } from '../../llbc.mjs';
import assert from 'node:assert/strict';
import {join,resolve} from 'node:path';
import {absent,artifacts,Contracts,hash,load,matchPair,moduleAt,pair,refusal,run,save,success}
  from '../../cli_parity/checks.mjs';

const [work,build,out]=process.argv.slice(2).map(p=>resolve(p));
const file=name=>join(out,name);
const original=join(work,'target-reference/debug/llbc-emit-js');
const [shared,standalone,reviewed]=['shared','standalone','reviewed'].map(name=>join(build,'package/llbc-emit-js-'+name));
const names=['tags','active','add','add_flag'];
const contracts=new Contracts(out);
const config=save(file('owned.json'),{owned_collections:true});
const bare=save(file('bare.json'),{owned_collections:false});
const invalid={name:'TypeError',message:'Invalid Rust value'};
const report={binaries:[original,shared,standalone,reviewed].map(hash),native:hash(file('native')),
  modules:{},comparisons:0,histories:0,exceptions:0,invalid:0,lateInvalid:0,refused:[]};
const native=success(run(file('native'),[]),'native record vectors').trim().split('\n')
  .map(line=>line.split(' ').map(x=>JSON.parse(x)));
assert.equal(native.length,12);

function emit(bin,src,path){
  absent(pair(path));
  const r=run(bin,[src,path,config],{PATH:''});
  assert.equal(success(r,path),'');
  assert.equal(r.stderr,'');
  return artifacts(path);
}
function reject(bin,label,src,policy,expected){
  const path=file(label+'.mjs');
  absent(pair(path));
  refusal(run(bin,[src,path,policy],{PATH:''}),label,'LLBC emission failed: '+expected,pair(path));
  report.refused.push(label);
}

const panic={name:'Error',message:'Rust panic'};
const argument={add:23,add_flag:true};
function observe(api,name,cut=0,short=false){
  const trace=[],token=new Error('step');
  const visit=key=>{trace.push(key);if(trace.length===cut)throw token;};
  const rows=[{tag:5,active:false},{tag:8,active:false}];
  let sizes=0;
  const receiver=new Proxy(rows,{
    get(array,key){
      visit('get '+key);
      if(key==='length')return ++sizes===4 && short?0:array.length;
      if(key==='push')return function(item){
        assert.equal(this,receiver);
        visit('push');
        array.push(item);
        visit('committed');
        return 999;
      };
      const row=sizes===4?{tag:91,active:true}:array[key];
      return new Proxy(row,{
        getOwnPropertyDescriptor(t,k){
          visit(key+' own '+k);
          return Reflect.getOwnPropertyDescriptor(t,k);
        },
        get(t,k){visit(key+' read '+k);return t[k];},
      });
    }
  });
  try{
    const result=Object.hasOwn(argument,name)?api[name](receiver,argument[name]):api[name](receiver);
    assert.equal(cut,0);
    assert(!short);
    return {trace,rows,result};
  }catch(e){
    if(cut)assert.equal(e,token);
    else if(short){assert.equal(e.name,'Error');assert.equal(e.message,'Rust panic');}
    else throw e;
    return {trace,rows,stopped:true};
  }
}

function compare(legacy,api){
  for(const [n,b,first,second,x,flag,y,active] of native){
    const rows=[{tag:x,active:flag},{tag:y,active}];
    for(const mod of [legacy,api]){
      const v=[];
      assert.equal(mod.add(v,n),undefined);
      assert.equal(mod.add_flag(v,b),undefined);
      assert.deepEqual(v,rows);
      assert.notEqual(v[0],v[1]);
      assert.deepEqual(Object.keys(v[0]),['tag','active']);
      const prev=v[0];
      assert.equal(mod.tags(v),first);
      assert.equal(mod.active(v),second);
      assert.equal(v[0],prev);
      assert.deepEqual(v,rows);
      mod.add(v,n);
      assert.notEqual(v[2],prev);
    }
    report.comparisons+=6;
  }
  const item=i=>['get length','get '+i,i+' own tag',...Array(3).fill(i+' read tag'),
    i+' own active',i+' read active'];
  const prefix=[...item(0),...item(1),'get length'];
  for(const name of names){
    const push=Object.hasOwn(argument,name);
    const i=name==='tags'?0:1;
    const want=observe(legacy,name);
    assert.deepEqual(want.trace,[...prefix,...(push?['get push','push','committed']:
      ['get length','get '+i,i+' read '+(i?'active':'tag')])]);
    assert.equal(want.result,push?undefined:i?true:91);
    assert.deepEqual(observe(api,name),want);
    report.histories++;
    for(let cut=1;cut<=want.trace.length;cut++){
      const stop=observe(legacy,name,cut);
      assert.deepEqual(stop.trace,want.trace.slice(0,cut));
      assert.equal(stop.rows.length,push && cut===want.trace.length?3:2);
      assert.deepEqual(observe(api,name,cut),stop);
      report.exceptions++;
    }
    if(!push){
      assert.deepEqual(observe(api,name,0,true),observe(legacy,name,0,true));
      assert.throws(()=>api[name]([]),panic);
      report.histories++;
    }
    for(const bad of [null,{},[null],[{tag:1}],[{tag:-1,active:true}],[{tag:1,active:1}]]){
      for(const code of [legacy,api])assert.throws(()=>code[name](bad,argument[name]),invalid);
      report.invalid++;
    }
  }
  const changing=()=>{let n=0;return new Proxy([{tag:1,active:true}],{
    get(t,k){return k==='0' && ++n===2?{tag:'invalid'}:t[k];},
  });};
  assert.equal(legacy.tags(changing()),'invalid');
  assert.throws(()=>api.tags(changing()),invalid);
  report.lateInvalid++;
  for(const mod of [legacy,api]){
    const rows=[];
    assert.throws(()=>mod.add(rows,-1),{name:'RangeError',message:'Expected a Rust u32'});
    assert.throws(()=>mod.add_flag(rows,1),{name:'TypeError',message:'Expected a Rust bool'});
    assert.deepEqual(rows,[]);
    mod.add(rows,-0);
    assert(Object.is(rows[0].tag,-0));
  }
}

for(const width of ['host','wasm32']){
  const src=file(width+'.llbc'),input=hash(src);
  const path=name=>file(width+'-'+name+'.mjs');
  const old=emit(original,src,path('legacy'));
  const generated=emit(standalone,src,path('standalone'));
  for(const [name,bin] of [['reviewed',reviewed],['repeat',standalone]]){
    emit(bin,src,path(name));
    matchPair(path('standalone'),path(name));
  }
  contracts.compare(await contracts.surface(path('legacy'),names),await contracts.surface(path('reviewed'),names),
    Object.fromEntries(names.map(n=>[n,n])));
  compare(await moduleAt(path('legacy')),await moduleAt(path('reviewed')));
  for(const [id,bin,policy] of [['shared',shared,config],['bare',reviewed,bare]]){
    reject(bin,width+'-refuse-'+id,src,policy,'storage plan requires u32/bool/unit or flat records');
  }
  const statements=(t,name)=>llbcDecls(t.fun_decls).find(f=>f?.item_meta.name.Untagged.elem.Ident?.[0]===name)
    .body.Structured.body.statements.map(s=>s.kind);
  const flow='word vector move, borrow or result mismatch';
  const call='word vector call or instantiation mismatch';
  for(const [id,change,reason] of [
    ['projection',t=>{statements(t,'tags')[6].Assign[1].Use[0].Copy[0].kind.Projection[1].Field[1]=99;},flow],
    ['copy',t=>{statements(t,'active')[6].Assign[1].Use[0].Copy[1].Untagged.kind.TraitImpl.id=99999;},flow],
    ['index',t=>{statements(t,'tags')[4].Call.call.func.Regular.generics.regions[0].Body=1;},call],
    ['release',t=>{statements(t,'tags')[8].Drop.fn_ptr.generics.regions[0].Body=8;},
      'word vector release or unwind mismatch'],
    ['arg',t=>{statements(t,'add')[6].Assign[1].Aggregate[1][0].Move.kind.Local=2;},flow],
    ['constant',t=>{statements(t,'add_flag')[6].Assign[1].Aggregate[1][0].Const.Untagged.kind.Integer.Unsigned[1]='017';},flow],
    ['borrow',t=>{statements(t,'add')[2].Assign[1].Ref.kind='Shared';},flow],
    ['nominal',t=>{statements(t,'add')[6].Assign[1].Aggregate[0].Adt[0].id=99999;},flow],
    ['push',t=>{statements(t,'add')[8].Call.call.safety='Unsafe';},call],
  ]){
    const doc=load(src),label=width+'-wrong-'+id;
    change(doc.translated);
    reject(reviewed,label,save(file(label+'.llbc'),doc),config,reason);
  }
  assert.equal(hash(src),input);
  report.modules[width]={input,old,generated};
}
contracts.check();
assert.equal(report.comparisons,144);
assert.equal(report.exceptions,160);
assert.equal(report.histories,12);
assert.equal(report.refused.length,22);
save(file('report.json'),report);
console.log('Record vectors',report.comparisons,'native comparisons,',report.histories,'proxy histories,',
  report.exceptions,'exception prefixes and',report.refused.length,'refusals');
