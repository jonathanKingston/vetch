import { llbcDecls } from '../../llbc.mjs';
import assert from 'node:assert/strict';
import {join,resolve} from 'node:path';
import {absent,artifacts,Contracts,hash,load,matchPair,moduleAt,pair,refusal,run,save,success}
  from '../../cli_parity/checks.mjs';

const [work,build,out]=process.argv.slice(2).map(p=>resolve(p));
const file=name=>join(out,name);
const original=join(work,'target-reference/debug/llbc-emit-js');
const [shared,standalone,reviewed]=['shared','standalone','reviewed'].map(name=>join(build,'package/llbc-emit-js-'+name));
const names=['opt','enabled','build'];
const contracts=new Contracts(out);
const config=save(file('owned.json'),{owned_collections:true});
const bare=save(file('bare.json'),{owned_collections:false});
const invalid={name:'TypeError',message:'Invalid Rust value'};
const report={binaries:[original,shared,standalone,reviewed].map(hash),native:hash(file('native')),
  modules:{},comparisons:0,histories:0,exceptions:0,invalid:0,lateInvalid:0,refused:[]};
const native=success(run(file('native'),[]),'native optional record').trim().split('\n')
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

// A different row for every lookup. The first three reads validate the
// container. Fields check ownership, integer bounds and Boolean type.
// Only the tenth lookup supplies the actual binding in the Some arm.
function observe(api,name,cut=0,lateInvalid=false){
  const trace=[],stop=new Error('observation');
  const visit=key=>{trace.push(key);if(trace.length===cut)throw stop;};
  let reads=0;
  const wrapper=new Proxy({value:null},{
    getOwnPropertyDescriptor(o,k){visit('own '+k);return Reflect.getOwnPropertyDescriptor(o,k);},
    get(o,k){
      assert.equal(k,'value');
      const i=++reads;
      visit('value '+i);
      return new Proxy({tag:i,active:i===10},{
        getOwnPropertyDescriptor(row,key){
          visit(i+' own '+key);
          return Reflect.getOwnPropertyDescriptor(row,key);
        },
        get(row,key){
          visit(i+' read '+key);
          return i===10 && lateInvalid?'invalid':row[key];
        },
      });
    },
  });
  try {
    const result=api[name](wrapper);
    assert.equal(cut,0);
    return {trace,result};
  } catch(e){
    if(!cut)throw e;
    assert.equal(e,stop);
    return {trace,stopped:true};
  }
}

function compare(legacy,api){
  for(const [x,b,tag,enabled,present,readBack,flagBack] of native){
    const value={tag:x,active:b};
    const result=api.build(x,b);
    assert.deepEqual(result,present?{value}:null);
    assert.deepEqual(result,legacy.build(x,b));
    if(present){
      const next=api.build(x,b);
      assert.notEqual(result,next);
      assert.notEqual(result.value,next.value);
      assert.equal(Object.getPrototypeOf(result.value),Object.prototype);
      assert.deepEqual(Object.keys(result.value),['tag','active']);
    }
    for(const [arg,want] of [[{value},[tag,enabled]],[result,[readBack,flagBack]]]){
      assert.deepEqual([api.opt(arg),api.enabled(arg)],want);
      assert.deepEqual([legacy.opt(arg),legacy.enabled(arg)],want);
    }
    report.comparisons+=5;
  }
  for(const mod of [legacy,api]){
    assert(Object.is(mod.opt({value:{tag:-0,active:false}}),-0));
    assert(Object.is(mod.build(-0,true).value.tag,-0));
    for(const v of [undefined,0,{},[],Object.create({value:{tag:1,active:true}}),
      {value:[]},{value:null},{value:{tag:0}},{value:{active:true}},
      {value:{tag:1,active:0}},{value:{tag:2**32,active:true}},{value:{tag:1.5,active:true}}]){
      for(const name of ['opt','enabled']){
        assert.throws(()=>mod[name](v),invalid);
        report.invalid++;
      }
    }
    assert.throws(()=>mod.build(-1,0),{name:'RangeError',message:'Expected a Rust u32'});
    assert.throws(()=>mod.build(0,0),{name:'TypeError',message:'Expected a Rust bool'});
  }
  for(const [name,field,want] of [['opt','tag',10],['enabled','active',true]]){
    const expected=observe(legacy,name);
    assert.deepEqual(expected,{trace:['own value','value 1','value 2','value 3',
      'value 4','4 own tag','value 5','5 read tag','value 6','6 read tag',
      'value 7','7 read tag','value 8','8 own active','value 9','9 read active',
      'value 10','10 read '+field],result:want});
    assert.deepEqual(observe(api,name),expected);
    report.histories++;
    for(let cut=1;cut<=expected.trace.length;cut++){
      const stopped=observe(legacy,name,cut);
      assert.deepEqual(stopped,{trace:expected.trace.slice(0,cut),stopped:true});
      assert.deepEqual(observe(api,name,cut),stopped);
      report.exceptions++;
    }
    assert.equal(observe(legacy,name,0,true).result,'invalid');
    assert.throws(()=>observe(api,name,0,true),invalid);
    report.lateInvalid++;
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
    reject(bin,width+'-refuse-'+id,src,policy,'unsupported shared public signature');
  }
  const decl=t=>llbcDecls(t.fun_decls).find(f=>f?.item_meta.name.Untagged.elem.Ident?.[0]==='opt');
  for(const [id,change,reason] of [
    ['unsafe',t=>{decl(t).signature.is_unsafe=true;},'expected a closed public optional record source'],
    ['copy',t=>{
      const arm=decl(t).body.Structured.body.statements[1].kind.Switch.branches[1].statements;
      arm[2].kind.Assign[1].Use[0].Copy[1].Untagged.kind.TraitImpl.id=99999;
    },'invalid optional record Copy witness'],
    ['nominal',t=>{llbcDecls(t.type_decls).find(d=>d?.item_meta.lang_item==='Option').kind.Enum[1].name='Other';},
      'invalid standard Option declaration'],
  ]){
    const doc=load(src),label=width+'-wrong-'+id;
    change(doc.translated);
    reject(reviewed,label,save(file(label+'.llbc'),doc),config,reason);
  }
  assert.equal(hash(src),input);
  report.modules[width]={input,old,generated};
}
contracts.check();
assert.equal(report.comparisons,120);
assert.equal(report.exceptions,72);
assert.equal(report.histories,4);
assert.equal(report.refused.length,10);
save(file('report.json'),report);
console.log('Record Options',report.comparisons,'native comparisons,',report.histories,'proxy histories,',
  report.exceptions,'exception prefixes and',report.refused.length,'refusals');
