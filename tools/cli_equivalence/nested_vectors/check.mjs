import { llbcDecls } from '../../llbc.mjs';
import assert from 'node:assert/strict';
import {join,resolve} from 'node:path';
import {absent,artifacts,Contracts,hash,load,matchPair,moduleAt,pair,refusal,run,save,success}
  from '../../cli_parity/checks.mjs';

const [work,build,out]=process.argv.slice(2).map(p=>resolve(p));
const file=name=>join(out,name);
const original=join(work,'target-reference/debug/llbc-emit-js');
const [shared,standalone,reviewed]=['shared','standalone','reviewed'].map(name=>join(build,'package/llbc-emit-js-'+name));
const names=['nested','inner','flag'];
const contracts=new Contracts(out);
const config=save(file('owned.json'),{owned_collections:true});
const bare=save(file('bare.json'),{owned_collections:false});
const invalid={name:'TypeError',message:'Invalid Rust value'};
const report={binaries:[original,shared,standalone,reviewed].map(hash),native:hash(file('native')),
  modules:{},comparisons:0,histories:0,exceptions:0,invalid:0,lateInvalid:0,refused:[]};
const native=success(run(file('native'),[]),'native nested vectors').trim().split('\n')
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
const indices={nested:[0,0],inner:[1,2],flag:[0,1]};

// During validation each parent lookup supplies an independent inner array.
// At the real bound check the receiver changes, then its length getter
// re-enters the public export. The outer call must keep its own capture.
function observe(api,name,mode='valid',cut=0){
  const [i,j]=indices[name],trace=[],token=new Error('stop');
  const visit=event=>{trace.push(event);if(trace.length===cut)throw token;};
  const base=name==='flag'?false:1;
  let tests=0;
  const outer=new Proxy([[],[]],{
    get(_,k){
      visit('outer '+k);
      if(k==='length')return ++tests===4 && mode==='outer'?i:2;
      const live=tests===4;
      if(live)assert.equal(k,String(i));
      return new Proxy([base],{
        get(_,inner){
          const label=live?'bound':'guard'+k;
          visit(label+' '+inner);
          if(!live)return inner==='length'?1:base;
          if(inner==='length'){
            if(mode==='inner')return j;
            if(mode==='reenter'){
              const result=api[name](name==='flag'?[[true,false]]:[[7],[1,2,8]]);
              visit('reentered '+result);
            }
            return j+1;
          }
          assert.equal(inner,String(j));
          return mode==='bad'?'bad':name==='flag'?true:61;
        }
      });
    }
  });
  try{
    const result=api[name](outer);
    assert.equal(cut,0);
    return {result,trace};
  }catch(e){
    if(cut)assert.equal(e,token);
    else if(mode==='inner'||mode==='outer'){assert.equal(e.name,'Error');assert.equal(e.message,'Rust panic');}
    else throw e;
    return {stopped:true,trace};
  }
}

function compare(legacy,api){
  for(const [n,b,a,c,d] of native){
    const rows=[[n],[14,5,(n+1)>>>0]],controls=[[!b,b]];
    for(const mod of [api,legacy]){
      assert.equal(mod.nested(rows),a);
      assert.equal(mod.inner(rows),c);
      assert.equal(mod.flag(controls),d);
      assert.deepEqual(rows,[[n],[14,5,(n+1)>>>0]]);
      assert.deepEqual(controls,[[!b,b]]);
    }
    report.comparisons+=3;
  }
  for(const name of names){
    const [i,j]=indices[name];
    for(const mode of ['valid','outer','inner','reenter']){
      const expected=observe(legacy,name,mode);
      const guard=k=>['outer length','outer '+k,'guard'+k+' length','guard'+k+' 0','guard'+k+' length'];
      const trace=[...guard(0),...guard(1),'outer length','outer length'];
      if(mode!=='outer')trace.push('outer '+i,'bound length');
      if(mode==='reenter')trace.push('reentered '+({nested:7,inner:8,flag:false})[name]);
      if(mode==='valid'||mode==='reenter'){
        trace.push('bound '+j);
        assert.equal(expected.result,name==='flag'?true:61);
      }else assert.equal(expected.stopped,true);
      assert.deepEqual(expected.trace,trace);
      assert.deepEqual(observe(api,name,mode),expected);
      report.histories++;
      for(let cut=1;cut<=trace.length;cut++){
        const stopped=observe(legacy,name,mode,cut);
        assert.deepEqual(stopped,{stopped:true,trace:trace.slice(0,cut)});
        assert.deepEqual(observe(api,name,mode,cut),stopped);
        report.exceptions++;
      }
    }
    for(const mod of [legacy,api]){
      for(const bad of [null,[1],[{}],[null],[[undefined]],[['bad']]]){
        assert.throws(()=>mod[name](bad),invalid);
        report.invalid++;
      }
      assert.throws(()=>mod[name]([]),panic);
      assert.throws(()=>mod[name]([[],[]]),panic);
      assert(Object.is(mod.nested([[-0]]),-0));
    }
    assert.equal(observe(legacy,name,'bad').result,'bad');
    assert.throws(()=>observe(api,name,'bad'),invalid);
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
    reject(bin,width+'-refuse-'+id,src,policy,'wire Vec::index requires exact shared usize and Global allocator instantiation');
  }
  const statements=(t,name)=>llbcDecls(t.fun_decls).find(f=>f?.item_meta.name.Untagged.elem.Ident?.[0]===name)
    .body.Structured.body.statements.map(s=>s.kind);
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
    const doc=load(src),label=width+'-wrong-'+id;
    change(statements(doc.translated,'inner'));
    reject(reviewed,label,save(file(label+'.llbc'),doc),config,reason);
  }
  assert.equal(hash(src),input);
  report.modules[width]={input,old,generated};
}
contracts.check();
assert.equal(report.comparisons,72);
assert.equal(report.histories,24);
assert.equal(report.exceptions,342);
assert.equal(report.refused.length,18);
save(file('report.json'),report);
console.log('Nested vectors',report.comparisons,'native comparisons,',report.histories,'proxy histories,',
  report.exceptions,'exception prefixes and',report.refused.length,'refusals');
