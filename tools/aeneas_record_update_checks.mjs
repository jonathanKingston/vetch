// These run unchanged in both Node and Chromium. Retain the original receiver
// and use a private token to distinguish a user exception from a Rust failure.
const equal=(a,b,label)=>{
  if(JSON.stringify(a)!==JSON.stringify(b))throw Error(label+' '+JSON.stringify({a,b}));
};
function execute(fn,receiver,input,token) {
  try {
    const value=fn(receiver,input);
    if(value!==undefined)throw Error('expected unit');
    return 'ok';
  } catch(e) {
    if(e===token)return 'token';
    return [e.name,e.message];
  }
}
function history(api,name,cut=0,after=0) {
  const token={},log=[];
  let sets=0,reads=0;
  const record=(...event)=>{log.push(event);if(log.length===cut)throw token;};
  const observe=(id,target,get=k=>target[k])=>new Proxy(target,{
    getOwnPropertyDescriptor(t,k){record(id,'own',k);return Reflect.getOwnPropertyDescriptor(t,k);},
    get(t,k){record(id,'get',k);return get(k);},
    set(t,k,value){
      record(id,'set',k,value);
      t[k]=value+1;
      if(++sets===after)throw token;
      return true;
    }
  });
  const old={x:7},fresh={x:9},pair={x:10,y:15};
  let arg;
  if(name==='write'||name==='deep'){
    const original=observe('old',old),replacement=observe('fresh',fresh);
    const current=observe('view',{at:original},()=>++reads<=7?original:replacement);
    const newer=observe('newer',{at:replacement});
    arg=name==='write'?current:observe('window',{rank:3,content:current},
      k=>k==='rank'?3:reads===7?newer:current);
  } else {
    const from=name==='update'?'y':'x';
    arg=observe('pair',pair,k=>k===from&&++reads===4?41:pair[k]);
  }
  const result=execute(api[name],arg,17,token);
  return {log,old,fresh,pair,result};
}
function reenter(api,interrupt) {
  const state={x:3,y:5}, trace=[], token={};
  let entered=false;
  const arg=new Proxy(state,{
    get(t,k){trace.push(['get',k]);return t[k];},
    set(t,k,v) {
      trace.push(['set',k,v]);t[k]=v;
      if(!entered){
        entered=true;
        api.reverse(arg,7);
        if(interrupt)throw token;
      }
      return true;
    }
  });
  const result=execute(api.update,arg,17,token);
  return {trace,state,result};
}
export function checkUpdates(reference,...implementations) {
  const counts={histories:0,cuts:0,committed:0,invalid:0,late:0,reentrant:0};
  for(const name of ['write','deep','update','reverse']){
    const base=history(reference,name);
    const nested=name==='write'||name==='deep';
    const reverse=name==='reverse';
    const to=reverse?'y':'x',from=reverse?'x':'y';
    equal(base.result,'ok',name);
    equal(base.log.length,({write:14,deep:31,update:11,reverse:11})[name],name);
    if(nested){
      equal([base.old.x,base.fresh.x],[7,18],name);
      equal(base.log.slice(-2),[[name==='deep'?'newer':'view','get','at'],['fresh','set','x',17]],name);
    } else {
      equal([base.pair[to],base.pair[from]],[42,18],name);
      equal(base.log.slice(-3),[['pair','get',from],['pair','set',to,41],['pair','set',from,17]],name);
    }
    for(const impl of implementations)equal(history(impl,name),base,name);
    counts.histories++;
    for(let cut=1;cut<=base.log.length;cut++) {
      const partial=history(reference,name,cut);
      equal(partial.result,'token',name);
      equal(partial.log,base.log.slice(0,cut),name);
      for(const impl of implementations)equal(history(impl,name,cut),partial,name);
      counts.cuts++;
    }
    for(let after=1;after<=(nested?1:2);after++){
      const committed=history(reference,name,0,after);
      equal(committed.result,'token',name);
      if(nested)equal(committed.fresh.x,18,name);
      else equal([committed.pair[to],committed.pair[from]],[42,after===2?18:reverse?10:15],name);
      for(const impl of implementations)equal(history(impl,name,0,after),committed,name);
      counts.committed++;
    }
    for(const bad of [null,[],{},2**32,-1,'bad',1.5,NaN,true,1n,undefined]){
      for(const api of [reference,...implementations]){
        const leaf={x:1,y:2},v={at:leaf};
        const input=nested?(name==='deep'?{rank:2,content:v}:v):leaf;
        equal(execute(api[name],input,bad,{}),['RangeError','Expected a Rust u32'],name);
        equal(leaf,{x:1,y:2},name);
        leaf.x=bad;
        equal(execute(api[name],input,bad,{}),['TypeError','Invalid Rust value'],name);
      }
      counts.invalid+=2;
    }
    if(!nested){
      // Document the existing stricter post-guard check separately.
      for(const api of [reference,...implementations]){
        let n=0;
        const p={x:3,y:4};
        const arg=new Proxy(p,{get(t,k){return k===from&&++n===4?-1:t[k];}});
        const outcome=execute(api[name],arg,17,{});
        if(api===reference){
          equal(outcome,'ok',name);
          equal([p[to],p[from]],[-1,17],name);
        }else{
          equal(outcome,['RangeError','Expected a Rust u32'],name);
          equal(p,{x:3,y:4},name);
        }
      }
      counts.late++;
    }
  }
  for(const interrupt of [true,false]){
    const expected=reenter(reference,interrupt);
    equal(expected.state,{x:7,y:interrupt?5:17},'reentrant setter state');
    equal(expected.result,interrupt?'token':'ok','reentrant setter result');
    for(const api of implementations)equal(reenter(api,interrupt),expected,'reentrant setter order');
    counts.reentrant++;
  }
  return counts;
}

function signedHistory(api,cut=0,after=false,nested=false) {
  const token={},log=[],state={x:1};
  let entered=false;
  const record=(...event)=>{log.push(event);if(log.length===cut)throw token;};
  const receiver=new Proxy(state,{
    getOwnPropertyDescriptor(t,k){record('own',k);return Reflect.getOwnPropertyDescriptor(t,k);},
    get(t,k){record('get',k);return t[k];},
    set(t,k,value){
      record('set',k,value);
      t[k]=value;
      if(nested&&!entered){entered=true;api.set(receiver,2147483647);}
      if(after)throw token;
      return true;
    }
  });
  const result=execute(api.set,receiver,-2147483648,token);
  return {log,state,result};
}
export function checkSignedStore(reference,...implementations) {
  const counts={histories:0,cuts:0,invalid:0};
  for(const nested of [false,true]){
    const base=signedHistory(reference,0,false,nested);
    const cycle=v=>[['own','x'],...Array.from({length:4},()=>['get','x']),['set','x',v]];
    equal(base.log,[...cycle(-2147483648),...(nested?cycle(2147483647):[])],'signed setter order');
    equal(base.result,'ok','signed return');
    equal(base.state.x,nested?2147483647:-2147483648,'signed value');
    for(const after of [true,false]){
      const expected=signedHistory(reference,0,after,nested);
      equal(expected.result,after?'token':'ok','setter exception');
      equal(expected.state,base.state,'committed state');
      for(const impl of implementations)equal(signedHistory(impl,0,after,nested),expected,'signed history');
      counts.histories++;
    }
    for(let cut=1;cut<=base.log.length;cut++){
      const expected=signedHistory(reference,cut,false,nested);
      equal(expected.result,'token','signed throw');
      equal(expected.log,base.log.slice(0,cut),'signed prefix');
      equal(expected.state.x,cut<=6?1:-2147483648,'signed surviving write');
      for(const impl of implementations)equal(signedHistory(impl,cut,false,nested),expected,'signed cut');
      counts.cuts++;
    }
  }
  for(const bad of [null,[],{},2147483648,-2147483649,'-3',1.5,-0,NaN,true,1n,undefined]){
    for(const api of [reference,...implementations]){
      const p={x:-1};
      equal(execute(api.set,p,bad,{}),['RangeError','Expected a Rust i32'],'signed value guard');
      equal(p.x,-1,'invalid signed write');
      p.x=bad;
      equal(execute(api.set,p,bad,{}),['TypeError','Invalid Rust value'],'signed record guard first');
      if(!Object.is(p.x,bad))throw Error('invalid signed receiver changed');
    }
    counts.invalid+=2;
  }
  return counts;
}

function textHistory(api,cut=0,commit=false,reenter=false){
  const log=[],state={name:'before'},token={};
  let inside=false;
  function step(...event){log.push(event);if(log.length===cut)throw token;}
  const receiver=new Proxy(state,{
    getOwnPropertyDescriptor(t,k){step('own',k);return Reflect.getOwnPropertyDescriptor(t,k);},
    get(t,k){step('get',k);return t[k];},
    set(t,k,value){
      step('set',k,value);
      t[k]=value;
      if(reenter&&!inside){inside=true;api.set(receiver,'after\0β');}
      if(commit)throw token;
      return true;
    }
  });
  const outcome=execute(api.set,receiver,'𝄞',token);
  return {log,state,outcome};
}
export function checkTextStore(reference,...implementations){
  const counts={histories:0,cuts:0,valid:0,invalid:0};
  for(const nested of [false,true]){
    const base=textHistory(reference,0,false,nested);
    const cycle=s=>[['own','name'],['get','name'],['set','name',s]];
    equal(base.log,[...cycle('𝄞'),...(nested?cycle('after\0β'):[])],'text order');
    equal(base.state.name,nested?'after\0β':'𝄞','text write');
    for(const after of [false,true]){
      const expected=textHistory(reference,0,after,nested);
      equal(expected.outcome,after?'token':'ok','text outcome');
      equal(expected.state,base.state,'text committed before throw');
      for(const impl of implementations)equal(textHistory(impl,0,after,nested),expected,'text history');
      counts.histories++;
    }
    for(let cut=1;cut<=base.log.length;cut++){
      const expected=textHistory(reference,cut,false,nested);
      equal(expected.outcome,'token','text error');
      equal(expected.log,base.log.slice(0,cut),'text prefix');
      equal(expected.state.name,cut<=3?'before':'𝄞','text visible prefix');
      for(const impl of implementations)equal(textHistory(impl,cut,false,nested),expected,'text failure');
      counts.cuts++;
    }
  }
  for(const value of ['','\r\n','\u0000','é','e\u0301','\ud800\udc00','\udbff\udfff','😀','😁'.repeat(2048)]){
    for(const api of [reference,...implementations]){
      const arg={name:'before'};
      equal(execute(api.set,arg,value,{}),'ok','valid text');
      equal(arg.name,value,'text preserved');
    }
    counts.valid++;
  }
  for(const bad of [null,undefined,1,true,[],{},new String('a'),'\ud800','\udc00','\ud800A','a\udc00']){
    for(const api of [reference,...implementations]){
      const arg={name:'before'};
      equal(execute(api.set,arg,bad,{}),['TypeError','Invalid Rust value'],'bad text');
      equal(arg.name,'before','guard before write');
      arg.name=bad;
      equal(execute(api.set,arg,'ok',{}),['TypeError','Invalid Rust value'],'bad receiver');
      if(!Object.is(arg.name,bad))throw Error('invalid input changed');
    }
    counts.invalid+=2;
  }
  return counts;
}
