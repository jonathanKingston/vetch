import {history} from './aeneas_collection_cases.mjs';

// A receiver can yield another array after public validation, and a setter
// may throw after changing the selected row. Use a fresh receiver per run.
function ensure(ok,why) { if(!ok) throw Error(why); }
export function observe(api,op,cut=-1) {
  let count=0,title='old',first=false,second=false;
  const log=[],fault={};
  const hit=key=>{log.push(key);if(log.length===cut)throw fault;};
  const row={get id(){hit('id');return 1;},
    get title(){throw Error('read old title');},set title(s){hit('text');title=s;throw fault;},
    get done(){hit('a');return op==='clear'||first;},set done(b){hit('A');first=b;}};
  const last={get done(){hit('b');return second;},set done(b){hit('B');second=b;throw fault;}};
  const original=[row,last];
  const replacement=[{id:4}];
  replacement.splice=function(i,n) {
    ensure(this===replacement && i===0 && n===1,'wrong deletion receiver');
    hit('splice');
    Array.prototype.splice.call(this,i,n);
    return {get 0(){hit('drop');throw fault;}};
  };
  const state={next_id:2,filter:0,get tasks() {
    hit('rows');
    count++;
    if(count===1)return [];
    if(count===4&&(op==='blank'||op==='clear'))return replacement;
    return new Proxy(original,{get(a,k){hit(k);return a[k];}});
  }};
  let error;
  try {
    if(op==='set') api.set_all(state,true);
    else if(op==='clear') api.clear_completed(state);
    else api.edit(state,1,op==='blank'?' \u0085':'  界 ');
  } catch(e){error=e;}
  ensure(error===fault,'exception replaced for '+op+': '+error);
  return [log.join(' '),title,first,second,replacement.length];
}

export const names=['dispatch','edit','set_all','clear_completed'];
export const expected={transitions:36,invalid:14,traces:9,stops:85};
export function check(api,rows) {
  ensure(Object.keys(api).sort().join()===names.slice().sort().join(),'wrong write exports');
  return writeHistory(api,rows);
}
export function writeHistory(api,rows,inspect) {
  ensure(names.map(n=>api[n].length).join()==='4,3,2,1','wrong arity');
  const result=history(api,rows,inspect);
  const same=(x,y)=>ensure(JSON.stringify(x)===JSON.stringify(y),JSON.stringify([x,y]));
  const prefix='rows rows length rows length 0 ';
  const traces={
    set:[prefix+'a A rows length rows length 1 b B','old',true,true,1],
    edit:[prefix+'id text','界',false,false,1],
    blank:[prefix+'id rows splice drop','old',false,false,0],
    clear:[prefix+'a rows splice drop','old',false,false,0],
  };
  for (const [op,expected] of Object.entries(traces)) {
    same(observe(api,op),expected);
    result.traces++;
    const schedule=expected[0].split(' ');
    for (let cut=1;cut<=schedule.length;cut++) {
      const first=op==='set'&&cut>8;
      const spliced=(op==='blank'||op==='clear')&&cut===schedule.length;
      same(observe(api,op,cut),[schedule.slice(0,cut).join(' '),'old',first,false,spliced?0:1]);
      result.stops++;
    }
  }
  const trap={valueOf(){throw Error('coerced');}};
  const shared={id:1,done:false,title:"ok"};
  const arg={tasks:[shared,shared],next_id:2,filter:0};
  for(const [fn,args,error] of [
    [api.edit,[arg,1,'\ud800'],TypeError],[api.edit,[arg,-1,''],RangeError],
    [api.edit,[arg,1,trap],TypeError],[api.set_all,[arg,1],TypeError],
    [api.set_all,[arg,trap],TypeError],[api.clear_completed,[null],TypeError]]) {
    let fault;
    try {fn(...args);}catch(e){fault=e;}
    ensure(fault instanceof error,'invalid update accepted or wrong exception');
    ensure(!shared.done&&shared.title==='ok'&&arg.tasks.length===2,'invalid argument wrote a field');
    result.invalid++;
  }
  ensure(api.edit(arg,1,' 👋 ')&&arg.tasks[1]===shared&&shared.title==='👋','lost alias');
  ensure(api.set_all(arg,true)&&shared.done&&!api.set_all(arg,true),'aliased conditional write');
  ensure(api.clear_completed(arg)&&arg.tasks.length===0,'skipped adjacent removals');
  return result;
}
