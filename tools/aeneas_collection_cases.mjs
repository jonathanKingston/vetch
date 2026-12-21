function ensure(value,msg) {
  if (!value) throw new Error(msg);
}

// Capture every visible receiver access, including during boundary checks.
// A genuine setter exception must keep both its identity and its earlier write.
export function trace(dispatch,mode,stop=-1) {
  let reads=0,captures=0,flag=false,selected=0,next=1;
  const log=[],fault={},tasks=[];
  const visit=s=>{log.push(s); if(log.length===stop) throw fault;};
  const row={get id(){visit('id');return 1;},get done(){visit('read');return false;}};
  const target={set done(value){visit('toggle');flag=value;throw fault;}};
  const model={
    get tasks(){
      visit('rows');
      if(mode==='toggle') return ++captures===1?[]:[captures===5?target:row];
      return tasks;
    },
    get next_id(){visit('next');return ++reads===6&&mode==='overflow'?0xffffffff:next;},
    set next_id(value){visit('commit');next=value;throw fault;},
    get filter(){visit('filter');return 0;},
    set filter(value){visit('set');selected=value;throw fault;},
  };
  const action=({toggle:1,filter:3,unknown:0xffffffff})[mode]??0;
  let error,result;
  try {result=dispatch(model,action,1," 🦀 ");} catch(e){error=e;}
  if(stop>=0) ensure(error===fault && log.length===stop,'lost injected exception');
  else if(mode==='unknown') ensure(!error && result===false,'unknown selector');
  else if(mode==='overflow') ensure(error?.message==='Rust panic','expected checked overflow');
  else ensure(error===fault,'lost setter exception');
  return [log.join(' '),tasks.map(t=>[t.id,t.done,t.title]),flag,selected,next];
}
export const names=['dispatch'];
export const expected={transitions:18,invalid:8,traces:5,stops:42};
export function check(api,rows) {
  const {dispatch}=api;
  ensure(Object.keys(api).join()==='dispatch' && dispatch.length===4,'unexpected dispatch ABI');
  return history(api,rows);
}
export function history(api,rows,inspect) {
  const {dispatch}=api;
  const bytes=hex=>new TextDecoder('utf-8',{fatal:true,ignoreBOM:true}).decode(
    Uint8Array.from(hex.match(/../g)??[],s=>parseInt(s,16)));
  const same=(actual,ref)=>ensure(JSON.stringify(actual)===JSON.stringify(ref),JSON.stringify([actual,ref]));
  const model={tasks:[],next_id:1,filter:0}, original=model.tasks;
  let transitions=0;
  for(const line of rows.trim().split('\n')) {
    const [code,key,text,changed,next,filter,items,...derived]=JSON.parse(line);
    const saved=[...model.tasks];
    const value=code===4?api.edit(model,key,bytes(text)):
      code===5?api.set_all(model,key===1):
      code===6?api.clear_completed(model):
      dispatch(model,code,key,bytes(text));
    same(value,changed);
    ensure(original===model.tasks,'lost live array');
    for (const row of saved) {
      const retained=model.tasks.find(r=>r.id===row.id);
      ensure(!retained || retained===row,'lost live row');
    }
    same([model.next_id,model.filter,model.tasks.map(t=>[t.id,t.done,t.title])],
      [next,filter,items.map(([id,done,title])=>[id,done,bytes(title)])]);
    if(inspect) inspect(model,derived,bytes);
    else same(derived,[]);
    transitions++;
  }
  const trap={valueOf(){throw Error('coerced');},toString(){throw Error('coerced');}};
  let invalid=0;
  for (const [a,b,s,error] of [[trap,0,'',RangeError],[0,trap,'',RangeError],[-1,1,'',RangeError],
    [2,2**32,'',RangeError],[1,1.5,'',RangeError],[0,1,trap,TypeError],
    [99,0,'\ud800',TypeError],[1,2,new String('x'),TypeError]]) {
    const before=JSON.stringify(model);
    let fault;
    try {dispatch(model,a,b,s);} catch(e){fault=e;}
    ensure(fault instanceof error && before===JSON.stringify(model),'malformed value or changed state');
    invalid++;
  }
  // Pinned against the unchanged emitter. The initial reads validate the
  // public receiver. A miss performs no further reads or writes.
  const initial='rows next next next filter';
  const added=[[1,false,'🦀']];
  const observed={
    unknown:[initial,[],false,0,1],
    toggle:[initial+' rows rows id rows read rows toggle',[],true,0,1],
    filter:[initial+' set',[],false,1,1],
    write:[initial+' next next rows next commit',added,false,0,2],
    overflow:[initial+' next next rows next',added,false,0,1],
  };
  let stops=0;
  for (const [mode,ref] of Object.entries(observed)) {
    same(trace(dispatch,mode),ref);
    const schedule=ref[0].split(' ');
    for(let stop=1;stop<=schedule.length;stop++) {
      const pushed=(mode==='write'||mode==='overflow') && stop>=9;
      same(trace(dispatch,mode,stop),[schedule.slice(0,stop).join(' '),pushed?added:[],false,0,1]);
      stops++;
    }
  }
  return {transitions,invalid,traces:Object.keys(observed).length,stops};
}