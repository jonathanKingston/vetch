export const names=['set_all'];
function require(ok,label) {if(!ok) throw Error('conditional map '+label);}

// Record the validated receiver and the two separate vector captures.
// A trap can throw on either side of a committed write.
function observe(setAll,mode,stop) {
  const trace=[], fault={}, state=[false,false];
  let captures=0, nested=false;
  function log(event) {
    trace.push(event);
    if (trace.length===stop) throw fault;
    require(trace.length<=200,'unexpected reads');
  }
  function row(i) {
    return new Proxy({key:i,selected:false},{
      getOwnPropertyDescriptor(target,key) {log('own '+i+' '+key);return Reflect.getOwnPropertyDescriptor(target,key);},
      get(target,key) {
        log('read '+i+' '+key);
        return key==='key'?i:state[i];
      },
      set(target,key,value) {
        require(key==='selected' && typeof value==='boolean','assignment');
        log('write '+i+' '+value);
        state[i]=value;
        log('commit '+i);
        if(mode==='nested'&&!nested) {
          nested=true;
          const changed=setAll({entries:[first]},false);
          log('return '+changed);
        }
        return true;
      },
    });
  }
  const first=row(0), second=row(1);
  const rows=mode==='alias'?[first,first]:[first,second];
  const model=new Proxy({entries:rows},{
    getOwnPropertyDescriptor(target,key){log('own '+key);return Reflect.getOwnPropertyDescriptor(target,key);},
    get(_,key) {
      require(key==='entries','receiver');
      const k=++captures;
      log('vector '+k);
      return new Proxy(rows,{
        get(target,key) {
          log('get '+k+' '+key);
          if(key==='length'){
            if(mode==='shrink'&&k===5)return 1;
            if(mode==='wide'&&k===2)return 2**32;
            if(mode==='empty'&&k===2)return 0;
          }
          if(mode==='replace'&&k===3&&key==='0') return second;
          return target[key];
        },
      });
    },
  });
  let result;
  try {result=setAll(model,true);}
  catch(e) {
    if(stop){require(e===fault,'throw identity');result='threw';}
    else {require(e?.constructor===Error && e.message==='Rust panic','unexpected error');result='panic';}
  }
  if(stop)require(result==='threw','missing throw');
  return {trace,result,state};
}

const own=i=>['own '+i+' key',...Array(3).fill('read '+i+' key'),'own '+i+' selected','read '+i+' selected'];
const commit=(i,b)=>['write '+i+' '+b,'commit '+i];
function schedule(mode) {
  const last=mode==='alias'?0:1;
  const trace=['own entries','vector 1','get 1 length','get 1 0',...own(0),
    'get 1 length','get 1 1',...own(last),'get 1 length','vector 2','get 2 length'];
  if(mode==='empty')return {trace,result:false};
  const first=mode==='replace'?1:0;
  trace.push('vector 3','get 3 length','get 3 0','read '+first+' selected',...commit(first,true));
  if(mode==='nested')trace.push(...own(0),'read 0 selected',...commit(0,false),'return true');
  trace.push('vector 4','get 4 length','vector 5','get 5 length');
  if(mode==='shrink')return {trace,result:'panic'};
  trace.push('get 5 1','read '+last+' selected');
  if(first!==last)trace.push(...commit(last,true));
  trace.push('vector 6','get 6 length');
  return {trace,result:true};
}

function histories(run) {
  let stops=0;
  const modes=['plain','alias','replace','shrink','empty','wide','nested'];
  for(const mode of modes) {
    const {trace,result}=schedule(mode);
    const state=[false,false];
    for(let i=0;i<=trace.length;i++) {
      const got=observe(run,mode,i===trace.length?0:i+1);
      if(i<trace.length)stops++;
      require(JSON.stringify(got.trace)===JSON.stringify(trace.slice(0,i+1)),mode+' trace '+i);
      require(got.state.every((v,k)=>v===state[k]),mode+' state '+i);
      require(got.result===(i===trace.length?result:'threw'),mode+' outcome '+i);
      if(trace[i]?.startsWith('write '))state[Number(trace[i][6])]=trace[i].endsWith(' true');
    }
  }
  return {histories:modes.length,stops};
}

export const expected={valid:378,invalid:12,histories:7,stops:243};
export function check(api,native) {
  require(Object.keys(api).join()==='set_all','exports');
  const run=api.set_all;
  const cases=native.trim().split('\n').map(s=>JSON.parse(s));
  require(cases.length===expected.valid,'native count');
  let rows,owner,items;
  for(const [i,[len,mask,value,changed,after]] of cases.entries()) {
    if(i%3===0) {
      rows=Array.from({length:len},(_,k)=>({key:0xffffffff-k,selected:Boolean(mask & 2**k)}));
      items=rows.slice();
      owner={entries:rows};
    }
    require(run(owner,value)===changed && owner.entries===rows && rows.length===len,'native result');
    require(rows.every((r,k)=>r===items[k] && r.key===0xffffffff-k &&
      r.selected===Boolean(after & 2**k)),'native mutation');
  }
  let invalid=0;
  const bad=[null,[],{}, {entries:null},{entries:[null]},{entries:[{}]},
    ...[-1,2**32,1.5].map(key=>({entries:[{key,selected:false}]})),
    {entries:[{key:1,selected:1}]}];
  for(const [owner,v] of [...bad.map(x=>[x,true]),[{entries:[]},0],[{entries:[]},null]]) {
    try {run(owner,v);}
    catch(e){require(e instanceof TypeError && e.message===(v===true?'Invalid Rust value':'Expected a Rust bool'),'invalid');invalid++;continue;}
    throw Error('invalid input accepted');
  }
  return {valid:cases.length,invalid,...histories(run)};
}
