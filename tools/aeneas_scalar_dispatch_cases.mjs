export const names=['receive'];
const inputs=[[2,-0],[13,0xffffffff],[8,5],[1,4],[0xffffffff,0],[2,2**32],[-1,4],[1,NaN]];
function require(value,reason) {if(!value) throw Error('dispatch '+reason);}
function observe(api,code,raw,stop) {
  const trace=[], fault={};
  let state=11, reads=0;
  function log(...event) {trace.push(event);if(trace.length===stop)throw fault;}
  const receiver=new Proxy({current:11},{
    getOwnPropertyDescriptor(t,k){log('own',k);return Reflect.getOwnPropertyDescriptor(t,k);},
    get(t,k){log('read',k);return ++reads;},
    set(t,k,v){log('write',k,v);state=v;log('committed',k,v);return true;},
  });
  let status='returned';
  try {require(api.receive(receiver,code,raw)===undefined,'unit');}
  catch (e) {
    if (stop) {require(e===fault,'exception identity');status='injected';}
    else {require(e instanceof RangeError,'unexpected error');status=e.name+' '+e.message;}
  }
  if (stop) require(status==='injected','missed injection');
  return {trace,state,status};
}
export const expected={valid:63,invalid:5,histories:8,stops:38,frozen:2,nested:1};

function sameTrace(actual,events,state,status) {
  require(Object.is(actual.state,state) && actual.status===status,'state or status');
  require(actual.trace.length===events.length,'event count');
  for(const [i,row] of actual.trace.entries()) {
    require(row.length===events[i].length && row.every((v,j)=>Object.is(v,events[i][j])),'event '+i);
  }
}

export function check(api,native) {
  require(Object.keys(api).join()==='receive','exports');
  const rows=native.trim().split('\n').map(JSON.parse);
  const counts={valid:0,invalid:0,histories:0,stops:0,frozen:0,nested:0};
  for (const [current,code,raw,value] of rows) {
    const shelf={current};
    require(api.receive(shelf,code,raw)===undefined && Object.is(shelf.current,value),'native');
    counts.valid++;
  }
  for (const invalid of [null,[],{},{current:-1},Object.create({current:0})]) {
    let error;
    try {api.receive(invalid,2,7);} catch(e) {error=e;}
    require(error instanceof TypeError && error.message==='Invalid Rust value','receiver');
    counts.invalid++;
  }
  for (const [code,raw] of inputs) {
    const valid=Number.isInteger(raw)&&raw<=0xffffffff&&code>=0;
    const store=valid && [2,8,13].includes(code);
    const value=code===8?0:raw;
    const events=['own','read','read','read'].map(op=>[op,'current']);
    if (store) events.push(['write','current',value],['committed','current',value]);
    sameTrace(observe(api,code,raw),events,store?value:11,valid?'returned':'RangeError Expected a Rust u32');
    counts.histories++;
    for(let stop=1;stop<=events.length;stop++) {
      sameTrace(observe(api,code,raw,stop),events.slice(0,stop),stop===6?value:11,'injected');
      counts.stops++;
    }
  }
  const frozen=Object.freeze({current:1});
  require(api.receive(frozen,0,2)===undefined,'unknown code wrote state');
  counts.frozen++;
  let error;
  try {api.receive(frozen,2,2);} catch(e) {error=e;}
  require(error instanceof TypeError,'no frozen write error');
  counts.frozen++;

  // A setter may re-enter with the same receiver. No deferred copyback.
  const writes=[];
  const shelf={get current(){return 4;},set current(v){
    writes.push(v);
    if (writes.length===1) api.receive(shelf,8,91);
  }};
  api.receive(shelf,13,17);
  require(writes.length===2 && writes[0]===17 && writes[1]===0,'reentrant write');
  counts.nested++;
  return counts;
}
