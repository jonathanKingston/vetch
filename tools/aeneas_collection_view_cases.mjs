import {names as mutable,writeHistory} from './aeneas_collection_write_cases.mjs';

function ensure(value,why) { if(!value)throw Error(why); }
function equal(x,y) {ensure(JSON.stringify(x)===JSON.stringify(y),JSON.stringify([x,y]));}

// Validation, loop guard and element capture can observe different arrays.
// Both fields and the selector can change while the loop runs.
export function observation(api,mode,cut=-1) {
  const log=[],fault={};
  const hit=s=>{log.push(s);if(log.length===cut)throw fault;};
  let captures=0,flag=0,selector=0;
  const row={
    get id(){hit('id');return 7;},
    get done(){hit('done');return ++flag>1;},
    get title(){hit('title');return '🪴';},
  };
  const model={
    get tasks(){
      hit('capture');
      captures++;
      if(captures===1)return [];
      const a=captures===2?[{id:3}]:captures===3?[row]:[];
      return new Proxy(a,{get(xs,k){hit(k);return xs[k];}});
    },
    get next_id(){hit('counter');return 8;},
    get filter(){hit('selector');return [0,2,1][selector++];},
  };
  let output,error;
  try {output=api[mode](model);}catch(e){error=e;}
  if(cut>=0)ensure(error===fault && log.length===cut,'lost live projection exception');
  else if(error)throw error;
  return [log.join(' '),output];
}

export const names=[...mutable,'view','snapshot'];
export const expected={transitions:36,invalid:14,traces:9,stops:85,projections:72,reads:35};
export function check(api,rows) {
  equal(Object.keys(api).sort(),names.slice().sort());
  return readHistory(api,rows);
}
export function readHistory(api,rows,inspect) {
  let projections=0,reads=0;
  const result=writeHistory(api,rows,(model,[wantView,wantSaved,restored],decode)=>{
    const copy=row=>[row[0],row[1],decode(row[2])];
    const view=api.view(model),saved=api.snapshot(model);
    equal([view.active,view.total,view.filter,view.rows.map(t=>[t.id,t.done,t.title])],
      [...wantView.slice(0,3),wantView[3].map(copy)]);
    equal([saved.version,saved.next_id,saved.tasks.map(t=>[t.id,t.completed,t.title])],
      [...wantSaved.slice(0,2),wantSaved[2].map(copy)]);
    projections+=2;
    ensure(new Set([model.tasks,view.rows,saved.tasks]).size===3,'shared collection output');
    ensure(new Set([...model.tasks,...view.rows,...saved.tasks]).size===
      model.tasks.length+view.rows.length+saved.tasks.length,'shared row output');
    if(inspect)inspect(saved,restored,decode);
    if(view.rows.length)view.rows[0].title='changed';
    if(saved.tasks.length)saved.tasks[0].title='changed';
    ensure(!model.tasks.some(t=>t.title==='changed'),'projection mutated input');
  });
  const common='capture counter counter counter selector capture length capture length 0 ';
  const cases={
    view:[common+'done selector done id done title capture length selector',
      {rows:[{id:7,done:true,title:'🪴'}],active:1,total:1,filter:1}],
    snapshot:[common+'id done title capture length counter',
      {version:1,next_id:8,tasks:[{id:7,completed:false,title:'🪴'}]}],
  };
  for(const [mode,[schedule,value]] of Object.entries(cases)) {
    equal(observation(api,mode),[schedule,value]);
    const steps=schedule.split(' ');
    for(let i=1;i<=steps.length;i++){
      equal(observation(api,mode,i),[steps.slice(0,i).join(' '),undefined]);
      reads++;
    }
  }
  return {...result,projections,reads};
}
