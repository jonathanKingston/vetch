import {names as views,readHistory,expected as previous} from './aeneas_collection_view_cases.mjs';

function ensure(value,why){if(!value)throw Error(why);}
function equal(x,y){ensure(JSON.stringify(x)===JSON.stringify(y),JSON.stringify([x,y]));}
function shape(m){return [m.next_id,m.filter,m.tasks.map(t=>[t.id,t.done,t.title])];}

// Each capture selects a different array. Read a length beyond u32 before
// reborrowing the shorter vector, and a different id on each row read.
export function observation(api,mode,cut=-1){
  let captures=0,key=0,next=0;
  const trace=[],fault={};
  const hit=k=>{trace.push(k);if(trace.length===cut)throw fault;};
  const row={
    get id(){hit('id');return ++key;},
    get completed(){hit('done');return true;},
    get title(){hit('title');return '\u2003🦀 ';}
  };
  const input={
    get version(){hit('version');return mode==='old'?0:1;},
    get next_id(){hit('next');return ++next===6?17:5;},
    get tasks(){
      hit('rows');
      const c=++captures;
      if(c===1)return [];
      return new Proxy(c===3&&mode!=='short'?[row]:[],{get(xs,k){
        hit(k);
        if(c===2&&k==='length')return 2**32;
        return xs[k];
      }});
    }
  };
  let model,error;
  try {model=api.restore(input);}catch(e){error=e;}
  if(cut>=0)ensure(error===fault&&trace.length===cut,'lost restore exception');
  else if(mode==='short')ensure(error?.message==='Rust panic','missing bounds panic');
  else if(error)throw error;
  return [trace.join(' '),model&&shape(model)];
}

export const names=['new_model',...views,'restore'];
export const expected={...previous,restored:36,reset:6,liveReads:45};
export function check(api,rows){
  equal(Object.keys(api).sort(),names.slice().sort());
  return modelHistory(api,rows);
}
export function modelHistory(api,rows){
  const blank=[1,0,[]], first=api.new_model(), second=api.new_model();
  equal(shape(first),blank);
  ensure(first!==second&&first.tasks!==second.tasks,'shared initializer');
  let restored=0,reset=0,liveReads=0;
  const result=readHistory(api,rows,(saved,record,decode)=>{
    const [next,filter,tasks]=record;
    const expected=[next,filter,tasks.map(([id,done,t])=>[id,done,decode(t)])];
    const output=api.restore(saved);
    equal(shape(output),expected);
    ensure(output.tasks!==saved.tasks&&!output.tasks.some(t=>saved.tasks.includes(t)),'row escaped');
    if(saved.tasks.length)saved.tasks[0].title='replaced';
    equal(shape(output),expected);
    restored++;
  });
  const row={id:1,completed:true,title:' a '};
  for(const changes of [{version:2},{next_id:0},{tasks:[row,row]},{tasks:[{...row,id:0}]},
      {tasks:[row,{...row,id:3}]},{tasks:[row,{...row,id:2,title:'\u0085'}]}]){
    const m=api.restore({version:1,next_id:3,tasks:[row],...changes});
    equal(shape(m),blank);
    ensure(m.tasks!==first.tasks,'reused fallback');
    reset++;
  }
  const initial='version version version next next next rows version';
  const guard=initial+' next rows length rows length';
  const cases={
    old:[initial,blank],
    short:[guard,undefined],
    fresh:[guard+' 0 title id id next id done id rows length next',[17,0,[[3,true,'🦀']]]]
  };
  for(const [mode,[schedule,value]] of Object.entries(cases)){
    equal(observation(api,mode),[schedule,value]);
    const steps=schedule.split(' ');
    for(let i=1;i<=steps.length;i++){
      equal(observation(api,mode,i),[steps.slice(0,i).join(' '),undefined]);
      liveReads++;
    }
  }
  return {...result,restored,reset,liveReads};
}
