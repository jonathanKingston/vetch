export const names=['snapshot'];
export const expected={valid:189,invalid:28,histories:8,stops:326};
const ensure=(b,m)=>{if(!b)throw new Error(m);};
const equal=(a,b,m)=>ensure(JSON.stringify(a)===JSON.stringify(b),m);
const titles=['','a\0b','δίπλα','🚲','é','e\u0301','\\"\n'];
const model=tasks=>({tasks,next_id:3});
const task=()=>({id:13,done:false,title:'β'});
const marker={};

function observe(snapshot,mode,stop=0) {
  const trace=[];
  const seen=item=>{
    trace.push(item);
    if (trace.length===stop) throw marker;
  };
  let count=0,tail=0,nested=false;
  const track=(target,get)=>new Proxy(target,{
    getOwnPropertyDescriptor(object,key) {
      seen('own '+key);
      return Reflect.getOwnPropertyDescriptor(object,key);
    },
    get(object,key){return get(object,key);},
    set(){throw Error('unexpected write to source');},
    deleteProperty(){throw Error('unexpected deletion from source');},
  });
  const row=id=>track({id,done:id%2===0,title:'π'+id},(o,k)=>{
    seen(id+'.'+k);
    if(mode==='nested' && k==='title' && count===3 && !nested) {
      nested=true;
      const value=snapshot(model([task()]));
      seen('returned '+value.tasks[0].title);
    }
    return o[k];
  });
  const a=row(1), b=row(2), replacement=row(3);
  const buffer=mode==='alias'?[a,a]:[a,b];
  const owner=track(model(buffer),(_,k)=>{
    if (k==='next_id') {
      seen('next '+(++tail));
      return tail===4?0xffffffff:tail;
    }
    const capture=++count;
    seen('tasks '+capture);
    const current=mode==='replace' && capture===3?[replacement,b]:buffer;
    return track(current,(v,key)=>{
      seen(capture+'['+key+']');
      if(key==='length'){
        if (mode==='shrink' && capture===3) return 0;
        if (mode==='short' && capture===4) return 1;
        if (mode==='wide' && (capture===2 || capture===3)) return 2**32;
        if (mode==='grow' && capture===1) return 0;
      }
      return v[key];
    });
  });
  try {
    const result=snapshot(owner);
    ensure(!stop && mode!=='shrink','missing failure '+mode);
    const ids=mode==='short'?[1]:mode==='replace'?[3,2]:mode==='alias'?[1,1]:[1,2];
    equal(result,{version:1,next_id:0xffffffff,tasks:ids.map(id=>({id,completed:id%2===0,title:'π'+id}))},mode);
    ensure(result.tasks!==buffer && result.tasks[0]!==result.tasks[1] &&
      result.tasks.every(x=>x!==a && x!==b && x!==replacement),'fresh result');
  } catch(error) {
    if (stop) ensure(error===marker,'exception identity '+mode+' '+stop);
    else ensure(mode==='shrink' && error.constructor===Error && error.message==='Rust panic','unexpected '+error);
  }
  return trace;
}

function schedule(mode) {
  const trace=['own tasks','tasks 1','1[length]'];
  if (mode!=='grow') for(let i=0;i<2;i++) {
    const id=mode==='alias'?1:i+1;
    trace.push('1['+i+']','own id',id+'.id',id+'.id',id+'.id','own done',id+'.done',
      'own title',id+'.title','1[length]');
  }
  trace.push('own next_id','next 1','next 2','next 3');
  const capture=k=>trace.push('tasks '+k,k+'[length]');
  capture(2);
  capture(3);
  if(mode==='shrink') return trace;
  for(let i=0;i<2;i++) {
    const id=i===0?(mode==='replace'?3:1):(mode==='alias'?1:2);
    trace.push((3+2*i)+'['+i+']',id+'.id',id+'.done',id+'.title');
    if(mode==='nested' && i===0) trace.push('returned β');
    capture(4+2*i);
    if(mode==='short') break;
    if(i===0) capture(5);
  }
  trace.push('next 4');
  return trace;
}

export function check({snapshot},native) {
  let valid=0,invalid=0,histories=0,stops=0;
  const encoder=new TextEncoder();
  for(const line of native.trim().split('\n')) {
    const [n,mask,next,version,next_id,rows]=JSON.parse(line);
    const tasks=Array.from({length:n},(_,i)=>Object.freeze({id:0xffffffff-i,
      done:!!(mask&(1<<i)),title:titles[(mask+i)%titles.length]}));
    const owner=Object.freeze({tasks:Object.freeze(tasks),next_id:next});
    const out=snapshot(owner);
    equal([out.version,out.next_id,out.tasks.map(r=>[r.id,r.completed,[...encoder.encode(r.title)]])],
      [version,next_id,rows],'native snapshot');
    ensure(out.tasks!==tasks && out.tasks.every((x,i)=>x!==tasks[i]),'detached snapshot');
    if(n) {
      out.tasks[0].title='changed';
      ensure(snapshot(owner).tasks[0].title===tasks[0].title,'cross-call isolation');
    }
    valid++;
  }
  const signed=snapshot({tasks:[{...task(),id:-0}],next_id:-0});
  ensure(Object.is(signed.next_id,-0) && Object.is(signed.tasks[0].id,-0),'signed zero');
  for(const bad of [null,[],{},model({}),model([null]),model([{}]),model(Array(1)),
      Object.create(model([])),model([Object.create(task())]),model([{...task(),done:1}]),
      model([{...task(),title:'\udc00'}]),model([{...task(),title:2}]),
      ...[-1,1.5,2**32,NaN,Infinity,1n,false,'0'].flatMap(v=>[model([{...task(),id:v}]),{tasks:[],next_id:v}])]) {
    try {snapshot(bad);throw Error('accepted invalid input');}
    catch(e){ensure(e.constructor===TypeError && e.message==='Invalid Rust value','wrong refusal');}
    invalid++;
  }
  for(const mode of ['normal','alias','replace','nested','short','shrink','grow','wide']) {
    const order=schedule(mode);
    equal(observe(snapshot,mode),order,mode+' observation order');
    for(let i=1;i<=order.length;i++) {
      equal(observe(snapshot,mode,i),order.slice(0,i),mode+' stop '+i);
      stops++;
    }
    histories++;
  }
  return {valid,invalid,histories,stops};
}

// The legacy boundary trusts late invalid reads. The checked output
// refuses to construct malformed Rust fields after an initially valid guard.
export function lateInvalid({snapshot},original) {
  for (const [key,value,kind] of [['id',-1,RangeError],['title','\ud800',TypeError],['done',0,TypeError]]) {
    let n=0;
    const input={get tasks(){return [++n===3?{...task(),[key]:value}:task()];},next_id:5};
    if(original) ensure(snapshot(input).tasks[0][key==='done'?'completed':key]===value,'late oracle');
    else {
      try {snapshot(input);throw Error('late invalid admitted');}
      catch(e){ensure(e.constructor===kind,'late refusal');}
    }
  }
}
