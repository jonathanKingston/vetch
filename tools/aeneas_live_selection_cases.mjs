export const names=['view'];
export const expected={valid:189,invalid:25,histories:12,stops:596};
const ensure=(b,m)=>{if(!b) throw new Error(m);};
const equal=(x,y,m)=>ensure(JSON.stringify(x)===JSON.stringify(y),m);
const titles=['','a\0b','δίπλα','🚲','é','e\u0301','\\"\n'];
const model=(tasks,filter=17)=>({tasks,next_id:0xffffffff,filter});
const item=id=>({id,done:id%2===0,title:'β'+id});
const selectors={
  all:[17,17,17,17], active:[7,7,7,7,7], completed:[9000,9000,9000,9000,9000,9000],
  switch:[17,7,9000,7], flip:[17,9000,7,9000], changing:[17,7,7,17],
  alias:[17,7,7,9000], replace:[17,17,7,7], nested:[17,17,17,7],
  shrink:[17], short:[17,7,9000], wide:[17,17,9000,7],
};

function exercise(run,mode,stop=0) {
  const trace=[],token={};
  const mark=v=>{
    trace.push(v);
    if (stop===trace.length) throw token;
  };
  const wrap=(target,get)=>new Proxy(target,{
    getOwnPropertyDescriptor(t,k){mark('own '+k);return Reflect.getOwnPropertyDescriptor(t,k);},
    get(t,k){return get(t,k);},
    set(){throw Error('write to input');},
    deleteProperty(){throw Error('deletion from input');},
  });
  let captures=0,reads=0,changing=0;
  const row=id=>wrap(item(id),(t,k)=>{
    mark(id+'.'+k);
    if(mode==='changing' && id===1 && captures===3 && k==='done') return ++changing!==2;
    if(mode==='nested' && captures===3 && k==='title') {
      const result=run(model([item(5)],7));
      mark('nested '+result.rows[0].title);
    }
    return t[k];
  });
  const first=row(1),second=row(2),other=row(3);
  const rows=[first,mode==='alias'?first:second];
  const owner=wrap(model(rows),(t,k)=>{
    if(k==='next_id') {mark(k);return t[k];}
    if(k==='filter') {
      const tag=selectors[mode][reads++];
      mark('tag '+tag);
      return tag;
    }
    ensure(k==='tasks','unexpected key');
    const n=++captures;
    mark('tasks '+n);
    return wrap(mode==='replace'&&n===3?[other,second]:rows,(v,p)=>{
      mark(n+'['+p+']');
      if(p==='length') {
        if(mode==='shrink' && n===3) return 0;
        if(mode==='short' && n===4) return 1;
        if(mode==='wide' && (n===2 || n===3)) return 2**32;
      }
      return v[p];
    });
  });
  let value;
  try {
    value=run(owner);
    ensure(!stop && mode!=='shrink','missed exception');
    ensure(value.rows!==rows && value.rows.every(x=>x!==first && x!==second && x!==other),'not detached');
    if(value.rows.length>1) ensure(value.rows[0]!==value.rows[1],'result rows aliased');
  } catch(e) {
    if(stop) ensure(e===token,mode+' error identity '+stop);
    else ensure(mode==='shrink' && e.constructor===Error && e.message==='Rust panic','failure order '+mode);
  }
  return {trace,value};
}

function expectedReads(mode) {
  const trace=['own tasks','tasks 1','1[length]'];
  const ids=mode==='alias'?[1,1]:[1,2];
  ids.forEach((id,i)=>trace.push('1['+i+']','own id',id+'.id',id+'.id',id+'.id',
    'own done',id+'.done','own title',id+'.title','1[length]'));
  trace.push('own next_id','next_id','next_id','next_id','own filter');
  const tags=selectors[mode].slice();
  const read=()=>{const t=tags.shift();trace.push('tag '+t);return t;};
  for(const expected of [17,7,9000]) if(read()===expected) break;
  const rows=[];
  let total=0,active=0;
  const capture=n=>trace.push('tasks '+n,n+'[length]');
  capture(2);
  for(const original of ids) {
    const id=mode==='replace' && total===0?3:original;
    const n=3+total*2;
    capture(n);
    if(mode==='shrink') return {trace,value:undefined};
    trace.push(n+'['+total+']',id+'.done');
    const row=item(id);
    if(mode==='changing' && id===1) row.done=true;
    if(!row.done) active++;
    const selector=read();
    if(selector!==17) trace.push(id+'.done');
    const seen=mode==='changing' && id===1?false:row.done;
    if(selector===17 || (selector===7?!seen:seen)) {
      trace.push(id+'.id',id+'.done',id+'.title');
      if(mode==='nested' && total===0) trace.push('nested β5');
      rows.push(row);
    }
    total++;
    capture(n+1);
    if(mode==='short') break;
  }
  const filter=read();
  ensure(!tags.length,'unused selector');
  return {trace,value:{rows,active,total,filter}};
}

export function check({view},native) {
  let valid=0,invalid=0,stops=0,histories=0;
  const encoder=new TextEncoder();
  for(const line of native.trim().split('\n')) {
    const [n,mask,tag,filter,active,total,rows]=JSON.parse(line);
    const tasks=Array.from({length:n},(_,i)=>Object.freeze({id:0xffffffff-i,
      done:!!(mask&(1<<i)),title:titles[(mask+i)%titles.length]}));
    const owner=Object.freeze(model(Object.freeze(tasks),tag));
    const out=view(owner);
    equal([out.filter,out.active,out.total,out.rows.map(r=>[r.id,r.done,[...encoder.encode(r.title)]])],
      [filter,active,total,rows],'native view');
    ensure(out.rows!==tasks && out.rows.every(x=>!tasks.includes(x)),'owned output');
    valid++;
  }
  const minus=view(model([{...item(1),id:-0}]));
  ensure(Object.is(minus.rows[0].id,-0),'signed zero');
  for(const bad of [null,[],{},model({}),model([null]),model([{}]),model(Array(1)),
      Object.create(model([])),model([Object.create(item(1))]),model([{...item(1),done:1}]),
      model([{...item(1),title:'\udc00'}]),model([{...item(1),title:2}]),
      ...[-1,0,1,2,16,18,9001,2**32,NaN,Infinity,7n,false,'17'].map(v=>model([],v))]) {
    try {view(bad);throw Error('accepted invalid input');}
    catch(e){ensure(e.constructor===TypeError && e.message==='Invalid Rust value','invalid boundary');}
    invalid++;
  }
  for(const mode of Object.keys(selectors)) {
    const expected=expectedReads(mode);
    equal(exercise(view,mode),expected,mode+' trace and result');
    for(let i=1;i<=expected.trace.length;i++) {
      equal(exercise(view,mode,i).trace,expected.trace.slice(0,i),mode+' stop '+i);
      stops++;
    }
    histories++;
  }
  return {valid,invalid,histories,stops};
}

export function lateInvalid({view},original) {
  for(const [key,value,kind] of [['id',-1,RangeError],['title','\ud800',TypeError],['done',0,TypeError],['filter',1,TypeError]]) {
    let n=0,selectors=0;
    const input={get tasks(){return [++n===3 && key!=='filter'?{...item(1),[key]:value}:item(1)];},
      next_id:5,get filter(){return ++selectors===3 && key==='filter'?value:17;}};
    if(original) {
      const result=view(input);
      ensure((key==='filter'?result.filter:result.rows[0][key])===value,'late oracle');
    } else {
      try {view(input);throw Error('late invalid accepted');}
      catch(e){ensure(e.constructor===kind,'late refusal '+key);}
    }
  }
}
