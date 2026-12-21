// Shared Node and Chromium observations. The comparison includes writes
// already performed when the receiver or a method result throws.
function check(ok,label){if(!ok)throw Error(label)}
// Keep BigInt, NaN and signed zero distinct in the malformed-input
// controls. Observations contain only plain records, arrays and scalars.
function equal(a,b){
  if(Object.is(a,b))return true;
  if(!a||!b||typeof a!=='object'||typeof b!=='object')return false;
  if(Array.isArray(a)!==Array.isArray(b)||(Array.isArray(a)&&a.length!==b.length))return false;
  const keys=Object.keys(a);
  return keys.length===Object.keys(b).length&&keys.every(k=>Object.hasOwn(b,k)&&equal(a[k],b[k]));
}
function same(a,b,label){check(equal(a,b),label)}

function observe(fn,key,mode,stop=0){
  const push=key==='pushFront',row=key==='rowFront';
  const log=[],fault={};
  const first={enabled:true,position:21},second={enabled:false,position:3};
  const items=row?[first,second]:[8,4];
  const id=v=>v===first?'first':v===second?'second':typeof v==='number'?v:'other';
  let lengths=0,nested=false;
  const point=(...event)=>{log.push(event);if(log.length===stop)throw fault};
  const receiver=new Proxy(items,{
    get(a,k,r){
      point('get',String(k));
      if(k==='length'&&++lengths===4&&mode==='shrink')return 0;
      if(k==='push')return function(value){
        check(this===receiver,'push receiver');
        point('push',value);a.push(value);point('pushed');
      };
      if(k==='splice'){
        if(mode==='reenter'&&!nested){
          nested=true;
          const removed=push?fn(receiver,77):fn(receiver);
          check(removed===(row?first:8),'nested result');
          point('resumed',id(removed));
        }
        return function(rank,count){
          check(this===receiver&&rank===0&&count===1,'splice receiver or arguments');
          point('splice',rank,count);
          const result=a.splice(rank,count);point('spliced');
          return {get 0(){point('returned',id(result[0]));return result[0]}};
        };
      }
      if(row&&(k==='0'||k==='1')&&a[k])return new Proxy(a[k],{
        getOwnPropertyDescriptor(t,p){point('own',k,p);return Reflect.getOwnPropertyDescriptor(t,p)},
        get(t,p){point('field',k,p);return t[p]}
      });
      return Reflect.get(a,k,r);
    }
  });
  let outcome;
  try{outcome=['ok',id(push?fn(receiver,99):fn(receiver))]}
  catch(error){outcome=error===fault?['injected']:[error.name,error.message]}
  return {log,outcome,items:items.map(id)};
}

export function removalChecks(key,legacy,llbc,aeneas){
  const push=key==='pushFront',owned=key==='ownedFront',word=owned||key==='wordFront';
  check(push||word||key==='rowFront','unexpected removal case');
  const [before,...after]=[legacy,llbc,aeneas].map(m=>push?m.update:owned?m.take:word?m.shift:m.front);
  const count={histories:0,cuts:0,invalid:0,boundary:0};
  for(const mode of ['normal','shrink','reenter']){
    const want=observe(before,key,mode);
    const nested=mode==='reenter';
    const first=push||word?8:'first',second=push||word?4:'second';
    same(want.outcome,mode==='shrink'?['Error','Rust panic']:
      ['ok',nested?second:first],'reference return');
    const expected=mode==='shrink'?[first,second]:nested?[]:[second];
    if(push)expected.push(...(nested?[99,77]:[99]));
    same(want.items,expected,'reference remainder');
    for(const fn of after)same(observe(fn,key,mode),want,'live removal');
    count.histories++;
    for(let i=1;i<=want.log.length;i++){
      const prefix=observe(before,key,mode,i);
      same(prefix.outcome,['injected'],'thrown value identity');
      same(prefix.log,want.log.slice(0,i),'exception prefix');
      for(const fn of after)same(observe(fn,key,mode,i),prefix,'partial removal');
      count.cuts++;
    }
  }
  for(const fn of [before,...after]){
    const empty=[];
    if(push){
      check(Object.is(fn(empty,-0),-0)&&empty.length===0,'negative zero update');
    }else{
      let outcome;try{fn(empty)}catch(e){outcome=[e.name,e.message]}
      same(outcome,['Error','Rust panic'],'empty removal');
      if(word){
        const values=[-0,0xffffffff];
        check(Object.is(fn(values),-0)&&values.length===1&&values[0]===0xffffffff,'signed zero and tail');
        continue;
      }
      const row=Object.freeze({enabled:false,position:0xffffffff});
      const both=[row,row];
      check(fn(both)===row&&both.length===1&&both[0]===row,'duplicate row identity');
    }
  }
  count.boundary=push?1:2;
  const cases=push?[[null,1],[[true],0],[[1],-1],[[1],1n],[[1],2**32],[[NaN],1]]:
    word?[[null],[[null]],[[true]],[[0,-1]],[[1n]],[[NaN]],[[2**32]]]:
    [[null],[[null]],[[{enabled:true}]],[[{enabled:0,position:2}]],[[{enabled:false,position:-1}]]];
  for(const args of cases){
    function run(fn){
      const copy=structuredClone(args);
      try{fn(...copy)}catch(e){return [e.name,e.message,copy[0]]}
      throw Error('accepted malformed removal');
    }
    const expected=run(before);
    check(['TypeError','RangeError'].includes(expected[0]),'invalid input category');
    same(expected[2],args[0],'mutated invalid input');
    for(const fn of after)same(run(fn),expected,'invalid removal');
    count.invalid++;
  }
  return count;
}
