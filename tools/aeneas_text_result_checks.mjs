// Exercise the public Result contract in both Node and Chromium. The owned
// success contains exactly the input string. A u32 zero may retain its sign.
export const textNames=['word_last','word_middle','word_first','flag_last','flag_first','text_last','literal','swapped'];
const whenTrue=[true,false,true,false,true,false,false,true];
const layouts=['sbn','snb','nbs','nsb','bsn','bns','sb','bs'];
const args=(i,s,b,n)=>Array.from(layouts[i],key=>({s,b,n})[key]);
function same(value,expected){
  const [key]=Object.keys(expected);
  if(Object.getPrototypeOf(value)!==Object.prototype||Reflect.ownKeys(value).length!==1||
    !Object.hasOwn(value,key)||!Object.is(value[key],expected[key]))throw Error('wrong text Result variant or value');
}

export function nativeText(api,rows){
  const decode=bytes=>new TextDecoder('utf-8',{fatal:true,ignoreBOM:true}).decode(Uint8Array.from(bytes));
  const counts=textNames.map(()=>0);
  for(const [i,bytes,b,n,success,out] of rows){
    same(api[textNames[i]](...args(i,decode(bytes),b,n)),success?{ok:decode(out)}:{err:out});
    counts[i]++;
  }
  if(rows.length!==192||counts.some(n=>n!==24))throw Error('incomplete text Result native oracle');
  return rows.length;
}

const guards={s:[TypeError,'Invalid Rust value'],b:[TypeError,'Expected a Rust bool'],n:[RangeError,'Expected a Rust u32']};
function reject(fn,input,kind){
  try{fn(...input);}catch(e){
    const [type,message]=guards[kind];
    if(e instanceof type&&e.message===message)return;
    throw e;
  }
  throw Error('accepted invalid public argument');
}
export function textInputs(reference,api){
  let histories=0,invalid=0;
  const bad={s:[null,1,{},new String('x'),'\ud800','x\udfff'],b:[0,1,{},'true',null],
    n:[-1,2**32,0.5,NaN,Infinity,1n,null]};
  for(const [i,name] of textNames.entries()){
    const layout=layouts[i];
    for(const flag of [false,true]){
      for(const text of ['', 'x\0y','\ufeff','🙏','e\u0301','中\n'])for(const word of [-0,0,0xffffffff]){
        const expected=flag===whenTrue[i]?{ok:text}:{err:i===6?4:i===7?9:word};
        const input=args(i,text,flag,word);
        for(const fn of [reference[name],api[name]]){
          const value=fn(...input);
          same(value,expected);
          if(value===fn(...input))throw Error('reused mutable Result');
        }
        histories++;
      }
      for(let j=0;j<layout.length;j++){
        const key=layout[j];
        for(const v of bad[key]){
          const input=args(i,'x',flag,17);
          input[j]=v;
          for(const fn of [reference[name],api[name]])reject(fn,input,key);
          invalid++;
        }
        const mixed=args(i,'x',flag,17).fill(null,j);
        for(const fn of [reference[name],api[name]])reject(fn,mixed,key);
        invalid++;
      }
    }
  }
  return {histories,invalid};
}
