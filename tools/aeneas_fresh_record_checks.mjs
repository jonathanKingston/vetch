// Use the same public calls in Node and the browser, including the branch
// that would overflow if its fallback were evaluated eagerly.
export function checkFreshRecord(select) {
  const check=ok=>{if(!ok) throw Error('incorrect fresh record result');};
  const rejects=(act,type,message)=>{
    try {act();} catch (e) {
      if (e.constructor===type && e.message===message) return;
      throw e;
    }
    throw Error('missing record refusal');
  };
  const seen=new Set();
  for (const count of [0,-0,1,17,0x7fffffff,0xfffffffe,0xffffffff]) {
    for (const saved of [true,false]) {
      if (!saved && count===0xffffffff) {
        rejects(()=>select(false,count),Error,'Rust panic');
        continue;
      }
      const record=select(saved,count);
      check(Object.keys(record).join(',')==='count,items');
      check(Object.is(record.count,saved?count:count+1));
      check(Array.isArray(record.items) && record.items.length===0);
      check(!seen.has(record) && !seen.has(record.items));
      seen.add(record);
      seen.add(record.items);
      record.count=99;
      record.items.push(7);
    }
  }
  const poison={[Symbol.toPrimitive](){throw Error('converted invalid argument');}};
  for (const flag of [undefined,null,'false',0,1,1n,{},poison])
    rejects(()=>select(flag,poison),TypeError,'Expected a Rust bool');
  for (const word of [undefined,null,true,'7',1n,0.5,-1,2**32,NaN,Infinity,poison])
    for (const saved of [true,false])
      rejects(()=>select(saved,word),RangeError,'Expected a Rust u32');
  return {returned:seen.size/2,panics:1,invalid:30};
}
