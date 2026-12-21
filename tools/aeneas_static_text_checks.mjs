// Portable observables for the actual npm host and both scalar siblings.
export function checkStaticText(api, element) {
  const insist = (ok) => { if (!ok) throw Error('unexpected counter host result'); };
  const throws = (act, Type, message) => {
    try {act();} catch(error) {
      if (error.constructor===Type && error.message===message) return;
      throw error;
    }
    throw Error('accepted invalid counter input');
  };
  for(const word of [0,-0,1,10,65536,0x80000000,0xffffffff]) {
    insist(api.render(word)===undefined);
    insist(element.textContent===String(word));
  }
  const poison = {[Symbol.toPrimitive](){throw Error('premature conversion');}};
  const invalid=[-1,2**32,0.5,NaN,Infinity,'3',true,1n,null,undefined,poison];
  for(const arg of invalid) {
    throws(()=>api.render(arg),RangeError,'Expected a Rust u32');
    throws(()=>api.indexed_value(arg),RangeError,'Expected a Rust u32');
  }
  insist(element.textContent==='4294967295');
  insist(api.panic_if_requested(false)===7);
  throws(()=>api.panic_if_requested(true),Error,'Rust panic');
  throws(()=>api.panic_if_requested(poison),TypeError,'Expected a Rust bool');
  for(const i of [-0,0,1]) insist(api.indexed_value(i)===(i===1?11:7));
  for(const i of [2,3,0x80000000,0xffffffff]) throws(()=>api.indexed_value(i),Error,'Rust panic');
  return {valid:11,panics:5,invalid:23};
}
