// The cases exercise private array construction, including checked element
// arithmetic, a checked selector and a second lookup after the first succeeds.
const limits=[0,1,2,3,4,255,65536,0x80000000,0xfffffffe,0xffffffff];
export const arrayCases={
  pair:limits.map(i=>[17,0xffffffff,i]),
  repeat:limits.map(i=>[i,0x80000000]),
  arithmetic:limits.flatMap(i=>[[i,1,2],[i,0xffffffff,0],[i,1,0]]),
  offset:limits.map(i=>[42,i]),
  sum:limits.flatMap(i=>limits.map(j=>[i,j])),
};

export function arrayChecks(legacy,llbc,aeneas) {
  function apply(api,name,args) {
    try{return {value:api[name](...args)}}
    catch(e){return {type:e.constructor.name,message:e.message}}
  }
  const counts={valid:0,invalid:0,panics:0};
  function compare(name,args,invalid=false){
    const ref=apply(legacy,name,args);
    if(invalid){
      if(ref.type!=='RangeError'||ref.message!=='Expected a Rust u32')throw Error('bad scalar guard');
      counts.invalid++;
    }else{
      counts.valid++;
      if(ref.type){
        if(ref.type!=='Error'||ref.message!=='Rust panic')throw Error('unexpected reference failure');
        counts.panics++;
      }
    }
    for(const module of [llbc,aeneas]){
      const got=apply(module,name,args);
      if(!Object.is(got.value,ref.value)||got.type!==ref.type||got.message!==ref.message)
        throw Error('array disagreement in '+name+' for '+args.map(String).join(','));
    }
  }
  for(const [name,rows] of Object.entries(arrayCases)){
    for(const args of rows)compare(name,args);
    for(let i=0;i<rows[0].length;i++){
      for(const value of [-1,0x100000000,0.25,NaN,Infinity,null,undefined,true,'3',1n,{}]){
        // Out-of-bounds or overflowing evaluation must wait for every guard.
        const args=rows[0].map(()=>0xffffffff);
        args[i]=value;
        compare(name,args,true);
      }
    }
  }
  compare('pair',[-0,17,0]);
  compare('pair',[0xffffffff,9,-0]);
  if(counts.valid!==162||counts.invalid!==132||counts.panics===0)throw Error('missing array rows');
  return counts;
}
