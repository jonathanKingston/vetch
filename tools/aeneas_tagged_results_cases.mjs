// Same native inputs in Node and Chromium. A Rust Err is a normal return.
// Only checked arithmetic failure follows the panic path.
export const names=['span','guarded','describe'];
export const allNames=['checked_sub','span','chain','guarded','recover','describe','nested','widen'];

const numbers=[0,1,2,7,49,50,51,100,0xfffffffe,0xffffffff];
const rows=[];
for(const a of numbers) for(const b of numbers) {
  for(const name of ['checked_sub','recover','describe','nested','widen']) rows.push([name,a,b]);
  for(const c of [0,1,50,0xffffffff]) rows.push(['span',a,b,c],['chain',a,b,c]);
  for(const on of [false,true]) rows.push(['guarded',on,a,b]);
}
export const commands=rows.map(row=>row.join(' ')).join('\n')+'\n';

function ensure(ok,why){if(!ok) throw Error(why);}
function observe(api,native,selection,whole) {
  const lines=native.trim().split('\n');
  ensure(lines.length===rows.length,'incomplete Result observations');
  ensure(Object.keys(api).sort().join()===[...(whole?allNames:selection)].sort().join(),'unexpected Result exports');
  let valid=0,invalid=0,panics=0,errors=0;
  for(let i=0;i<rows.length;i++) {
    const [name,...args]=rows[i];
    if(!selection.includes(name)) continue;
    const line=lines[i];
    let actual;
    try { actual=api[name](...args); }
    catch(e) {
      ensure(line==='panic' && e.constructor===Error && e.message==='Rust panic','unexpected exception '+rows[i]);
      panics++;
      continue;
    }
    ensure(line!=='panic' && JSON.stringify(actual)===line,'wrong result '+rows[i]);
    if(typeof actual==='object' && Object.hasOwn(actual,'err')) errors++;
    valid++;
  }
  for(const name of selection) {
    const args=rows.find(r=>r[0]===name).slice(1);
    for(const [i,argument] of args.entries()) {
      const malformed=typeof argument==='boolean'?[0,1,'true',null]:[null,-1,2**32,0.1,false,NaN,Infinity,0n];
      for(const bad of malformed) {
        const changed=[...args];changed[i]=bad;
        try{api[name](...changed);throw Error('accepted malformed input');}
        catch(e){
          const bool=typeof argument==='boolean';
          ensure(e.constructor===(bool?TypeError:RangeError) &&
            e.message==='Expected a Rust '+(bool?'bool':'u32'),'bad boundary '+name);
        }
        invalid++;
      }
    }
  }
  if(selection.includes('span')) {
    const a=api.span(-0,1,10),b=api.span(0,1,10);
    ensure(Object.is(a.ok.start,-0) && a.ok!==b.ok,'signed zero or shared success');
    const e=api.span(0,2,1),f=api.span(0,2,1);
    ensure(e.err!==f.err && e.err.limit===1 && e.err.got===2,'shared or inverted error');
  }
  if(selection.includes('guarded')) {
    const r=api.guarded(true,0xffffffff,1);
    ensure(r.err.$tag==='Flag' && r.err._0===true,'error must short circuit the addition');
  }
  return {valid,invalid,panics,errors};
}
export const check=(api,native)=>observe(api,native,names,false);
export const checkOne=(api,native,name)=>observe(api,native,[name],false);
export const checkAll=(api,native)=>observe(api,native,allNames,true);
export const expected={valid:1352,invalid:148,panics:148,errors:838};
export const individual={
  span:{valid:360,invalid:24,panics:40,errors:283},
  guarded:{valid:187,invalid:20,panics:13,errors:147},
  describe:{valid:70,invalid:16,panics:30,errors:0},
  tagged:{valid:617,invalid:60,panics:83,errors:430},
};
export const whole={names:allNames,check:checkAll};
