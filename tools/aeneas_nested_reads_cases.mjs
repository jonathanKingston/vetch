// Shared Node and Chromium cases. The native oracle constructs a Rust
// event and evaluates score. Proxies separately test observable JS reads.
import {inputs as constructors} from './aeneas_nested_outputs_cases.mjs';

export const expected = {valid:432, panics:5, invalid:15, histories:12, stops:274};
export const names = ['score'];
export const inputs = constructors;
const circle = r => ({$tag:'Circle', _0:r});
const rect = (w,h) => ({$tag:'Rect', w, h});
const draw = (shape,b) => ({$tag:'Draw', _0:shape, _1:b});
const signal = (color,after) => ({$tag:'Signal', light:{$tag:color}, after});
const quit = () => ({$tag:'Quit'});
function event([k,a,b,flag]) {
  if (k === 0) return draw(a === 0 ? circle(b) : a === 1 ? rect(b,a) : {$tag:'Empty'}, flag);
  if (k === 1) return signal(a === 0 ? 'Red' : a === 1 ? 'Amber' : 'Green',b);
  return quit();
}

function same(actual,want) {
  if (!Object.is(actual,want)) throw Error('score got '+String(actual)+' expected '+String(want));
}
function call(fn,input,token) {
  try { return fn(input); } catch (e) {
    if (token && e === token) return 'stop';
    if (e.constructor === Error && e.message === 'Rust panic') return 'panic';
    if (e.constructor === TypeError && e.message === 'Invalid Rust value') return 'invalid';
    throw e;
  }
}

// Use valid stable inputs for validation. After that, record the exact
// receiver for every operation, including repeated reads and helper calls.
const histories = [
  [draw(circle(2),true), 'e.$tag e._0 c.$tag e._1 e._0 c._0', 2],
  [draw(circle(2),false), 'e.$tag e._0 c.$tag e._1 e._1 e._0 c.$tag c._0', 5],
  [draw(circle(2),false), 'e.$tag e._0 c.$tag e._1 e._1', 3, 'flag'],
  [draw(rect(13,7),false), 'e.$tag e._0 c.$tag e._0 c.h e._0 c.w', 20],
  [draw(rect(13,1),false), 'e.$tag e._0 c.$tag e._0 c.h e._1 e._0 c.$tag c.w c.h', 15],
  [draw({$tag:'Empty'},false), 'e.$tag e._0 c.$tag e._1 e._0 d.$tag d._0', 17, 'replace'],
  [draw(circle(0x80000000),false), 'e.$tag e._0 c.$tag e._1 e._1 e._0 c.$tag c._0', 'panic'],
  [signal('Red',4), 'e.$tag e.light c.$tag', 0],
  [signal('Amber',0), 'e.$tag e.light c.$tag e.after', 'panic'],
  [signal('Green',0), 'e.$tag e.light c.$tag e.after', 4],
  [signal('Green',4), 'e.$tag e.light c.$tag e.after e.after', 9, 'after'],
  [quit(), 'e.$tag', 5],
];

function history(fn,[original,order,answer,change],cut) {
  const log=[], token={};
  let live=false, index=0, reads=0;
  function trace(k) {
    log.push(k);
    if (log.length===cut) throw token;
  }
  function wrap(obj,id) {
    const proxy=new Proxy(obj,{
      get(t,k,r) {
        same(r,proxy);
        const key=id+'.'+k;
        trace(key);
        if (id==='e' && k==='$tag' && ++reads===2) live=true;
        if (live && ((change==='flag' && key==='e._1') ||
          (change==='replace' && key==='e._0') || (change==='after' && key==='e.after')) && ++index===2)
          return change==='flag' ? true : change==='replace' ? wrap(circle(8),'d') : 9;
        return Reflect.get(t,k,r);
      },
      getOwnPropertyDescriptor(t,k) { trace('?'+id+'.'+k); return Reflect.getOwnPropertyDescriptor(t,k); },
      ownKeys(t) { trace('*'+id); return Reflect.ownKeys(t); },
    });
    return proxy;
  }
  const value={...original};
  const guard=(id,fields) => ['?'+id+'.$tag',id+'.$tag',...fields,'*'+id,'?'+id+'.$tag'];
  const read=(name,count) => ['?'+name,...Array(count).fill(name)];
  const fields=[];
  for (const k of Object.keys(value).slice(1)) {
    let v=value[k];
    fields.push(...read('e.'+k, typeof v==='number'?3:1));
    if (typeof v==='object') {
      const inside=Object.keys(v).slice(1);
      fields.push(...guard('c',inside.flatMap(x=>read('c.'+x,3))),...inside.map(x=>'?c.'+x));
      value[k]=wrap(v,'c');
    }
  }
  const want=[...guard('e',fields),...Object.keys(value).slice(1).map(x=>'?e.'+x),...order.split(' ')];
  same(call(fn,wrap(value,'e'),token),cut?'stop':answer);
  same(log.join(),want.slice(0,cut || want.length).join());
  return want.length;
}

export function lateInvalid(api, original) {
  for (const bad of [-1,1.5,2**32]) {
    let n=0;
    const child={$tag:'Circle',get _0(){return ++n<=3?1:bad;}};
    same(call(api.score,draw(child,true)),original ? bad : 'invalid');
    same(n,4);
  }
}

export function check(api,native) {
  same(Object.keys(api).join(),'score');
  const rows=native.trimEnd().split('\n');
  same(rows.length,inputs.length);
  let panics=0;
  for (const [i,args] of inputs.entries()) {
    const panic=rows[i]==='panic';
    if (panic) panics++;
    same(call(api.score,event(args)),panic?'panic':JSON.parse(rows[i]));
  }
  same(api.score(draw(circle(-0),true)),-0);
  same(call(api.score,draw(rect(0xffffffff,7),true)),'panic');
  const invalid=[null,undefined,0,{},[],{$tag:'Other'}, {...quit(),extra:0},
    draw(null,true),draw(rect(2,3),0),draw({$tag:'Circle'},false),draw(circle(-1),false),
    draw(rect(7,1.5),true),signal('Purple',0),signal('Amber',2**32),signal('Red',false)];
  for (const value of invalid) same(call(api.score,value),'invalid');
  let stops=0;
  for (const row of histories) {
    const size=history(api.score,row,0);
    for (let i=1;i<=size;i++) { history(api.score,row,i); stops++; }
  }
  return {valid:rows.length,panics,invalid:invalid.length,histories:histories.length,stops};
}
