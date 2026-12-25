// Check registration order, same-target identity, independent handles,
// synchronous re-entry, and failure identity without Node dependencies.
export function replay(api,host,repeated) {
  const check = (ok,label) => { if (!ok) throw Error('named factory '+label); };
  const marker = {};
  const handles = repeated ? 'entries' : 'handles';
  const getter = repeated ? api.key : api.handle;
  const order = repeated ? 'timer,event,event' : 'event,timer';
  const expected = order.split(',');
  const initial = repeated ? {beats:2, seen:5, sum:4} : {clicks:0, last:0, ticks:0};
  const records = [];
  host.reset((kind,handler,i) => {
    const h = {raw: i};
    records.push(h);
    return h;
  });
  const first = api.mount(), second = api.mount();
  check(first !== second && first[handles] !== second[handles], 'shared state');
  for (const [idx,state] of [first,second].entries()) {
    for (const key of Object.keys(initial)) check(state[key] === initial[key], 'initial '+key);
    check(state[handles].length === expected.length,'length');
    for (const [i,expectedKind] of expected.entries()) {
      const k = idx*expected.length+i;
      check(state[handles][i]===records[k] && getter(records[k])===k+1,'handle');
      check(host.calls[k].kind===expectedKind && host.calls[k].handler===host.calls[i].handler,'factory');
    }
  }
  const fns = host.calls.map(x => x.handler);
  if (repeated) check(fns[1] === fns[2] && records[1] !== records[2],'repeated handler');
  const timer = fns[expected.indexOf('timer')], event = fns[expected.indexOf('event')];
  check(timer !== event && timer.length===1 && event.length===2,'signature');
  timer(first); event(first,{raw:0xffffffff});
  const [ticks,count,last] = repeated ? ['beats','sum','seen'] : ['ticks','clicks','last'];
  check(first[ticks]===(repeated?5:1) && first[count]===(repeated?13:1) && first[last]===0xffffffff,'state');
  const unchanged = first[count];
  for (const [i] of expected.entries()) {
    host.reset((kind,fn,k) => {
      if (k === i+1) throw marker;
      return {raw:k};
    });
    let stopped = false;
    try { api.mount(); } catch (e) { if (e!==marker) throw e; stopped=true; }
    check(stopped && host.calls.length===i+1,'host stop');
  }
  host.reset((kind,fn,k) => {
    if (kind==='event') fn(first,{raw:k});
    else fn(first);
    return {raw:k};
  });
  const fresh = api.mount();
  check(fresh[count]===initial[count] && first[count]===unchanged+(repeated?18:1),'reentrant update');
  const old = first[last];
  first[count] = 0xffffffff;
  let panic = false;
  try { event(first,{raw:42}); } catch (error) {
    if (error.constructor !== Error || error.message !== 'Rust panic') throw error;
    panic=true;
  }
  check(panic && first[count]===0xffffffff && first[last]===old,'overflow order');
  return {registrations:expected.length, stops:expected.length, repeated};
}
