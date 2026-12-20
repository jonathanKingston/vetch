// Both operations return a fresh observation after the write. Setters
// may substitute a value, mutate a sibling, re-enter, or throw after commit.
function same(x,y) {
  if (JSON.stringify(x) !== JSON.stringify(y))
    throw Error('store/reload mismatch ' + JSON.stringify({actual:x, expected:y}));
}

function trace(fn, word, mode, cut = 0) {
  const key = word ? 'x' : 'active';
  const target = word ? {x:4,y:9} : {tag:4,active:false};
  const events = [], stop = {};
  let wrote = false, count = 0;
  const visit = label => {
    events.push(label);
    if (events.length === cut) throw stop;
  };
  const live = new Proxy(target, {
    getOwnPropertyDescriptor(t,k) {
      visit('own ' + k);
      return Reflect.getOwnPropertyDescriptor(t,k);
    },
    get(t,k) {
      visit('get ' + k);
      if (k === key && wrote && mode === 'invalid') return 'bad';
      if (word && k === key && ++count === 4) {
        if (mode === 'overflow') return 0xffffffff;
        if (mode === 'changed') return 10;
      }
      return t[k];
    },
    set(t,k,v) {
      t[k] = v;
      wrote = true;
      visit('set ' + k + ' ' + v);
      if (mode === 'reenter') {
        if (word) fn(t);
        else fn(t,false);
        t[word?'y':'tag'] = 91;
      }
      return true;
    }
  });
  let outcome;
  try { outcome = {value:word ? fn(live) : fn(live,true)}; }
  catch (e) { outcome = e === stop ? {stopped:true} : {error:[e.name,e.message]}; }
  return {events,outcome,target};
}

export function reloadChecks(key, reference, llbc, aeneas) {
  const word = key === 'wordReload';
  const name = word ? 'add_one' : 'toggle';
  const stats = {histories:0, cuts:0, stricter:0};
  const methods = [reference,llbc,aeneas].map(api=>api[name]);
  const guard = field=>['own '+field,'get '+field,'get '+field,'get '+field];
  const initial = word ? {x:4,y:9} : {tag:4,active:false};
  for (const mode of word ? ['stable','changed','reenter','overflow'] : ['stable','reenter']) {
    const overflow = mode === 'overflow', nested = mode === 'reenter';
    const amount = mode === 'changed' ? 11 : 5;
    const events = word ? [...guard('x'),...guard('y'),'get x'] : [...guard('tag'),'own active','get active'];
    if (!overflow) events.push(...(word ? ['set x '+amount,'get x'] : ['set active true','get active']));
    const value = word ? (nested ? 6 : amount) : !nested;
    const target = overflow ? initial : word ? {x:value,y:nested?91:9} : {tag:nested?91:4,active:value};
    const outcome = overflow ? {error:['Error','Rust panic']} : {value};
    for (const fn of methods) same(trace(fn,word,mode),{events,outcome,target});
    stats.histories++;
    for (let cut=1;cut<=events.length;cut++) {
      const before = events.slice(0,cut);
      const after = before.some(step=>step.startsWith('set '));
      const committed = word ? {x:amount,y:9} : {tag:4,active:true};
      const state = after ? (cut === events.length ? target : committed) : initial;
      for (const fn of methods) same(trace(fn,word,mode,cut),{events:before,outcome:{stopped:true},target:state});
      stats.cuts++;
    }
  }
  const late = trace(methods[0],word,'invalid');
  same(late.outcome,{value:'bad'});
  const error = word ? ['RangeError','Expected a Rust u32'] : ['TypeError','Expected a Rust bool'];
  for (const fn of methods.slice(1)) same(trace(fn,word,'invalid'),{...late,outcome:{error}});
  stats.stricter++;
  return stats;
}
