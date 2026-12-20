export const names = ['remove', 'toggle', 'clear_completed'];
function ensure(ok, label) {
  if (!ok) throw Error('indexed change ' + label);
}

function observe(run, mode, stop) {
  const state = [true, true], trace = [], fault = {};
  let captures = 0;
  function log(event) {
    trace.push(event);
    if (trace.length === stop) throw fault;
    ensure(trace.length < 120, 'unbounded observation');
  }
  const rows = state.map((done, i) => new Proxy({id:i, done, title:''}, {
    getOwnPropertyDescriptor(target, key) {
      log('own '+i+' '+key);
      return Reflect.getOwnPropertyDescriptor(target, key);
    },
    get(target, key) {
      log('read '+i+' '+key);
      return key === 'done' ? state[i] : target[key];
    },
    set(_, key, value) {
      ensure(key === 'done' && typeof value === 'boolean', 'unexpected write');
      log('write '+i+' '+value);
      state[i] = value;
      log('commit '+i);
      return true;
    },
  }));
  const tasks = mode === 'alias' ? [rows[0], rows[0]] : rows.slice();
  const model = new Proxy({tasks}, {
    getOwnPropertyDescriptor(target, key) {
      log('own '+key);
      return Reflect.getOwnPropertyDescriptor(target, key);
    },
    get(_, key) {
      ensure(key === 'tasks', 'receiver');
      const n = ++captures;
      log('vector '+n);
      const view = new Proxy(tasks, {
        get(target, key) {
          log('get '+n+' '+key);
          if (key === 'length') {
            if (mode === 'wide' && n === 2) return 2**32;
            if (mode === 'empty' && n === 2) return 0;
            if (mode === 'shrink' && n === 3) return 0;
            if (mode === 'late' && n === 4) return 0;
          }
          if (key === 'splice') return function(index, count) {
            ensure(this === view && count === 1, 'splice receiver');
            log('splice '+index);
            const removed = target.splice(index, count);
            log('removed '+rows.indexOf(removed[0]));
            return removed;
          };
          if (key === '0' && n === 5 && mode === 'fresh') return rows[1];
          return target[key];
        },
      });
      return view;
    },
  });
  let result;
  try { result = run(model, 0); }
  catch (e) {
    if (stop) { ensure(e === fault, 'throw identity'); result = 'threw'; }
    else { ensure(e?.constructor === Error && e.message === 'Rust panic', 'bad panic'); result = 'panic'; }
  }
  return {result, trace, state, order:tasks.map(t => rows.indexOf(t))};
}

// Validation, guard, row selection and mutation each use their original receiver.
function schedule(op, mode) {
  const last = mode === 'alias' ? 0 : 1;
  const own = i => ['own '+i+' id', ...Array(3).fill('read '+i+' id'), 'own '+i+' done',
    'read '+i+' done', 'own '+i+' title', 'read '+i+' title'];
  const capture = n => ['vector '+n, 'get '+n+' length'];
  const remove = (n,i) => ['get '+n+' splice', 'splice 0', 'removed '+i];
  const trace = ['own tasks', ...capture(1), 'get 1 0', ...own(0), 'get 1 length',
    'get 1 1', ...own(last), 'get 1 length', ...capture(2)];
  if (mode === 'empty') return {trace, result:false};
  trace.push(...capture(3));
  if (mode === 'shrink') return {trace, result:'panic'};
  trace.push('get 3 0', op === 'clear_completed' ? 'read 0 done' : 'read 0 id', ...capture(4));
  if (mode === 'late') return {trace, result:'panic'};
  if (op === 'toggle') {
    const dst = mode === 'fresh' ? 1 : 0;
    trace.push('get 4 0', 'read 0 done', ...capture(5), 'get 5 0', 'write '+dst+' false', 'commit '+dst);
  } else {
    trace.push(...remove(4,0));
    if (op === 'clear_completed') {
      trace.push(...capture(5), ...capture(6), 'get 6 0', 'read '+last+' done',
        ...capture(7), ...remove(7,last), ...capture(8));
    }
  }
  return {trace, result:true};
}

function replay(op, run) {
  const modes = ['plain', 'alias', 'wide', 'empty', 'shrink', 'late'];
  if (op === 'toggle') modes.push('fresh');
  let stops = 0;
  for (const mode of modes) {
    const {trace, result} = schedule(op, mode);
    const order = [0, mode === 'alias' ? 0 : 1], state = [true,true];
    for (let i=0; i<=trace.length; i++) {
      const complete = i === trace.length;
      const got = observe(run, mode, complete ? 0 : i+1);
      const label = op+' '+mode+' '+i;
      ensure(JSON.stringify(got.trace) === JSON.stringify(trace.slice(0,i+1)), 'trace '+label);
      ensure(got.result === (complete ? result : 'threw'), 'result '+label);
      ensure(got.order.join() === order.join() && got.state.every((v,k)=>v===state[k]), 'effects '+label);
      if (!complete) stops++;
      if (trace[i] === 'splice 0') order.shift();
      if (trace[i]?.startsWith('write ')) state[Number(trace[i][6])] = false;
    }
  }
  return {histories:modes.length, stops};
}

export const individual = {
  remove: {valid:124, invalid:16, histories:6, stops:185},
  toggle: {valid:124, invalid:16, histories:7, stops:235},
  clear_completed: {valid:31, invalid:12, histories:6, stops:224},
};
export const expected = {valid:279, invalid:44, histories:19, stops:644};
export function check(api, native, selected=names) {
  ensure(Object.keys(api).sort().join() === [...selected].sort().join(), 'exports');
  const ids = [0,1,1,0xffffffff];
  let valid=0, invalid=0, histories=0, stops=0;
  for (const [op,len,mask,id,changed,order,after] of native.trim().split('\n').map(s=>JSON.parse(s))) {
    if (!selected.includes(op)) continue;
    const items = Array.from({length:len}, (_,i)=>({id:ids[i],done:Boolean(mask & 2**i),title:'α\0🍐'+i}));
    const tasks = items.slice(), model = {tasks};
    const result = op === 'clear_completed' ? api[op](model) : api[op](model,id);
    ensure(result === changed && model.tasks === tasks && tasks.length === order.length, 'native result');
    ensure(tasks.every((r,i)=>r === items[order[i]] && r.id === ids[order[i]] &&
      r.title === 'α\0🍐'+order[i] && r.done === after[i]), 'native state');
    valid++;
  }
  for (const name of selected) {
    const run = api[name];
    const stats = replay(name,run);
    histories += stats.histories;
    stops += stats.stops;
    const bad = [null, [], {}, {tasks:null}, {tasks:[null]}, {tasks:[{}]}, {tasks:Array(1)},
      ...[{id:-1},{id:2**32},{done:1},{title:'\udc00'},{title:0}].map(value=>({tasks:[{id:0,done:true,title:'',...value}]}))];
    const ids = name === 'clear_completed' ? [] : [-1, 2**32, 0.5, 0n];
    for (const [model,id] of [...bad.map(m=>[m,0]), ...ids.map(v=>[{tasks:[]},v])]) {
      try { run(model,id); }
      catch (e) {
        ensure(id === 0 ? e instanceof TypeError && e.message === 'Invalid Rust value'
          : e instanceof RangeError && e.message === 'Expected a Rust u32', 'invalid '+name);
        invalid++;
        continue;
      }
      throw Error('accepted malformed input');
    }
  }
  return {valid,invalid,histories,stops};
}
