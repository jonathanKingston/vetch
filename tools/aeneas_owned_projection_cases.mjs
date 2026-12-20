import {check as checkTask} from './aeneas_consumed_cases.mjs';
export const names = ['consume', 'retain_task_drop'];
const max = 0xffffffff;

function equal(a, b) {
  if (!Object.is(a, b)) throw Error('unexpected projection observation ' + String(a) + ' vs ' + String(b));
}

function make(next_id = 7, filter = 1, editing = {value: 2}) {
  return {model: {tasks: [{id: 1, title: '🦀\0β'}], next_id, filter}, editing, listeners: [{raw: max}]};
}

// Spell out both branches of the enum guard and the optional payload.
// The original argument is observed again *after* the entire validation.
function history(consume, populated) {
  const shape = [
    '?model', 'model', 'model', 'model', 'model', '?tasks', 'model', 'tasks', 'tasks.length',
    ...(populated ? ['tasks.0', '?id', 'id', 'id', 'id', '?title', 'title', 'tasks.length'] : []),
    'model', '?next_id', 'model', 'next_id', 'model', 'next_id', 'model', 'next_id',
    'model', '?filter', 'model', 'filter', ...(populated ? ['model', 'filter'] : []),
    '?editing', 'editing',
    ...(populated ? ['editing', 'editing', 'editing', '?value', 'editing', 'value',
      'editing', 'value', 'editing', 'value'] : []),
    '?listeners', 'listeners', 'listeners.length',
    ...(populated ? ['listeners.0', '?raw', 'raw', 'raw', 'raw', 'listeners.length'] : []),
    'model', 'final.next_id',
  ];
  for (let cut = 0; cut <= shape.length; cut++) {
    const log = [], token = {};
    let validated = false;
    function observe(k) {
      log.push(k);
      if (cut === log.length) throw token;
    }
    function wrap(target, prefix = '') {
      const deny = () => { throw Error('unexpected mutation during consumption'); };
      const proxy = new Proxy(target, {
        getOwnPropertyDescriptor(o, k) {
          observe('?' + k);
          return Reflect.getOwnPropertyDescriptor(o, k);
        },
        get(o, k, r) {
          equal(r, proxy);
          observe(prefix + k);
          if (k === 'listeners') validated = true;
          if (k === 'title') equal(consume(make(17)), 17);
          if (k === 'model' && validated) return wrap({next_id: max}, 'final.');
          return o[k];
        }, set: deny, deleteProperty: deny, defineProperty: deny,
      });
      return proxy;
    }
    const rows = wrap(populated ? [wrap({id: 1, title: '𐐷'})] : [], 'tasks.');
    const app = wrap({model: wrap({tasks: rows, next_id: 4, filter: Number(populated)}),
      editing: populated ? wrap({value: 9}) : null,
      listeners: wrap(populated ? [wrap({raw: 1})] : [], 'listeners.')});
    let failure;
    try { equal(consume(app), max); } catch (e) { failure = e; }
    equal(log.join(','), shape.slice(0, cut || shape.length).join(','));
    equal(failure, cut ? token : undefined);
  }
  return shape.length;
}

export function checkSingle({consume}, nativeRows) {
  const expected = [];
  for (const next of [0, 1, max]) for (const filter of [0, 1]) for (const editing of [null, {value: max}]) {
    const input = make(next, filter, editing);
    const before = JSON.stringify(input);
    equal(consume(input), next);
    equal(JSON.stringify(input), before);
    expected.push(next);
  }
  equal(expected.join('\n'), nativeRows.trim());
  // Repeated references are not copied, written or removed. The fourth
  // next_id read observes an update made by the final validator.
  const shared = {id: 4, title: 'text', raw: 44};
  const aliased = make();
  aliased.model.tasks = [shared, shared];
  aliased.listeners = [shared, shared];
  Object.defineProperty(shared, 'raw', {get() { aliased.model.next_id++; return 44; }});
  equal(consume(aliased), 13);
  equal(aliased.listeners.length, 2);
  equal(aliased.model.tasks[1], shared);
  const invalid = [null, {}, Object.create(make()), {...make(), model: null},
    ...[-1, 1.25, 2 ** 32, NaN, 3n].map(n => make(n)), make(1, 2), make(1, 0, {}),
    make(1, 1, {value: -1}), make(1, 0, {value: 2 ** 32}),
    {...make(), model: {...make().model, tasks: [{id: 0, title: '\udc00'}]}},
    {...make(), listeners: new Array(1)}, {...make(), listeners: [{raw: null}]},
    {...make(), listeners: [Object.create({raw: 1})]}];
  for (const input of invalid) {
    let error;
    try { consume(input); } catch (e) { error = e; }
    equal(error?.constructor, TypeError);
    equal(error.message, 'Invalid Rust value');
  }
  return {valid: expected.length, invalid: invalid.length, histories: 3,
    cuts: history(consume, false) + history(consume, true)};
}

export function check(api, nativeRows) {
  const [projection, task] = nativeRows.split('---\n');
  return {...checkSingle(api, projection), sibling: checkTask(api, task)};
}

export function lateInvalid({consume}, legacy) {
  for (const late of [null, -1, 2 ** 32]) {
    let reads = 0;
    const value = make();
    Object.defineProperty(value.model, 'next_id', {get() { return ++reads > 3 ? late : 7; }});
    let answer, error;
    try { answer = consume(value); } catch (e) { error = e; }
    equal(reads, 4);
    if (legacy) {
      equal(error, undefined);
      equal(answer, late);
    } else {
      equal(error?.constructor, RangeError);
      equal(error.message, 'Expected a Rust u32');
    }
  }
}
