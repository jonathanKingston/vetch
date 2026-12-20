export const names = ['retain_task_drop'];

function equal(actual, expected) {
  if (!Object.is(actual, expected)) throw Error('unexpected consumption result ' + String(actual));
}

export function check(api, rows) {
  const consume = api.retain_task_drop, native = [];
  for (const id of [0, 1, 0xffffffff]) {
    for (const title of ['', 'Grüße', '📚', 'a\0b']) {
      const task = Object.freeze({id, title});
      equal(consume(task), undefined);
      native.push('ok');
    }
  }
  equal(native.join('\n'), rows.trim());
  const invalid = [null, [], {}, {id: 1}, {id: -1, title: ''}, {id: 2 ** 32, title: 'x'},
    {id: 2.5, title: ''}, {id: 1, title: 4}, {id: 1, title: '\udc00'},
    Object.create({id: 1, title: 'inherited'})];
  for (const input of invalid) {
    let failure;
    try { consume(input); } catch (e) { failure = e; }
    equal(failure?.constructor, TypeError);
    equal(failure.message, 'Invalid Rust value');
  }
  // The conditional drop has no user callback. There must be no second
  // pass over the validated object, writes or deletion after validation.
  const schedule = ['?id', 'id', 'id', 'id', '?title', 'title'];
  for (let cut = 0; cut <= schedule.length; ++cut) {
    const seen = [], token = {};
    const record = key => {
      seen.push(key);
      if (seen.length === cut) throw token;
    };
    const task = new Proxy({id: 4, title: '📚'}, {
      getOwnPropertyDescriptor(o, k) { record('?' + k); return Reflect.getOwnPropertyDescriptor(o, k); },
      get(o, k, r) {
        equal(r, task);
        record(k);
        if (k === 'title') equal(consume({id: 5, title: 'nested'}), undefined);
        return o[k];
      },
      set() { throw Error('unexpected write'); },
      deleteProperty() { throw Error('unexpected delete'); }
    });
    let failure;
    try { equal(consume(task), undefined); } catch (e) { failure = e; }
    equal(failure, cut ? token : undefined);
    equal(seen.join(','), schedule.slice(0, cut || schedule.length).join(','));
  }
  return {valid: native.length, invalid: invalid.length, histories: 1, cuts: schedule.length};
}
