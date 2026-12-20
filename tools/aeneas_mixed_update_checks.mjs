import {updateChecks} from './aeneas_live_update_checks.mjs';
import {rowAppendChecks} from './aeneas_row_append_checks.mjs';

function observe(api, record) {
  const rows = [];
  const append = record ? n => api.add(rows, n) : n => api.put(rows, n === 0);
  const step = n => {
    if (append(n) !== undefined) throw Error('borrowed push returned a value');
  };
  step(0);
  let error;
  try { api.plus(0xffffffff); } catch (e) { error = e; }
  if (error?.name !== 'Error' || error.message !== 'Rust panic')
    throw Error('missing offset overflow');
  if (api.plus(0xfffffffe) !== 0xffffffff) throw Error('wrong offset');
  step(7);
  const expected = record ? [{tag:0,active:false},{tag:7,active:false}] : [true,false];
  if (JSON.stringify(rows) !== JSON.stringify(expected)) throw Error('lost writes');
}

export function mixedUpdateChecks(key, reference, llbc, aeneas) {
  const record = key === 'mixedAppends';
  for (const api of [reference, llbc, aeneas]) observe(api, record);
  // Repeat the full proxy, alias, boundary and failure-prefix suites against
  // the combined modules. Standalone vector tests cannot detect crossed slots.
  return record ? rowAppendChecks(reference, llbc, aeneas) :
    updateChecks('transfers', reference, llbc, aeneas);
}
