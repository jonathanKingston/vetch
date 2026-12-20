import {nestedChecks} from './aeneas_nested_vector_checks.mjs';
import {rowReadChecks} from './aeneas_row_read_checks.mjs';

export function mixedChecks(reference, llbc, aeneas) {
  const modules = [reference, llbc, aeneas];
  const nested = nestedChecks(...modules);
  const rows = rowReadChecks(...modules);
  for (const api of modules) {
    if (api.plus(0xfffffffe) !== 0xffffffff) throw Error('checked scalar offset');
    let panic;
    try { api.plus(0xffffffff); } catch (e) { panic = e; }
    if (panic?.name !== 'Error' || panic.message !== 'Rust panic') throw Error('offset overflow');
    // Invoke a scalar from the second fetch of a row. This distinguishes
    // the selected value from the one inspected by the boundary validator.
    let visits = 0;
    const changing = new Proxy([{tag: 4, active: true}], {
      get(target, key) {
        if (key === '0' && ++visits === 2) return {tag: api.plus(4), active: true};
        return target[key];
      }
    });
    if (api.tags(changing) !== 5 || visits !== 2) throw Error('mixed root re-entry');
  }
  return {nested, rows, scalar: 3};
}
