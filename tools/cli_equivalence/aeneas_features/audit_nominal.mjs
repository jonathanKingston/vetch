import assert from 'node:assert/strict';
import {mkdirSync} from 'node:fs';
import {join} from 'node:path';
import {hash} from '../../cli_parity/checks.mjs';

// Obtain Aeneas' nominal metadata for the exact same extraction. An empty
// Rust record and Rust unit both reduce to Lean Unit. The original
// declaration, type id and emitted name are needed to distinguish them.
export function nominalProfiles(id, f, file, bundle, source) {
  const helpers = {
    empty_record_fixture: {
      module: ['relay', 'advance', 'preserve'],
      choose: ['empty', 'relay', 'other', 'advance', 'preserve']
    },
    record_value_fixture: {
      module: ['advance', 'add_two'], snapshot: ['advance'], rewrite: ['snapshot', 'add_two', 'advance']
    }
  };
  if (!Object.hasOwn(helpers, id)) return;
  const dir = file('nominal');
  mkdirSync(dir);
  const input = file('Probe.llbc');
  f.run('metadata', join(bundle, 'aeneas'), ['-backend', 'lean', '-emit-json', input, '-dest', dir,
    '-namespace', 'AuditSource']);
  assert.equal(hash(join(dir, 'Probe.lean')), source.Probe);
  assert.equal(hash(input), source.llbc);
  const metadata = join(dir, 'translation.json');
  source.metadata = hash(metadata);
  return stem => ({emit: [], export: ['--nominal-types', metadata, input], helpers: helpers[id][stem] ?? []});
}

// Record numbering is local to a selection. Compare the complete signature,
// the constructor or projection operands, and every retained field layout
// using the corresponding whole-module record ids.
export function checkLayouts(unit, all, expected) {
  const full = all.records, local = unit.records ?? [];
  const ids = local.map(r => full.findIndex(x => x.name === r.name));
  assert(ids.every(i => i >= 0));
  assert.equal(new Set(ids).size, ids.length);
  const index = id => {
    assert(Number.isInteger(id) && id >= 0 && id < ids.length);
    return ids[id];
  };
  function rename(v) {
    if (Array.isArray(v)) {
      const result = v.map(rename);
      if (v[0] === 'record' || v[0] === 'field') result[1] = index(v[1]);
      return result;
    }
    if (v === null || typeof v !== 'object') return v;
    if (Object.hasOwn(v, 'record')) {
      assert.deepEqual(Object.keys(v), ['record']);
      return {record: index(v.record)};
    }
    return Object.fromEntries(Object.entries(v).map(([k, x]) => [k, rename(x)]));
  }
  assert.deepEqual(rename(local), ids.map(i => full[i]));
  assert.deepEqual(rename(unit.functions), expected);
}

export function detached(api, selected) {
  function fresh(name, ...args) {
    const a = api[name](...args), b = api[name](...args);
    assert.notEqual(a, b);
    assert.equal(Object.getPrototypeOf(a), Object.prototype);
    return [a, b];
  }
  for (const name of selected) {
    if (['empty', 'other', 'empty_alias'].includes(name)) {
      const [a, b] = fresh(name);
      assert.deepEqual(a, {});
      a.changed = true;
      assert.deepEqual(b, {});
    } else if (name === 'choose') {
      const [a, b] = fresh(name, false, 7);
      a.empty.changed = true;
      for (const other of [a.other, b.empty, b.other]) assert.deepEqual(other, {});
    } else if (['snapshot', 'rewrite'].includes(name)) {
      const [a, b] = fresh(name, 7, false, true);
      const copies = [a.before, a.after, a.alias, b.before, b.after, b.alias];
      assert.equal(new Set(copies).size, 6);
      a.alias.count = 999;
      for (const other of copies) if (other !== a.alias) assert.notEqual(other.count, 999);
    }
  }
}
