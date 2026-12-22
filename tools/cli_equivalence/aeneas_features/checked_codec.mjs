// Pinned Charon pattern evidence is required before projecting any
// lifetime argument. Both the original and linked source are checked.
import assert from 'node:assert/strict';
import {parseChecked} from '../../aeneas_callback_projection.mjs';
import {specializePatterns, repairLiterals} from '../../aeneas_text_specialization.mjs';
import {normalizeLoops} from '../../aeneas_loop_exits.mjs';
import {bindBorrowedText} from '../../aeneas_borrowed_text_externals.mjs';
import {formatter, parser} from '../../aeneas_collection_format.mjs';
import {requireLeanSuccess, requireProcessSuccess} from '../../lean_rejection.mjs';
import {hash, read, save} from '../../cli_parity/checks.mjs';
import {storageWitness} from './storage_witness.mjs';

export function projectCodec(input, plan) {
  const doc = parseChecked(input);
  const counts = specializePatterns(doc.translated, plan);
  assert.deepEqual(Object.keys(counts).sort(), Object.values(plan.roles).map(String).sort());
  for (const n of Object.values(counts)) assert(Number.isSafeInteger(n) && n > 0);
  const loops = normalizeLoops(doc.translated);
  return {data:JSON.stringify(doc), counts, loops};
}

export function bindCodec(raw, input) {
  const printed = repairLiterals(raw, parseChecked(input));
  const code = bindBorrowedText(printed, {ownedView:true, directReplace:true, closedText:true});
  assert.deepEqual([...code.matchAll(/^axiom (\S+)/gm)].map(m=>m[1]), ['alloc.vec.Vec.remove']);
  return {printed, code};
}

export function appendCodec(p, code, names) {
  const entry = i => names[i].slice(p.module.length + 1);
  p.restore.writer = formatter(code, p, entry(8));
  p.restore.reader = parser(code, p, entry(9));
  assert.equal(p.restore.writer.root, names[8]);
  assert.equal(p.restore.reader.root, names[9]);
}

export function checkStorage(file, p, code, kernel) {
  const printed = file('Raw.lean'), obj = file('Raw.olean');
  requireProcessSuccess(kernel('raw', ['-o', obj, printed]), 'unlinked storage module');
  for (const name of ['Raw', 'Probe']) {
    const law = storageWitness(code, p, name);
    const witness = save(file('Storage' + name + '.lean'), law);
    requireLeanSuccess(kernel('storage-' + name, [witness]), 'storage source',
      'checked JSON source, loop bodies and 34 escape pairs');
    assert.equal(read(witness), law);
  }
  return Object.fromEntries(['Projection.llbc', 'patterns.json', 'Raw.lean', 'Raw.olean',
    'StorageRaw.lean', 'StorageProbe.lean'].map(n => [n, hash(file(n))]));
}

export function verifyCodecLedger(result, module, claims) {
  const output = requireLeanSuccess(result, module, "'CollectionWitness.json_matches' depends on axioms:");
  const ledger = [...output.matchAll(/^'CollectionWitness\.(\w+)' depends on axioms: \[([^\]]*)\]/gm)];
  assert.equal(claims.length, 40);
  assert.deepEqual(ledger.map(m=>m[1]), claims);
  const removal = ['body_eq','loop_eq','worker_eq','callee_eq1','callee_eq2','source_eq0','source_eq1',
    'clear_body','clear_loop','source_eq3'];
  for (const [,name,list] of ledger) {
    const deps = list.split(/,\s*/).filter(x => !['propext','Quot.sound','Classical.choice'].includes(x));
    assert.deepEqual(deps, removal.includes(name) ? [module+'.alloc.vec.Vec.remove'] : [], name);
  }
}
