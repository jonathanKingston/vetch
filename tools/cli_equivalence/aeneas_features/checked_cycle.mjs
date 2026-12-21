import { llbcDecls, llbcPath } from '../../llbc.mjs';
// Authorize a silent self-edge from the original whole Charon module.
// The fresh exit and dispatch slot are private to the extracted program.
// Source equality is for the projection. The separate invariant proves
// its artificial exit cannot be reached from the actual public root.
import assert from 'node:assert/strict';
import {readFileSync} from 'node:fs';
import {join} from 'node:path';
import {hash, load, read, root, save} from '../../cli_parity/checks.mjs';
import {checkCycles, selectCycles} from '../../aeneas_silent_cycle.mjs';
import {requireLeanSuccess} from '../../lean_rejection.mjs';

const silent = join(root, 'proof/AeneasSilentCycle.lean');
const outer = join(root, 'proof/AeneasOuterBreak.lean');
export function cyclePins() {
  return Object.fromEntries([silent, outer, import.meta.filename,
    ...['local_roots', 'outer_break', 'silent_cycle'].map(key => join(root, 'tools/aeneas_' + key + '.mjs'))]
    .map(path => [path.split('/').at(-1), hash(path)]));
}

function outerExit(block) {
  return block.statements.some(({kind}) => kind.Break === 1 ||
    (kind.Loop && outerExit(kind.Loop)) || kind.Switch?.branches.some(outerExit));
}

export function projectCycle(input, names) {
  assert(names.every(name => /^AuditSource\.[a-zA-Z_][a-zA-Z0-9_]*$/.test(name)));
  const selected = names.map(n => n.slice('AuditSource.'.length));
  const local = llbcDecls(JSON.parse(input).translated.fun_decls).filter(f => f?.item_meta.is_local);
  const candidates = local.filter(f => {
    const rows = f.body.Structured.body.statements;
    const loop = rows[1]?.kind.Loop?.statements;
    return rows.length === 2 && loop?.length === 1 && loop[0].kind.Continue === 0;
  });
  assert.equal(candidates.length, 1, 'expected one isolated cycle');
  const name = llbcPath(candidates[0].item_meta.name)[1].Ident[0], index = selected.indexOf(name);
  assert(index >= 0, 'expected an exported cycle');
  const exits = local.some(f => outerExit(f.body.Structured.body));
  const {witness, ids, changes, projected} = selectCycles(input, selected, [name], exits);
  assert.deepEqual(witness.hidden, []);
  assert.equal(witness.selected, witness.input, 'expected the entire original module');
  assert.deepEqual(ids, [witness.roots[index]]);
  const selection = {witness, ids, changes, exits, name, index};
  return {selection, projected, verify(record, bytes) {
    assert.deepEqual(record, selection);
    checkCycles(input, selected, [name], exits, {...record, projected: bytes});
  }};
}

export function cycleLaw({name, index}) {
  assert(/^[A-Za-z_][A-Za-z0-9_]*$/.test(name) && Number.isSafeInteger(index) && index >= 0);
  let text = read(silent);
  assert(text.startsWith('import unit\nimport Cycle\n'));
  text = text.replace('import unit\n', 'import Claims\n');
  for (const key of ['source_eq', 'callee_eq', 'program']) {
    assert.equal(text.split(key + '7').length, 2);
    text = text.replace(key + '7', key + index);
  }
  return text.replaceAll('AuditSource.endless', 'AuditSource.' + name);
}

export function checkedCycle({input, file, names, kernel}) {
  const {selection, projected, verify} = projectCycle(input, names);
  const path = save(file('Cycle.llbc'), projected.toString('utf8'));
  const plan = save(file('selection.json'), selection);
  const check = () => verify(load(plan), readFileSync(path));
  check();
  return {path, certify() {
    if (selection.exits) {
      const routing = kernel('routing', [save(file('Routing.lean'), read(outer))]);
      requireLeanSuccess(routing, 'exit law', "'AeneasOuterBreak.exitLaw' does not depend on any axioms");
      requireLeanSuccess(routing, 'prefix law', "'AeneasOuterBreak.prefixLaw' depends on axioms: [propext]");
    }
    const law = save(file('Silent.lean'), cycleLaw(selection));
    const verified = kernel('silent', [law]);
    for (const lemma of ['silent', 'noExit', 'original', 'callee', 'translated'])
      requireLeanSuccess(verified, lemma, "'SilentCycle." + lemma + "' depends on axioms: [propext, Classical.choice, Quot.sound]");
    check();
    return {law: hash(law), projection: hash(path), selection: hash(plan)};
  }};
}
