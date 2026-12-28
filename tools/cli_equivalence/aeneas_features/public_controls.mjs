import { llbcDecls } from '../../llbc.mjs';
// Exercise the linked command. Only exact, normal compiler refusals count.
// Failure to create a fresh proof directory is tested separately.
import assert from 'node:assert/strict';
import {mkdirSync, readdirSync} from 'node:fs';
import {join, resolve} from 'node:path';
import {absent, hash, load, pair, read, refusal, root, run, save} from '../../cli_parity/checks.mjs';

assert.equal(process.argv.length, 5, 'expected COMMAND CLI_WORK NEW_DIRECTORY');
const [exe, work, out] = process.argv.slice(2).map(p => resolve(p));
mkdirSync(out);
const source = id => join(work, 'inputs', id + '.llbc');
const file = name => join(out, name);
const add = source('checked_add'), counter = source('counter');
const stale = file('existing');
mkdirSync(stale);
const retained = save(join(stale, 'unit.json'), '{"functions":[]}');
const before = hash(retained);
const report = {command: hash(exe), rejected: {}};
function check(id, input, table, reason, ...extra) {
  const dest = file(id + '.mjs');
  const bindings = save(file(id + '.json'), table);
  const evidence = file('proof-' + id);
  const result = run(exe, [input, dest, bindings, ...extra], {VETCH_AENEAS_EVIDENCE: evidence, PATH: ''});
  refusal(result, id, 'Aeneas emission failed: ' + reason, [...pair(dest), evidence]);
  report.rejected[id] = reason;
}
const unused = 'unused shared rename or import';
const missing = 'missing public selection';
check('unknown', add, {export_only: ['missing']}, missing);
check('duplicate', add, {export_only: ['checked_add', 'checked_add']}, 'empty or duplicate export_only selection');
check('alias', counter, {exports: {update_mut: 'update_count'}}, 'invalid or duplicate JS export');
check('unsafe-export', add, {exports: {checked_add: 'then'}}, 'unsafe then export for dynamic import');
check('unused', add, {exports: {missing: 'other'}}, unused);
check('stale-map', counter, read(join(root, 'bindings.json')) + ' ', unused);
check('untrusted-host', source('host'), read(join(root, 'bindings.json')) + ' ',
  'functional scalar input cannot carry host declarations');
const renamed = load(source('host'));
renamed.translated.crate_name = 'other';
check('wrong-crate', save(file('renamed.llbc'), renamed), read(join(root, 'bindings.json')),
  'unapproved static-text import table or source crate');
check('foreign', source('host'), {}, 'functional scalar input cannot carry host declarations');
check('authority', add, {host_signatures: {}}, 'explicit external host authority required');
check('import', add, {imports: {f: ['./x.mjs', 'f']}}, unused);
check('wrong-abi', join(work, 'public/sequence.llbc'), {export_only: ['unit_argument']},
  'public unit parameters are unsupported');
check('root', add, {scalar_core_root: 'unknown'}, 'scalar Core root must be a selected public function');
check('private', join(work, 'public/calls.llbc'), {export_only: ['subtract']}, missing);
check('add-selection', add, {export_only: ['checked_add'], checked_add_only: true},
  'add-only requires a complete unhosted module');
check('wrong-operation', source('scalar-fixture'), {checked_add_only: true},
  'add-only profile refuses non-add operation');
check('no-document', add, {}, 'usage: aeneas-emit-js INPUT.llbc OUTPUT.mjs BINDINGS.json', retained);
for (const [label, change, why] of [
  ['unsafe', d => { d.signature.is_unsafe = true; }, 'expected one safe public Rust definition for checked_add'],
  ['hidden', d => { d.item_meta.attr_info.public = false; }, missing],
  ['identity', d => { d.def_id++; }, 'inconsistent LLBC function identity'],
]) {
  const modified = load(add);
  const decl = llbcDecls(modified.translated.fun_decls).find(d => d?.item_meta.is_local);
  assert.equal(decl.item_meta.name.Untagged.elem.Ident[0], 'checked_add');
  change(decl);
  check(label, save(file(label + '.llbc'), modified), {}, why);
}

// No published outputs and no replay of a stale document on setup failure.
// This is a worker failure (exit 2), never evidence of semantic rejection.
const dest = file('stale.mjs');
const failure = run(exe, [add, dest, save(file('ordinary.json'), {})],
  {VETCH_AENEAS_EVIDENCE: stale, PATH: ''});
assert.equal(failure.error, undefined);
assert.equal(failure.signal, null);
assert.equal(failure.status, 2, failure.stderr);
assert.equal(failure.stdout, '');
assert.match(failure.stderr, /EEXIST/);
assert.match(failure.stderr, /checked export failed/);
assert.equal(hash(retained), before);
assert.deepEqual(readdirSync(stale), ['unit.json']);
absent(pair(dest));
report.stale = {status: failure.status, retained: before};
save(file('report.json'), report);
console.log(Object.keys(report.rejected).length, 'exact binding refusals and separate stale-directory failure');
