import { llbcDecls, llbcPath } from '../../llbc.mjs';
// All of these must fail before the proof worker starts. The unreviewed
// package and the reviewed package use different link-time entry flags.
import assert from 'node:assert/strict';
import {mkdirSync} from 'node:fs';
import {join, resolve} from 'node:path';
import {hash, load, pair, refusal, run, save} from '../../cli_parity/checks.mjs';

assert.equal(process.argv.length, 6, 'expected COMMAND UNREVIEWED_COMMAND CLI_WORK NEW_DIRECTORY');
const [exe, plain, work, out] = process.argv.slice(2).map(p => resolve(p));
mkdirSync(out);
const file = name => join(out, name);
const src = join(work, 'inputs/typed_host.llbc');
const binding = join(work, 'audit/manifests/typed_host-false.json');
const config = load(binding);
const report = {command: hash(exe), plain: hash(plain), rejected: {}};
assert.notEqual(report.command, report.plain);
function check(id, reason, input, table, command = exe) {
  const dest = file(id + '.mjs'), evidence = file(id + '-proof');
  const result = run(command, [input, dest, table], {VETCH_AENEAS_EVIDENCE: evidence, PATH: ''});
  refusal(result, id, 'Aeneas emission failed: ' + reason, [...pair(dest), evidence]);
  report.rejected[id] = reason;
}
check('unreviewed', 'explicit external host authority required', src, binding, plain);
const foreign = 'no reviewed host authority for these bindings';
for (const [name, reason, edit] of [
  ['module', foreign, t => { t.imports.mark[0] = './foreign.mjs'; }],
  ['symbol', foreign, t => { t.imports.mark[1] = 'query_value'; }],
  ['partial', foreign, t => { delete t.imports.query_value; }],
  ['argument', foreign, t => { t.host_signatures.mark[0] = ['bool']; }],
  ['result', foreign, t => { t.host_signatures.query_value[1] = 'text'; }],
  ['callback', foreign, t => { t.callback_state = 'mount'; }],
  ['partial-roots', 'production bindings disagree with optional text authority',
    t => { t.export_only = ['find']; }],
  ['borrowed', 'expected a single owned module without add-only or hybrid options',
    t => { t.owned_collections = false; }],
  ['unused', 'unused shared rename or import', t => { t.exports = {missing: 'extra'}; }],
  ['rename', 'unsafe then export for dynamic import', t => { t.exports = {find: 'then'}; }],
]) {
  const t = structuredClone(config);
  edit(t);
  check(name, reason, src, save(file(name + '.json'), t));
}
const bad = 'unexpected hosted declaration';
check('unhosted', bad, join(work, 'inputs/checked_add.llbc'), binding);
for (const [name, reason, edit] of [
  ['owner', bad, d => { llbcPath(d.item_meta.name)[0].Ident[0] = 'other'; }],
  ['index', bad, d => { llbcPath(d.item_meta.name)[1].Ident[1] = 1; }],
  ['duplicate', bad, d => { llbcPath(d.item_meta.name)[1].Ident[0] = 'query_value'; }],
  ['nonlocal', bad, d => { d.item_meta.is_local = false; }],
  ['width', 'expected a 64-bit source target', (_, t) => { t.target_information[0].value.target_pointer_size = 4; }],
]) {
  const doc = load(src), t = doc.translated;
  const mark = llbcDecls(t.fun_decls).find(d => d?.item_meta.name.Untagged.elem.Ident[0] === 'mark');
  assert(mark.item_meta.is_extern);
  edit(mark, t);
  check(name, reason, save(file(name + '.llbc'), doc), binding);
}
const named = join(work, 'inputs/host_callbacks.llbc');
const namedPolicy = join(work, 'audit/manifests/host_callbacks-false.json');
check('plain-callbacks', 'explicit external host authority required', named, namedPolicy, plain);
const full = 'functional callbacks require all original exports';
for (const [id, reason, edit] of [
  ['state', foreign, b => { b.callback_state = 'other'; }],
  ['event', foreign, b => { b.imports.host_event_function[1] = 'host_timer_function'; }],
  ['timer', foreign, b => { b.host_signatures.host_timer_function[0] = ['u32']; }],
  ['alias', full, b => { b.exports = {mount: 'other'}; }],
  ['selected', full, b => { b.export_only = ['mount']; }],
]) {
  const b = load(namedPolicy);
  edit(b);
  check('named-' + id, reason, named, save(file('named-' + id + '.json'), b));
}
check('crossing', bad, src, namedPolicy);
// Only the full, ordered browser surface may request the checked worker.
const revised = join(work, 'inputs/revised/todo-dom.llbc');
const dom = join(work, 'inputs/revised/dom-bindings.json');
check('plain-application', 'explicit external host authority required', revised, dom, plain);
for (const [name, edit] of [
  ['event', b => { b.imports.dom_add_event_listener[1] = 'dom_remove_event_listener'; }],
  ['state', b => { b.callback_state = 'Other'; }],
  ['partial', b => { b.export_only = ['mount']; }],
  ['order', b => { b.export_only.reverse(); }],
  ['alias', b => { b.exports = {mount: 'open'}; }],
]) {
  const b = load(dom);
  edit(b);
  assert.notDeepEqual(b, load(dom));
  check('application-' + name, foreign, revised, save(file('application-' + name + '.json'), b));
}
for (const [name, reason, edit] of [
  ['crate', 'invalid public root identity', t => { t.crate_name = 'other'; }],
  ['width', 'expected both original live application roots', t => { t.target_information[0].value.target_pointer_size = 4; }],
]) {
  const doc = load(revised);
  edit(doc.translated);
  check('application-' + name, reason, save(file('application-' + name + '.llbc'), doc), dom);
}
const model = join(work, 'inputs/todo.llbc');
const modelPolicy = 'expected an owned 64-bit collection and the original public names';
check('model-borrowed', modelPolicy, model, save(file('borrow.json'), {}));
check('model-name', modelPolicy, model, save(file('rename-model.json'), {owned_collections:true, exports:{view:'project'}}));
const narrow = load(model);
narrow.translated.target_information[0].value.target_pointer_size = 4;
check('model-width', modelPolicy, save(file('narrow.llbc'), narrow), save(file('owned.json'), {owned_collections:true}));
assert.equal(Object.keys(report.rejected).length, 35);
save(file('report.json'), report);
console.log('35 exact host, browser, model and source refusals');
