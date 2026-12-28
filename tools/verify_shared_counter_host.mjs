// Unchanged src/host.rs through typed Core and Oxc. Use a controlled ESM
// host here so malformed JS replies and exact thrown values are observable.
// The real d3-format/browser run belongs to the separate application gate.
import { llbcDecls, llbcPath } from './llbc.mjs';
import assert from 'node:assert/strict';
import { spawnSync } from 'node:child_process';
import { createHash } from 'node:crypto';
import { existsSync, mkdirSync, mkdtempSync, readFileSync, writeFileSync } from 'node:fs';
import { join } from 'node:path';
import { pathToFileURL } from 'node:url';
import { requireLeanRejection, requireProcessSuccess } from './lean_rejection.mjs';

const [emitter, reference, llbc, stage] = process.argv.slice(2);
assert(stage, 'expected EMITTER REFERENCE HOST.llbc STAGE');
const dir = mkdtempSync(join(stage, 'counter-host-'));
const out = join(dir, 'dist');
mkdirSync(out);
mkdirSync(join(dir, 'browser'));
const policy = 'counter-host-bindings.json';
const load = file => JSON.parse(readFileSync(file, 'utf8'));
const sha = file => createHash('sha256').update(readFileSync(file)).digest('hex');
const table = load(policy);
assert.deepEqual(table.imports, load('bindings.json').imports);
assert.deepEqual(table.imports, {
  format_count: ['../browser/host.mjs', 'formatCount'],
  set_element_text: ['../browser/host.mjs', 'setElementText'],
});
assert.deepEqual(table.host_signatures, {
  format_count: [['u32'], "&'static str"], set_element_text: [['&str','&str'], 'unit'],
});
const write = (name, value) => {
  const path = join(dir, name);
  writeFileSync(path, JSON.stringify(value));
  return path;
};
const manifest = (root, name) => write(name + '.json', {
  roots: [root], exports: [{name, function: 0}], boundary: 'checked_rust_scalars',
});
const roots = manifest('render', 'render');
const run = (cmd, args) => spawnSync(cmd, args, {encoding:'utf8'});
const core = run(reference, [llbc, roots, policy]);
requireProcessSuccess(core, 'counter native/Core oracle');
assert.equal(core.stdout, '3 native and 12 Core static-text host histories passed\n');
assert.equal(core.stderr, '');
const compile = (label, input, auth, extra = [], unit = roots) =>
  run(emitter, ['llbc', input, unit, join(out, label + '.mjs'),
    ...(auth ? ['--host-bindings', auth] : []), ...extra]);
for (const label of ['unit', 'repeat']) {
  requireProcessSuccess(compile(label, llbc, policy), label);
}
for (const ext of ['mjs', 'd.mts']) {
  assert.deepEqual(readFileSync(join(out,'unit.'+ext)), readFileSync(join(out,'repeat.'+ext)));
}
assert.equal(readFileSync(join(out,'unit.d.mts'),'utf8'), 'export function render(p0: number): void;\n');

const hostFile = join(dir, 'browser/host.mjs');
writeFileSync(hostFile, [
  'export let formatCount, setElementText;',
  'export function install(format, set) { formatCount = format; setElementText = set; }',
].join('\n'));
const {install} = await import(pathToFileURL(hostFile));
const app = await import(pathToFileURL(join(out, 'unit.mjs')));
assert.deepEqual(Object.keys(app), ['render']);
const {render} = app;
let calls = [];
function hosts(format, set = () => {}) {
  calls = [];
  install((...args) => { calls.push(['format', ...args]); return format(...args); },
    (...args) => { calls.push(['set', ...args]); return set(...args); });
}
for (const count of [-0, 0, 17, 0xffffffff]) {
  const text = '🌱\0' + count;
  hosts(() => text);
  assert.equal(render(count), undefined);
  assert.deepEqual(calls, [['format',count],['set','count',text]]);
}
for (const text of ['', 'A\n🌱\0', 'e\u0301']) {
  hosts(() => text);
  assert.equal(render(10), undefined);
  assert.deepEqual(calls, [['format',10],['set','count',text]]);
}
for (const count of [-1, 2**32, 1.5, NaN, Infinity, '5', true, 1n, null, {}]) {
  hosts(() => 'unreachable');
  assert.throws(() => render(count), {name:'RangeError',message:'Expected a Rust u32'});
  assert.deepEqual(calls, []);
}
let observed = 0;
const malicious = new Proxy({}, {get() { observed++; throw new Error('unexpected read'); }});
for (const reply of [undefined, null, false, 7, 1n, Symbol(), new String('unsafe'), malicious, '\ud800', '\udc00']) {
  hosts(() => reply);
  assert.throws(() => render(3), {name:'TypeError',message:'Expected a Rust string slice'});
  assert.deepEqual(calls, [['format',3]]);
}
// Keep the existing void sink ABI. Its return is ignored without reading it.
hosts(() => 'done', () => malicious);
assert.equal(render(11), undefined);
assert.deepEqual(calls, [['format',11], ['set','count','done']]);
assert.equal(observed, 0);
const token = {};
const fail = () => { throw token; };
hosts(fail);
assert.throws(() => render(7), error => error === token);
assert.deepEqual(calls, [['format',7]]);
hosts(() => 'seven', fail);
assert.throws(() => render(7), error => error === token);
assert.deepEqual(calls, [['format',7], ['set','count','seven']]);
hosts(n => { if (n === 1) render(2); return String(n); });
render(1);
assert.deepEqual(calls, [['format',1],['format',2],['set','count','2'],['set','count','1']]);

const source = load(llbc);
function fixture(doc) {
  const t = doc.translated;
  const find = name => llbcDecls(t.fun_decls).find(d => d?.item_meta.name.Untagged.elem?.Ident?.[0] === name);
  const root = find('render');
  const body = root.body.Structured;
  const statements = body.body.statements.map(s => s.kind);
  const [format, set] = statements.flatMap(s => s.Call ? [s.Call] : []);
  const literal = statements.find(s => s.Assign?.[1]?.Ref?.place.kind.Global).Assign[1].Ref;
  const global = t.global_decls[literal.place.kind.Global.id].Ok;
  return {t, root, body, format, set, literal, global, formatter:find('format_count'), setter:find('set_element_text')};
}
// A second valid body must drive both the selected root and the literal.
const different = structuredClone(source);
const other = fixture(different);
other.root.item_meta.name.Untagged.elem.Ident[0] = 'renamed';
other.global.value.Untagged.kind.Str = 'other';
requireProcessSuccess(compile('different', write('different.llbc', different), policy, [],
  manifest('renamed', 'draw')), 'independent root and changed literal');
const {draw} = await import(pathToFileURL(join(out,'different.mjs')));
hosts(() => 'value');
draw(5);
assert.deepEqual(calls, [['format',5], ['set','other','value']]);

let rejected = 0;
function refuses(label, reason, input = llbc, auth = policy, extra = []) {
  const result = compile(label, input, auth, extra);
  const expected = 'scalar unit refused: ' + reason;
  assert.equal(result.stderr.trimEnd(), expected, label);
  requireLeanRejection(result, label, expected);
  assert.equal(result.stdout, '');
  assert(!existsSync(join(out,label+'.mjs')) && !existsSync(join(out,label+'.d.mts')));
  rejected++;
}
refuses('absent', 'scalar Core refuses generic calls', llbc, null);
refuses('legacy', 'missing authorized host signatures', llbc, 'bindings.json');
refuses('wire', 'static-text imports require primitive LLBC lowering', llbc, policy, ['--wire-views']);
refuses('external', 'static-text imports require primitive LLBC lowering', llbc, policy, ['--wire-views','--external-views']);
const unapproved = 'unapproved static-text import table or source crate';
for (const [label, change] of [
  ['wrong-module', t => { t.imports.format_count[0] = './other.mjs'; }],
  ['wrong-alias', t => { t.imports.format_count[1] = 'setElementText'; }],
  ['wrong-schema', t => { t.host_signatures.format_count[1] = 'text'; }],
  ['missing-slot', t => { delete t.imports.format_count; delete t.host_signatures.format_count; }],
  ['foreign-policy', t => { t.static_text_crate = 'other'; }],
]) {
  const copy = structuredClone(table);
  change(copy);
  refuses(label, unapproved, llbc, write(label+'.json',copy));
}
const unsigned = structuredClone(table);
delete unsigned.static_text_crate;
refuses('unsigned','host import must preserve authorized symbol',llbc,write('unsigned.json',unsigned));
const duplicate = join(dir,'duplicate.json');
writeFileSync(duplicate, readFileSync(policy,'utf8').replace('{','{"imports":{},'));
refuses('duplicate-policy', unapproved, llbc, duplicate);
const staticResult = "static text requires an immutable builtin &'static str result";
for (const [label, reason, mutate] of [
  ['crate', unapproved, f => { f.t.crate_name = 'other'; }],
  ['foreign', 'static-text host declaration identity mismatch', f => { llbcPath(f.formatter.item_meta.name)[0].Ident[0] = 'other'; }],
  ['symbol', 'static-text host declaration identity mismatch', f => { f.formatter.body.Extern.symbol = 'other'; }],
  ['linked', 'invalid or duplicate foreign host declaration', f => { f.formatter.body.Extern.definition = 'Linked'; }],
  ['unsafe', 'host requires safe nonvariadic Rust signature', f => { f.formatter.signature.is_unsafe = true; }],
  ['abi', 'host requires safe nonvariadic Rust signature', f => { f.setter.signature.abi = 'C'; }],
  ['owned-result', 'unsupported static-text host result', f => { f.formatter.signature.output = f.formatter.signature.inputs[0]; }],
  ['short-lived', staticResult, f => { f.formatter.signature.output.Untagged.Ref[0] = {Body:0}; }],
  ['forged-result', staticResult, f => { f.formatter.signature.output.Untagged.Ref[1].Untagged.Adt.id = 1234; }],
  ['mutable', 'unsupported static-text host result', f => { f.formatter.signature.output.Untagged.Ref[2] = 'Mut'; }],
  ['shared-binder','static-text parameter requires its own shared Str binder', f => { f.setter.signature.inputs[1].Untagged.Ref[0].Var.Free = 0; }],
  ['mut-arg','host parameter of set_element_text: unsupported host payload type', f => { f.setter.signature.inputs[0].Untagged.Ref[2] = 'Mut'; }],
  ['callee','host call requires exact readonly region instantiation', f => { f.format.call.func.Regular.kind.Fun = f.setter.def_id; }],
  ['foreign-text','static-text place requires canonical shared Str', f => { f.format.dest.ty.Untagged.Ref[1].Untagged.Adt.id = 1234; }],
  ['stale-borrow','static-text place disagrees with its local', f => { f.set.call.args[1].Move.ty.Untagged.Ref[0].Body = 0; }],
  ['stale-dest','static-text place disagrees with its local', f => { f.format.dest.ty.Untagged.Ref[0].Body = 0; }],
  ['unbound','static-text place region out of scope', f => { f.format.dest.ty.Untagged.Ref[0].Body = f.body.bound_body_regions; }],
  ['instantiation','host call region out of scope', f => { f.set.call.func.Regular.generics.regions[0].Body = f.body.bound_body_regions; }],
  ['unwind','scalar Core refuses call unwind effects', f => { f.format.on_unwind.statements.at(-1).kind = 'UndefinedBehavior'; }],
  ['bad-utf8-length','promoted string UTF-8 byte length metadata mismatch', f => { f.global.value.Untagged.kind.Str = '🌱ount'; }],
]) {
  const copy = structuredClone(source);
  mutate(fixture(copy));
  refuses(label, reason, write(label+'.llbc', copy));
}
console.log(core.stdout.trim(), 'plus Oxc, checked host errors and', rejected, 'exact refusals');
console.log('render JS',sha(join(out,'unit.mjs')), 'declarations',sha(join(out,'unit.d.mts')));
