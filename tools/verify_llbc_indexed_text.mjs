import { llbcDecls } from './llbc.mjs';
import assert from 'node:assert/strict';
import {spawnSync} from 'node:child_process';
import {existsSync, mkdtempSync, readFileSync, writeFileSync} from 'node:fs';
import {join} from 'node:path';
import {pathToFileURL} from 'node:url';
import {requireLeanRejection, requireProcessSuccess} from './lean_rejection.mjs';

const [emitter, source, native, stage] = process.argv.slice(2);
assert(stage, 'expected EMITTER INPUT.llbc NATIVE STAGE');
const out = mkdtempSync(join(stage, 'llbc-indexed-text-'));
const manifest = join(out, 'unit.json');
const bindings = join(out, 'bindings.json');
const implementation = join(out, 'wire.mjs');
const output = join(out, 'unit.mjs');
writeFileSync(manifest, JSON.stringify({
    roots: ['title_at'],
    exports: [{name: 'title_at', function: 0}],
    boundary: 'checked_rust_scalars',
}));
writeFileSync(bindings, JSON.stringify({
    imports: {open_snapshot: ['./wire.mjs', 'open_snapshot']},
    host_signatures: {open_snapshot: [['text'], '?{tasks:[{id:u32,completed:bool,title:text}]}']},
}));
writeFileSync(implementation, "let open; export const setOpen=fn=>{open=fn}; export const open_snapshot=key=>open(key);");
function emit(input, target) {
    return spawnSync(emitter, ['llbc', input, manifest, target, '--host-bindings', bindings, '--wire-views'],
        {encoding: 'utf8', timeout: 30000});
}
requireProcessSuccess(emit(source, output), 'indexed text emission');
const declarations = readFileSync(join(out, 'unit.d.mts'), 'utf8');
assert.equal(declarations, 'type $Record0 = { "tasks": Array<$Record1> };\n' +
    'type $Record1 = { "id": number; "completed": boolean; "title": string };\n' +
    'export function title_at(p0: number): string;\n');
const repeat = join(out, 'repeat.mjs');
requireProcessSuccess(emit(source, repeat), 'repeat indexed text emission');
assert.deepEqual(readFileSync(output), readFileSync(repeat));
assert.equal(declarations, readFileSync(join(out, 'repeat.d.mts'), 'utf8'));
const {title_at} = await import(pathToFileURL(output));
const {setOpen} = await import(pathToFileURL(implementation));
const entries = [
    [0, true, 'never kept'],
    [1, true, '\u0085\u2003'],
    [2, true, '\u0085😀\0\uFEFF\u2003'],
    [3, false, '  task  '],
];
const captured = ['open', 'value', 'tasks', 'length'];
function fixture(length, actions, fail) {
    return key => {
        assert.equal(key, 'indexed-text');
        actions.push('open');
        if (length < 0) return null;
        const rows = entries.slice(0, length).map(([id, completed, title]) => ({
            get id() { actions.push('id'); return id; },
            get completed() { actions.push('completed'); return completed; },
            get title() { actions.push('title'); if (fail) throw fail; return title; },
        }));
        const tasks = new Proxy(rows, {
            get(target, name, receiver) {
                actions.push(String(name));
                return Reflect.get(target, name, receiver);
            },
        });
        return {get value() {
            actions.push('value');
            return {get tasks() { actions.push('tasks'); return tasks; }};
        }};
    };
}
const cases = [
    [-1, 0xffffffff, 'missing', ['open']],
    [0, 0, null, captured],
    [4, 0, 'blank', [...captured, '0', 'title', 'id']],
    [4, 1, 'blank', [...captured, '1', 'title', 'id']],
    [4, 2, '😀\0\uFEFF', [...captured, '2', 'title', 'id', 'completed']],
    [4, 3, 'active', [...captured, '3', 'title', 'id', 'completed']],
    [4, 4, null, captured],
    [4, 0xffffffff, null, captured],
];
for (const [length, index, expected, trace] of cases) {
    const oracle = spawnSync(native, [String(length), String(index)], {encoding: 'utf8', timeout: 30000});
    requireProcessSuccess(oracle, 'native indexed text');
    assert.equal(oracle.stderr, '');
    assert.equal(oracle.stdout, (expected === null ? 'bounds' : 'ok:' + Buffer.from(expected).toString('hex')) + '\n');
    const actions = [];
    setOpen(fixture(length, actions));
    if (expected === null) assert.throws(() => title_at(index), error => error.message === 'Rust panic');
    else assert.equal(title_at(index), expected);
    assert.deepEqual(actions, trace);
}
const failure = new TypeError('title observation failed');
const actions = [];
setOpen(fixture(4, actions, failure));
assert.throws(() => title_at(2), error => error === failure);
assert.deepEqual(actions, [...captured, '2', 'title']);

const original = JSON.parse(readFileSync(source, 'utf8'));
function selected(doc) {
    const functions = llbcDecls(doc.translated.fun_decls);
    const declarations = new Map(functions.filter(Boolean).map(fun => [fun.def_id, fun]));
    const helper = functions.find(fun => fun?.item_meta.name.Untagged.elem?.Ident?.[0] === 'selected');
    const statements = helper.body.Structured.body.statements;
    const locate = name => statements.findIndex(row => {
        const target = row.kind.Call?.call.func.Regular.kind.Fun;
        return declarations.get(target)?.item_meta.name.Untagged.elem?.Ident?.[0] === name;
    });
    const index = locate('index');
    const asStr = locate('as_str');
    const borrow = statements[asStr - 1].kind.Assign[1].Ref;
    const alias = borrow.place.kind.Projection[0].kind.Projection[0].kind.Local;
    const owner = helper.body.Structured.locals.locals.find(local => local.name === 'snapshot').index;
    assert(index >= 0 && asStr >= 0);
    return {statements, index, asStr, borrow, alias, owner};
}
const outOfScope = 'wire Vec::index requires one immediate shared element observation without escapes';
const controls = [
    ['source-owner-ends', outOfScope, ({statements, asStr, owner}) =>
        statements.splice(asStr + 1, 0, {kind: {StorageDead: owner}})],
    ['selected-element-ends', outOfScope, ({statements, asStr, alias}) =>
        statements.splice(asStr + 1, 0, {kind: {StorageDead: alias}})],
    ['selected-element-escapes', outOfScope, ({statements, asStr, borrow}) =>
        statements.splice(asStr + 1, 0, {kind: {Borrowck: {FakeRead: borrow.place.kind.Projection[0].kind.Projection[0]}}})],
    ['mutable-text-borrow', outOfScope, ({borrow}) => { borrow.kind = 'Mut'; }],
    ['nonsemantic-unwind', 'wire Vec::index refuses unwind effects', ({statements, index}) => {
        statements[index].kind.Call.on_unwind.statements.at(-1).kind = 'UndefinedBehavior';
    }],
];
for (const [label, diagnostic, mutate] of controls) {
    const document = structuredClone(original);
    mutate(selected(document));
    assert.notDeepEqual(document, original);
    const input = join(out, label + '.llbc');
    const absent = join(out, label + '.mjs');
    writeFileSync(input, JSON.stringify(document));
    const result = emit(input, absent);
    const expected = 'scalar unit refused: ' + diagnostic;
    requireLeanRejection(result, label, expected);
    assert.equal(result.stdout, '');
    assert.equal(result.stderr.trimEnd(), expected);
    assert(!existsSync(absent) && !existsSync(absent.replace(/\.mjs$/, '.d.mts')));
}
console.log('LLBC indexed text: ' + cases.length + ' native/Oxc cases, ordered getters and ' +
    controls.length + ' exact source refusals');
