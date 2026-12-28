import { llbcDecls } from './llbc.mjs';
import assert from 'node:assert/strict';
import {spawnSync} from 'node:child_process';
import {existsSync, mkdtempSync, readFileSync, writeFileSync} from 'node:fs';
import {join} from 'node:path';
import {pathToFileURL} from 'node:url';
import {requireLeanRejection, requireProcessSuccess} from './lean_rejection.mjs';

const [emitter, reference, source, native, stage] = process.argv.slice(2);
assert(stage, 'expected EMITTER CORE-REFERENCE INPUT.llbc NATIVE STAGE');
const out = mkdtempSync(join(stage, 'llbc-wire-drop-'));
const manifest = join(out, 'unit.json');
const bindings = join(out, 'bindings.json');
const host = join(out, 'fixture-host.mjs');
writeFileSync(manifest, JSON.stringify({
    roots: ['read_saved'],
    exports: [{name: 'read_saved', function: 0}],
    boundary: 'checked_rust_scalars',
}));
writeFileSync(bindings, JSON.stringify({
    imports: {open_snapshot: ['./fixture-host.mjs', 'open_snapshot']},
    host_signatures: {open_snapshot: [['text'], '?{version:u32,items:[{complete:bool,title:text}]}']},
}));
writeFileSync(host, `let fixture;
export function install(value) { fixture = value; }
export function open_snapshot(key) {
    if (key !== 'wire-demo') throw new Error('unexpected fixture key');
    return fixture;
}`);

const run = (command, args) => spawnSync(command, args, {encoding: 'utf8', timeout: 30000});
const emit = (input, output) => run(emitter, [
    'llbc', input, manifest, output, '--host-bindings', bindings, '--wire-views',
]);
const output = join(out, 'unit.mjs');
const generated = emit(source, output);
requireProcessSuccess(generated, 'checked wire drop emission');
assert.equal(generated.stderr, '');
assert.equal(generated.stdout, '');
assert.equal(readFileSync(join(out, 'unit.d.mts'), 'utf8'),
    'type $Record0 = { "version": number; "items": Array<$Record1> };\n' +
    'type $Record1 = { "complete": boolean; "title": string };\n' +
    'export function read_saved(): number;\n');
const {read_saved} = await import(pathToFileURL(output));
const {install} = await import(pathToFileURL(host));
const rows = [
    ['none', null, 23],
    ['empty', {value: {version: 12, items: []}}, 13],
    ['populated', {value: {version: 9, items: [{complete: true, title: 'task'}]}}, 10],
    ['overflow', {value: {version: 0xffffffff, items: [{complete: false, title: 'task'}]}}, 'overflow'],
];
for (const [label, value, expected] of rows) {
    install(value);
    if (expected === 'overflow') assert.throws(read_saved, /^Error: Rust panic$/);
    else assert.equal(read_saved(), expected);
    for (const [runner, child] of [
        ['native', run(native, [label])],
        ['Core', run(reference, [source, manifest, bindings, label])],
    ]) {
        requireProcessSuccess(child, `${runner} ${label}`);
        assert.equal(child.stdout, `${expected}\n`);
        assert.equal(child.stderr, '');
    }
}

const trace = [];
const cause = new TypeError('selected getter');
install({get value() {
    trace.push('value');
    return {
        get version() { trace.push('version'); throw cause; },
        get items() { throw new Error('cleanup touched array'); },
    };
}});
assert.throws(read_saved, error => error === cause);
assert.deepEqual(trace, ['value', 'version']);

const original = JSON.parse(readFileSync(source, 'utf8'));
function inventory(doc) {
    const declaration = llbcDecls(doc.translated.fun_decls).find(f =>
        f?.item_meta.name.Untagged.elem.Ident?.[0] === 'read_saved');
    const select = declaration.body.Structured.body.statements.find(s => s.kind.Switch).kind.Switch;
    const branch = select.branches.find(block => block.statements.some(s => s.kind.Drop));
    const selected = branch.statements.find(s => s.kind.Call).kind.Call;
    const drop = branch.statements.find(s => s.kind.Drop).kind.Drop;
    const cleanup = selected.on_unwind.statements;
    const glue = llbcDecls(doc.translated.fun_decls).find(f => f?.def_id === drop.fn_ptr.kind.Fun);
    const fields = glue.body.Structured.body.statements;
    const fieldDrop = fields.find(s => s.kind.Drop).kind.Drop;
    return {drop, cleanup, fields, fieldDrop};
}
const controls = [
    ['forged-region', 'wire release requires exact generated drop instantiation', ({drop}) => {
        drop.fn_ptr.generics.regions[0].Body = 1000000;
    }],
    ['forged-kind', 'wire release requires exact generated drop instantiation', ({drop}) => {
        drop.kind = 'Precise';
    }],
    ['wrong-field', 'unexpected generated wire drop body', ({fieldDrop}) => {
        fieldDrop.place.kind.Projection[1].Field[1] = 0;
    }],
    ['added-drop-effect', 'unexpected generated wire drop body', ({fields}) => {
        fields.splice(2, 0, {kind: 'UndefinedBehavior'});
    }],
    ['wrong-allocator', 'conditional Vec drop instantiation mismatch', ({fieldDrop}) => {
        fieldDrop.fn_ptr.generics.types[1].Untagged.Adt.id = 1000000;
    }],
    ['wrong-rethrow', 'known empty Option cleanup termination mismatch', ({cleanup}) => {
        cleanup.find(s => s.kind.Drop).kind.Drop.on_unwind.statements.at(-1).kind = 'UnwindResume';
    }],
    ['reachable-unwind-effect', 'scalar Core refuses call unwind effects', ({cleanup}) => {
        cleanup.unshift({kind: 'UndefinedBehavior'});
    }],
];
for (const [label, reason, mutate] of controls) {
    const variant = structuredClone(original);
    mutate(inventory(variant));
    assert.notDeepEqual(variant, original);
    const input = join(out, label + '.llbc');
    const absent = join(out, label + '.mjs');
    writeFileSync(input, JSON.stringify(variant));
    const result = emit(input, absent);
    const expected = 'scalar unit refused: ' + reason;
    requireLeanRejection(result, label, expected);
    assert.equal(result.stdout, '');
    assert.equal(result.stderr.trimEnd(), expected);
    assert(!existsSync(absent) && !existsSync(absent.replace(/\.mjs$/, '.d.mts')));
}
console.log(`LLBC wire drop: ${rows.length} native/Core/Oxc cases, exact getter failure, ${controls.length} source refusals`);
