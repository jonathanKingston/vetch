import { llbcDecls } from './llbc.mjs';
import assert from 'node:assert/strict';
import {spawnSync} from 'node:child_process';
import {existsSync, mkdtempSync, readFileSync, writeFileSync} from 'node:fs';
import {join} from 'node:path';
import {pathToFileURL} from 'node:url';
import {requireLeanRejection, requireProcessSuccess} from './lean_rejection.mjs';

const [emitter, reference, source, native, stage] = process.argv.slice(2);
assert(stage, 'expected EMITTER REFERENCE INPUT.llbc NATIVE STAGE');
const out = mkdtempSync(join(stage, 'moved-slots-'));
const manifest = join(out, 'unit.json');
writeFileSync(manifest, JSON.stringify({
    roots: ['select'],
    exports: [{name: 'select', function: 0}],
    boundary: 'checked_rust_scalars',
}));
const run = (command, args, input) => spawnSync(command, args, {encoding: 'utf8', input, timeout: 30000});
const emit = (llbc, output) => run(emitter, ['llbc', llbc, manifest, output]);
const output = join(out, 'unit.mjs');
requireProcessSuccess(emit(source, output), 'moved slots emission');
const {select} = await import(pathToFileURL(output));
const inputs = [
    [false, 0], [true, 0],
    [false, 0xfffffffe], [true, 0xfffffffe],
    [false, 0xffffffff], [true, 0xffffffff],
];
const json = line => line === 'panic' ? line : JSON.parse(line);
const expected = inputs.map(([present, count]) => !present && count === 0xffffffff
    ? 'panic' : {count: count + (present ? 0 : 1), items: []});
for (const [label, outcome] of [
    ['native', run(native, [], inputs.map(([b,n]) => `${Number(b)} ${n}\n`).join(''))],
    ['Core', run(reference, ['llbc', source, manifest], inputs.map(([b,n]) => `0 ${b} ${n}\n`).join(''))],
]) {
    requireProcessSuccess(outcome, label);
    assert.equal(outcome.stderr, '');
    assert.deepEqual(outcome.stdout.trim().split('\n').map(json), expected);
}
for (const [index, input] of inputs.entries()) {
    if (expected[index] === 'panic') {
        assert.throws(() => select(...input), {name: 'Error', message: 'Rust panic'});
    } else {
        assert.deepEqual(select(...input), expected[index]);
    }
}
const first = select(true, 4);
first.items.push(10);
assert.deepEqual(select(true, 4), {count: 4, items: []});
assert.equal(readFileSync(join(out, 'unit.d.mts'), 'utf8'),
    'type $Record0 = { "count": number; "items": Array<number> };\nexport function select(p0: boolean, p1: number): $Record0;\n');

const sourceDoc = JSON.parse(readFileSync(source, 'utf8'));
const controls = [
    ['forged-record-glue', 'moved record requires exact conditional drop glue', ({drop}) => {
        drop.fn_ptr.kind.Fun = 1000000;
    }],
    ['unconditional-record-drop', 'moved record requires exact conditional drop glue', ({drop}) => {
        drop.kind = 'Precise';
    }],
    ['second-move', 'record move requires an initialized source', ({some, transfer}) => {
        some.splice(some.indexOf(transfer)+1, 0, structuredClone(transfer));
    }],
    ['inside-moved-drop-unwind', 'known empty Option requires storage cleanup and resume', ({drop}) => {
        drop.on_unwind.statements.unshift({kind: 'UndefinedBehavior'});
    }],
    ['another-option-drop', 'scalar Core refuses statement/effect', ({original, option}) => {
        original.splice(original.indexOf(option)+1, 0, structuredClone(option));
    }],
];
for (const [name, diagnostic, mutate] of controls) {
    const doc = structuredClone(sourceDoc);
    const declaration = llbcDecls(doc.translated.fun_decls).find(row => row?.item_meta.name.Untagged.elem?.Ident?.[0] === 'select');
    const original = declaration.body.Structured.body.statements;
    const choice = original.find(s => s.kind.Switch).kind.Switch;
    const some = choice.branches.find(arm => arm.statements.some(s => s.kind.Drop)).statements;
    const transfer = some.find(s => s.kind.Assign?.[1]?.Use?.[0]?.Move?.kind?.Local !== undefined);
    const drop = some.find(s => s.kind.Drop).kind.Drop;
    const option = original.filter(s => s.kind.Drop).at(-1);
    mutate({original, some, transfer, drop, option});
    assert.notDeepEqual(doc, sourceDoc);
    const file = join(out, name + '.llbc');
    const absent = join(out, name + '.mjs');
    writeFileSync(file, JSON.stringify(doc));
    const result = emit(file, absent);
    const stderr = 'scalar unit refused: ' + diagnostic;
    requireLeanRejection(result, name, stderr);
    assert.equal(result.stderr.trimEnd(), stderr);
    assert.equal(result.stdout, '');
    assert(!existsSync(absent) && !existsSync(absent.replace(/\.mjs$/, '.d.mts')));
}
console.log(`LLBC moved slots: ${inputs.length} native/Core/Oxc rows, detached Vec result, ${controls.length} source refusals`);
