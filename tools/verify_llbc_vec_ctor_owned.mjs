import { llbcDecls } from './llbc.mjs';
import assert from 'node:assert/strict';
import {spawnSync} from 'node:child_process';
import {existsSync, mkdtempSync, readFileSync, writeFileSync} from 'node:fs';
import {join} from 'node:path';
import {pathToFileURL} from 'node:url';
import {requireLeanRejection, requireProcessSuccess} from './lean_rejection.mjs';

const [emitter, reference, source, native, stage] = process.argv.slice(2);
assert(stage, 'expected EMITTER REFERENCE INPUT.llbc NATIVE STAGE');
const out = mkdtempSync(join(stage, 'llbc-vec-ctor-owned-'));
const manifest = join(out, 'unit.json');
writeFileSync(manifest, JSON.stringify({
    roots: ['make_output'],
    exports: [{name: 'make_output', function: 0}],
    boundary: 'checked_rust_scalars',
}));
const run = (command, args, input) => spawnSync(command, args, {encoding: 'utf8', input, timeout: 30000});
const emit = (input, output) => run(emitter, ['llbc', input, manifest, output]);
const output = join(out, 'unit.mjs');
requireProcessSuccess(emit(source, output), 'owned constructor emission');
const {make_output} = await import(pathToFileURL(output));
const tags = [0, 42, 0xffffffff];
const expected = tags.map(tag => ({numbers: [], owned: {tag, values: []}}));
for (const [runner, result] of [
    ['native', run(native, tags.map(String))],
    ['Core', run(reference, ['llbc', source, manifest], tags.map(tag => `0 ${tag}\n`).join(''))],
]) {
    requireProcessSuccess(result, runner);
    assert.equal(result.stderr, '');
    assert.deepEqual(result.stdout.trim().split('\n').map(line => JSON.parse(line)), expected);
}
assert.deepEqual(tags.map(tag => make_output(tag)), expected);
const first = make_output(0);
assert.notStrictEqual(first.numbers, first.owned.values);
first.numbers.push(37);
first.owned.values.push(41);
assert.deepEqual(make_output(0), expected[0]);
assert.equal(readFileSync(join(out, 'unit.d.mts'), 'utf8'),
    'type $Record0 = { "numbers": Array<number>; "owned": $Record1 };\n' +
    'type $Record1 = { "tag": number; "values": Array<number> };\n' +
    'export function make_output(p0: number): $Record0;\n');

function inventory(doc) {
    const functions = llbcDecls(doc.translated.fun_decls);
    const constructor = functions.find(f => f?.item_meta.diagnostic_item === 'vec_new');
    const entry = functions.find(f => f?.item_meta.name.Untagged.elem?.Ident?.[0] === 'make_output');
    const body = entry.body.Structured.body.statements;
    const invocation = body.find(s => s.kind.Call?.call.func.Regular.kind.Fun === constructor.def_id).kind.Call;
    const generated = invocation.on_unwind.statements.find(s => s.kind.Drop).kind.Drop;
    const aggregate = body.find(s => s.kind.Assign?.[1]?.Aggregate).kind.Assign[1].Aggregate;
    const moved = aggregate[1][1].Move.kind.Local;
    const vacated = body.find(s => s.kind.Drop?.place.kind.Local === moved).kind.Drop;
    return {invocation, generated, aggregate, vacated};
}

const mutations = [
    ['constructor-cleanup-effect', 'scalar Core refuses call unwind effects', ({invocation}) => {
        invocation.on_unwind.statements.unshift({kind: 'UndefinedBehavior'});
    }],
    ['constructor-forged-drop', 'moved record requires exact conditional drop glue', ({generated}) => {
        generated.fn_ptr.kind.Fun = 1000000;
    }],
    ['aggregate-without-move', 'scalar Core refuses statement/effect', ({aggregate}) => {
        const {Move: place} = aggregate[1][1];
        aggregate[1][1] = {Copy: [place, 'Yes']};
    }],
    ['vacated-drop-cleanup-effect', 'known empty Option requires storage cleanup and resume', ({vacated}) => {
        vacated.on_unwind.statements.unshift({kind: 'UndefinedBehavior'});
    }],
];
const original = JSON.parse(readFileSync(source, 'utf8'));
for (const [name, diagnostic, mutate] of mutations) {
    const doc = structuredClone(original);
    mutate(inventory(doc));
    assert.notDeepEqual(doc, original);
    const input = join(out, name + '.llbc');
    const absent = join(out, name + '.mjs');
    writeFileSync(input, JSON.stringify(doc));
    const error = emit(input, absent);
    const expectedError = 'scalar unit refused: ' + diagnostic;
    requireLeanRejection(error, name, expectedError);
    assert.equal(error.stdout, '');
    assert.equal(error.stderr.trimEnd(), expectedError);
    assert(!existsSync(absent) && !existsSync(absent.replace(/\.mjs$/, '.d.mts')));
}
console.log(`LLBC owned Vec::new cleanup: ${tags.length} native/Core/Oxc rows, detached nested vectors and ${mutations.length} source refusals`);
