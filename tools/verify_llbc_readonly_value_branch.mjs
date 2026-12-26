import { llbcDecls } from './llbc.mjs';
import assert from 'node:assert/strict';
import {spawnSync} from 'node:child_process';
import {existsSync, mkdtempSync, readFileSync, writeFileSync} from 'node:fs';
import {join} from 'node:path';
import {pathToFileURL} from 'node:url';
import {requireLeanRejection, requireProcessSuccess} from './lean_rejection.mjs';

const [emitter, source, native, stage, tsc] = process.argv.slice(2);
assert(tsc, 'expected EMITTER INPUT.llbc NATIVE STAGE TSC');
const out = mkdtempSync(join(stage, 'readonly-value-branch-'));
const artifact = name => join(out, name);
writeFileSync(artifact('manifest.json'), JSON.stringify({
    roots: ['observe'],
    exports: [{name: 'observe', function: 0}],
    boundary: 'checked_rust_scalars',
}));
writeFileSync(artifact('bindings.json'), JSON.stringify({
    imports: {
        open_saved: ['./fixture-host.mjs', 'open_saved'],
        text_word: ['./fixture-host.mjs', 'text_word'],
    },
    host_signatures: {
        open_saved: [['text'], '?{value:u32}'],
        text_word: [['text'], 'u32'],
    },
}));
writeFileSync(artifact('fixture-host.mjs'), [
    'let active;',
    'export function install(callbacks) { active = callbacks; }',
    'export function open_saved(key) { return active.open(key); }',
    'export function text_word(text) { return active.word(text); }',
].join('\n'));

function emit(name, input = source) {
    return spawnSync(emitter, ['llbc', input, artifact('manifest.json'), artifact(name + '.mjs'),
        '--host-bindings', artifact('bindings.json'), '--wire-views'],
    {encoding: 'utf8', timeout: 30000});
}

requireProcessSuccess(emit('observe'), 'extracted value-only branch');
requireProcessSuccess(emit('repeat'), 'repeat extracted value-only branch');
for (const ext of ['.mjs', '.d.mts']) {
    assert.deepEqual(readFileSync(artifact('observe' + ext)), readFileSync(artifact('repeat' + ext)));
}
assert(readFileSync(artifact('observe.d.mts'), 'utf8').endsWith('export function observe(p0: number): number;\n'));

writeFileSync(artifact('consumer.mts'),
    "import {observe} from './observe.mjs';\nconst result: number = observe(1);\nvoid result;\n");
requireProcessSuccess(spawnSync(process.execPath, [tsc, '--strict', '--noEmit',
    '--target', 'es2024', '--module', 'NodeNext', artifact('consumer.mts')],
{encoding: 'utf8', timeout: 30000}), 'emitted readonly-branch declaration');

const {observe} = await import(pathToFileURL(artifact('observe.mjs')));
const {install} = await import(pathToFileURL(artifact('fixture-host.mjs')));
for (const [value, mode, expected] of [
    ['none', 0, 0], ['none', 1, 6], ['0', 1, 6],
    ['4294967294', 1, 6], ['4294967295', 0, 0], ['4294967295', 1, 'overflow'],
]) {
    const result = spawnSync(native, [value, String(mode)], {encoding: 'utf8', timeout: 30000});
    requireProcessSuccess(result, 'native short-circuit and string join');
    const [nativeValue, nativeTrace] = result.stdout.trimEnd().split('\n');
    assert.equal(nativeValue, String(expected));
    const trace = [];
    install({
        open(key) {
            assert.equal(key, 'wire-and-storage');
            trace.push('open');
            return value === 'none' ? null : {value: {value: Number(value)}};
        },
        word(text) {
            trace.push('suffix=' + JSON.stringify(text));
            return text.length;
        },
    });
    if (expected === 'overflow') assert.throws(() => observe(mode), {message: 'Rust panic'});
    else assert.equal(observe(mode), expected);
    assert.equal(trace.join(','), nativeTrace);
}

function withBranchMutation(name, mutate, diagnostic) {
    const graph = JSON.parse(readFileSync(source, 'utf8'));
    const render = llbcDecls(graph.translated.fun_decls).find(decl => decl?.item_meta.name.Untagged.elem?.Ident?.[0] === 'render');
    const statements = render.body.Structured.body.statements;
    const [condition, suffix] = statements.flatMap(statement => statement.kind.Switch ?? []);
    mutate(condition, suffix, statements);
    const input = artifact(name + '.llbc');
    writeFileSync(input, JSON.stringify(graph));
    requireLeanRejection(emit(name, input), name, diagnostic);
    assert(!existsSync(artifact(name + '.mjs')) && !existsSync(artifact(name + '.d.mts')));
}

withBranchMutation('omitted-boolean-result', (condition) => {
    const arm = condition.branches.find(branch => branch.statements.length === 1);
    assert(arm.statements.pop().kind.Assign);
}, 'uninitialized');
withBranchMutation('omitted-text-result', (_, suffix) => {
    const counts = suffix.branches.map(branch => branch.statements.filter(stmt => stmt.kind.Assign).length);
    const arm = suffix.branches[counts.indexOf(1)];
    const index = arm.statements.findIndex(stmt => stmt.kind.Assign);
    assert(arm.statements.splice(index, 1)[0].kind.Assign);
}, 'uninitialized');
withBranchMutation('call-in-value-arm', (condition, _, statements) => {
    const innerCall = statements.find(statement => statement.kind.Call);
    condition.branches[0].statements.push(structuredClone(innerCall));
}, 'storage plan refuses drop/loop or unsupported effect');

withBranchMutation('end-live-loop-value', (_, __, statements) => {
    const loopIndex = statements.findIndex(statement => statement.kind.Loop);
    const loop = statements[loopIndex].kind.Loop;
    const counter = statements[loopIndex - 2].kind.Assign[0].kind.Local;
    assert(Number.isInteger(counter));
    const death = statements.findIndex((statement, index) =>
        index > loopIndex && statement.kind.StorageDead === counter);
    assert(death > loopIndex);
    loop.statements.unshift(statements.splice(death, 1)[0]);
}, 'private storage loop has an unchecked lifetime or effect');

console.log('LLBC readonly value join and loop: six native/Oxc observations, exact repeat bytes and four paired refusals');
