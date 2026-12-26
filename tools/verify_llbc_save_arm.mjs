import { llbcDecls } from './llbc.mjs';
import assert from 'node:assert/strict';
import {spawnSync} from 'node:child_process';
import {existsSync, mkdtempSync, readFileSync, writeFileSync} from 'node:fs';
import {join} from 'node:path';
import {pathToFileURL} from 'node:url';
import {requireLeanRejection, requireProcessSuccess} from './lean_rejection.mjs';

const [emitter, source, native, stage] = process.argv.slice(2);
assert(stage, 'expected EMITTER INPUT.llbc NATIVE STAGE');
const out = mkdtempSync(join(stage, 'llbc-save-arm-'));
const manifest = join(out, 'manifest.json');
const bindings = join(out, 'bindings.json');
const host = join(out, 'fixture-host.mjs');
writeFileSync(manifest, JSON.stringify({
    roots: ['save_readonly_if'],
    exports: [{name: 'save_readonly_if', function: 0}],
    boundary: 'checked_rust_scalars',
}));
writeFileSync(bindings, JSON.stringify({
    imports: {
        open_saved: ['./fixture-host.mjs', 'open_saved'],
        persist: ['./fixture-host.mjs', 'persist'],
    },
    host_signatures: {
        open_saved: [['text'], '?{value:u32}'],
        persist: [['text', '{version:u32,next_id:u32,tasks:[{id:u32,completed:bool,title:text}]}'], 'unit'],
    },
}));
writeFileSync(host, [
    'let active;',
    'export function install(callback) { active = callback; }',
    'export function open_saved(key) { return active.open(key); }',
    'export function persist(key, record) { return active.persist(key, record); }',
].join('\n'));

function emit(name, input = source) {
    return spawnSync(emitter, ['llbc', input, manifest, join(out, name + '.mjs'),
        '--host-bindings', bindings, '--wire-views'], {encoding: 'utf8', timeout: 30000});
}
requireProcessSuccess(emit('save'), 'extract-to-Oxc save arm');
requireProcessSuccess(emit('repeat'), 'repeat extract-to-Oxc save arm');
for (const ext of ['.mjs', '.d.mts']) {
    assert.deepEqual(readFileSync(join(out, 'save' + ext)), readFileSync(join(out, 'repeat' + ext)));
}
assert(readFileSync(join(out, 'save.d.mts'), 'utf8')
    .endsWith('export function save_readonly_if(p0: number): number;\n'));
const {save_readonly_if: save} = await import(pathToFileURL(join(out, 'save.mjs')));
const {install} = await import(pathToFileURL(host));
for (const [value, mode, failure] of [
    ['none', 0, false], ['none', 1, false], ['42', 1, false],
    ['42', 0, true], ['42', 1, true], ['4294967295', 1, false],
]) {
    const result = spawnSync(native, [value, String(mode), failure ? 'fail' : 'none'], {encoding: 'utf8'});
    requireProcessSuccess(result, 'native save arm');
    const [expected, order] = result.stdout.trim().split('\n');
    const trace = [];
    const original = new Error('persistence');
    install({
        open(key) {
            assert.equal(key, 'read-count');
            trace.push('open');
            return value === 'none' ? null : {value: {value: Number(value)}};
        },
        persist(key, record) {
            assert.equal(key, 'fixture');
            assert.deepEqual(record, {version: 1, next_id: value === 'none' ? 92 : Number(value), tasks: []});
            trace.push('write:' + record.next_id);
            record.next_id = 0;
            record.tasks.push({id: 1, completed: true, title: 'host'});
            if (failure) throw original;
        },
    });
    if (expected === 'failure') assert.throws(() => save(mode), error => error === original);
    else assert.equal(save(mode), Number(expected));
    assert.equal(trace.join(','), order);
}
const changed = JSON.parse(readFileSync(source, 'utf8'));
const fn = llbcDecls(changed.translated.fun_decls).find(entry =>
    entry?.item_meta.name.Untagged.elem?.Ident?.[0] === 'save_or_observe');
const split = fn.body.Structured.body.statements.find(statement => statement.kind.Switch).kind.Switch;
const drop = split.branches.flatMap(arm => arm.statements).find(statement => statement.kind.Drop);
assert(drop);
drop.kind.Drop.fn_ptr.generics.regions[0].Body = 0xffffffff;
const invalid = join(out, 'forged-drop.llbc');
writeFileSync(invalid, JSON.stringify(changed));
requireLeanRejection(emit('forged-drop', invalid), 'forged arm destructor region',
    'wire release requires exact generated drop instantiation');
assert(!existsSync(join(out, 'forged-drop.mjs')) && !existsSync(join(out, 'forged-drop.d.mts')));
console.log('LLBC save arm: six native/Oxc checks, failure identity, exact repeat bytes and one paired refusal');
