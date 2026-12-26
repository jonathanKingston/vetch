// Ordinary LLBC public invocations and the independent Core interpreter.
// Run after tools/build.sh so production's Lean-generated helper is available.
import { llbcDecls } from './llbc.mjs';
import assert from 'node:assert/strict';
import {spawnSync} from 'node:child_process';
import {createHash} from 'node:crypto';
import {copyFileSync, existsSync, mkdtempSync, readFileSync, writeFileSync} from 'node:fs';
import {join, resolve} from 'node:path';
import {pathToFileURL} from 'node:url';
import {requireLeanRejection, requireProcessSuccess} from './lean_rejection.mjs';

const [bin, charon, dist, tsc, stage, mode] = process.argv.slice(2);
assert(mode === undefined || mode === '--temporary');
const temporary = mode === '--temporary';
const dir = mkdtempSync(join(stage, 'local-arrays-'));
const path = name => join(dir, name);
function save(name, text) {
    writeFileSync(path(name), text, {flag: 'wx'});
    return path(name);
}
const cli = join(bin, 'llbc-emit-js');
const reference = join(bin, 'llbc-emit-js-legacy-reference');
const run = (cmd, args, input) => spawnSync(cmd, args, {input, encoding: 'utf8', timeout: 60000});
function checked(cmd, args, input) {
    const result = run(cmd, args, input);
    requireProcessSuccess(result, cmd);
    return result.stdout;
}
const sha = file => createHash('sha256').update(readFileSync(file)).digest('hex');
const source = temporary ? 'tools/llbc_temp_arrays.rs' : 'tools/llbc_local_arrays.rs';
assert.equal(sha(source), temporary ? 'd5b2db0efa46dc5e5c76bc48b236fad19cf7e9f7da6273a46a447d040eaa4c57' : '61b396905111e41181de5734234a7bade87d263ff2af02dade3c7f1c480b5247');
copyFileSync(join(dist, 'scalar.mjs'), path('scalar.mjs'));
const limits = [0, 1, 2, 3, 4, 255, 65536, 0x80000000, 0xfffffffe, 0xffffffff];
const cases = temporary ? {
    pair: limits.map(i => [17, 0xffffffff, i]),
    repeat: limits.map(i => [i, 0x80000000]),
    arithmetic: limits.flatMap(i => [[i, 1, 2], [i, 0xffffffff, 0], [i, 1, 0]]),
    offset: limits.map(i => [42, i]),
    sum: limits.flatMap(i => limits.map(j => [i, j])),
} : {
    lookup: limits.map(i => [i]),
    offset: limits.map(i => [i]),
    reverse: limits.map(i => [i]),
    constant: [[]],
    from_argument: limits.map(i => [i, 0xffffffff]),
    from_arguments: limits.map(i => [0, 0x80000000, 0xffffffff, i]),
    choose: limits.flatMap(i => [[i, false], [i, true]]),
    plus: limits.flatMap(i => [[i, 1], [i, 0xffffffff]]),
    sum: limits.flatMap(i => limits.map(j => [i, j])),
    pair: limits.map(i => [i]),
};
const roots = Object.keys(cases);
const bindings = save('bindings.json', '{}\n');
const spec = save('unit.json', JSON.stringify({
    roots, exports: roots.map((name, id) => ({name, function: id})), boundary: 'checked_rust_scalars',
}));
const rows = roots.flatMap((name, id) => cases[name].map(args => ({name, id, args})));
const rust = save('native.rs', [
    '#[path=' + JSON.stringify(resolve(source)) + '] mod fixture;',
    'fn main() {',
    '    std::panic::set_hook(Box::new(|_| {}));',
    ...rows.map(({name, args}) =>
        `    match std::panic::catch_unwind(|| fixture::${name}(${args.join(',')})) {
            Ok(value) => println!("{value}"), Err(_) => println!("panic"),
        }`),
    '}',
].join('\n'));
checked('rustc', ['--edition=2024', '-C', 'overflow-checks=on', rust, '-o', path('native')]);
const expected = checked(path('native'), []).trim().split('\n');
assert.equal(expected.length, rows.length);
const requests = rows.map(({id, args}) => [id, ...args].join(' ')).join('\n') + '\n';
const outcomes = temporary ? {arithmetic: 'Overflow', sum: 'IndexOutOfBounds'} : {offset: 'Overflow', reverse: 'Underflow', lookup: 'IndexOutOfBounds',
    plus: 'IndexOutOfBounds', pair: 'IndexOutOfBounds'};
const consumers = [];
for (const width of [32, 64]) {
    const input = path(width + '.llbc');
    checked(charon, ['rustc', '--preset=aeneas', '--sysroot=default', '--no-dedup-serialized-ast',
        '--dest-file=' + input, '--', '--crate-type=lib', '--edition=2024', '-C', 'overflow-checks=on',
        '--out-dir', dir, ...(width === 32 ? ['--target=wasm32-unknown-unknown'] : []), source]);
    const document = JSON.parse(readFileSync(input)).translated;
    assert.equal(document.target_information[0].value.target_pointer_size, width / 8);
    const legacy = path('old' + width + '.mjs');
    checked(reference, [input, legacy, bindings]);
    // Independently built 3769bd9cf01e5d05ab036a0cef144ded7c1ea92b on both inputs.
    assert.equal(sha(legacy), temporary ? '88b51526d976eb58edeafd7020633e7365e63b10be078c52afa6457adbf071cb' : '71f824abf30865159e3cc49efda0316ba4b6865830baac9f46a88c99fc84d0ce');
    assert.equal(sha(path('old' + width + '.d.mts')), temporary ? 'f6dba25aabefd3b46aa276338df85a75087fb93ace65798284c18649d988b724' : '4cf2c92d9f201a47a659179bf4311966c8e564dcde96421033ccab28338d8b14');
    const production = path('production' + width + '.mjs');
    checked(cli, [input, production, bindings]);
    const output = path('shared' + width + '.mjs');
    for (const prefix of ['shared', 'repeat']) {
        checked(cli, ['--shared', input, path(prefix + width + '.mjs'), bindings, '--canonical-output']);
    }
    for (const suffix of ['.mjs', '.d.mts']) {
        const canonical = readFileSync(path('shared' + width + suffix));
        for (const prefix of ['production', 'repeat']) {
            assert.deepEqual(readFileSync(path(prefix + width + suffix)), canonical);
        }
    }
    const check = join(bin, 'scalar-unit-check');
    const args = ['llbc', input, spec];
    assert.deepEqual(checked(check, args, requests).trim().split('\n'), expected);
    const detail = checked(check, ['--trap-kind', ...args], requests).trim().split('\n');
    assert.equal(detail.length, rows.length);
    for (const [name, kind] of Object.entries(outcomes)) {
        const index = rows.findIndex(row => row.name === name && row.args[0] === 0xffffffff);
        assert.equal(detail[index], 'trap:' + kind, name);
    }
    if (temporary) {
        // Array construction precedes even a failing index calculation.
        const trap = (args, kind) => {
            const idx = rows.findIndex(row => row.name === 'arithmetic' &&
                row.args.every((a, i) => a === args[i]));
            assert.equal(detail[idx], 'trap:' + kind);
        };
        trap([0xffffffff, 0xffffffff, 0], 'Overflow');
        trap([0xffffffff, 1, 0], 'Underflow');
        trap([0xffffffff, 1, 2], 'Overflow');
        trap([2, 1, 2], 'IndexOutOfBounds');
    } else {
        assert.equal(detail[rows.findIndex(row => row.name === 'plus' && row.args[0] === 0 &&
            row.args[1] === 0xffffffff)], 'trap:Overflow');
    }
    for (const artifact of [legacy, output, production]) {
        const module = await import(pathToFileURL(artifact));
        assert.deepEqual(Object.keys(module), roots.toSorted());
        rows.forEach(({name, args}, i) => {
            if (expected[i] === 'panic') {
                assert.throws(() => module[name](...args), e => e.constructor === Error && e.message === 'Rust panic');
            } else {
                assert.equal(module[name](...args), Number(expected[i]));
            }
        });
        if (temporary) {
            assert(Object.is(module.pair(-0, 1, -0), -0));
            assert(Object.is(module.repeat(2, -0), -0));
        } else {
            assert(Object.is(module.from_argument(0, -0), -0));
            assert.equal(module.lookup(-0), 3);
        }
        let coerced = 0;
        for (const bad of [-1, 0.5, NaN, Infinity, 2 ** 32, 0n, true, null, undefined, '1',
            {valueOf() { coerced++; return 1; }}]) {
            if (temporary) {
                assert.throws(() => module.pair(bad, 1, 0), RangeError);
                assert.throws(() => module.pair(1, bad, 0), RangeError);
                assert.throws(() => module.pair(1, 2, bad), RangeError);
            } else {
                assert.throws(() => module.choose(bad, false), RangeError);
            }
            assert.throws(() => module.sum(3, bad), RangeError);
        }
        assert.equal(coerced, 0);
        if (!temporary) assert.throws(() => module.choose(3, 0), TypeError);
    }
    consumers.push(`import * as a${width} from './old${width}.mjs';
import * as b${width} from './shared${width}.mjs';
import * as current${width} from './production${width}.mjs';
const production${width}: typeof a${width} = current${width};
const reference${width}: typeof current${width} = a${width};
const before${width}: typeof a${width} = b${width};
const after${width}: typeof b${width} = a${width};`);
}
checked(process.execPath, [tsc, '--strict', '--noEmit', '--module', 'NodeNext', save('consumer.mts', consumers.join('\n'))]);

const bind = 'local array requires a unique immutable checked u32 binding';
const read = 'local array requires a standard immediate shared index and copy';
const closed = 'local array or loan escapes its checked uses';
const mutations = temporary ? [
    ['no-live', bind, ({body}) => { body.splice(1, 1); }],
    ['wrong-extent', bind, ({array}) => { array[0].Array[1].Untagged.kind.Integer.Unsigned[1] = '3'; }],
    ['duplicate-move', bind, ({array}) => { array[1][1] = array[1][0]; }],
    ['moved-argument', bind, ({array}) => { array[1][0].Move.kind.Local = 1; }],
    ['reordered-release', bind, ({steps}) => { steps[7].StorageDead = 5; }],
    ['missing-release', closed, ({body}) => { body.splice(21, 1); }],
    ['early-release', closed, ({body}) => { body.splice(14, 0, ...body.splice(21, 1)); }],
    ['storage-reuse', closed, ({body}) => {
        body.splice(-1, 0, {id: 90002, kind: {StorageLive: 4}});
    }],
    ['second-use', closed, ({body, steps}) => {
        body.splice(20, 0, {id: 90003, kind: steps[14]});
    }],
    ['item-proof', 'temporary array requires the original primitive Copy witness',
        ({steps}) => { steps[3].Assign[1].Use[0].Copy[1].Untagged.kind.TraitImpl.id += 1; }],
    ['wrong-index', read, ({call}) => { call.call.args[1].Copy[0].kind.Local = 1; }],
    ['wrong-method', read, ({call}) => { call.call.func.Regular.kind.Fun += 1; }],
    ['wrong-unwind', read, ({call}) => { call.on_unwind.statements[0].kind = 'UnwindResume'; }],
    ['borrow-mutable', read, ({steps}) => { steps[16].Assign[1].Ref.kind = 'Mut'; }],
    ['other-result', read, ({deref}) => { deref.kind.Projection[0].kind.Local = 9; }],
] : [
    ['absent-live', bind, ({body}) => { body.splice(1, 1); }],
    ['extent', bind, ({array}) => { array[0].Array[1].Untagged.kind.Integer.Unsigned[1] = '2'; }],
    ['literal', bind, ({array}) => { array[1][0].Const.Untagged.kind.Integer.Unsigned[1] = '03'; }],
    ['binding-fake-read', bind, ({steps}) => { steps[3].Borrowck.FakeRead.kind.Local = 1; }],
    ['wrong-index', read, ({call}) => { call.call.args[1].Copy[0].kind.Local = 1; }],
    ['wrong-receiver', read, ({call}) => { call.call.args[0].Move.kind.Local = 2; }],
    ['wrong-identity', read, ({call}) => { call.call.func.Regular.kind.Fun += 1; }],
    ['wrong-proof', read, ({call}) => { call.call.func.Regular.generics.trait_refs[0].skip_binder.Untagged.kind.TraitImpl.id += 1; }],
    ['unwind', read, ({call}) => { call.on_unwind.statements[0].kind = 'UnwindResume'; }],
    ['wrong-deref', read, ({deref}) => { deref.kind.Projection[0].kind.Local = 5; }],
    ['writable', read, ({steps}) => { steps[11].Assign[1].Ref.kind = 'Mut'; }],
    ['duplicate-id', read, ({body}) => { body[1].id = body[0].id; }],
    ['second-use', closed, ({body, deref}) => {
        body.splice(-1, 0, {id: 90001, kind: {Borrowck: {FakeRead: deref}}});
    }],
    ['leaked-receiver', closed, ({body, call}) => {
        body.splice(-1, 0, {id: 90000, kind: {Borrowck: {FakeRead: call.call.args[0].Move}}});
    }],
    ['stale-element', bind, ({doc}) => {
        const row = llbcDecls(doc.translated.fun_decls).find(f => f?.item_meta.name.Untagged.elem?.Ident?.[0] === 'from_argument');
        row.body.Structured.body.statements[5].kind.StorageDead = 2;
    }],
    ['premature-end', closed, ({body}) => {
        body.splice(4, 0, {id: 90000, kind: {StorageDead: 2}});
    }],
];
for (const [label, error, change] of mutations) {
    const doc = JSON.parse(readFileSync(path('64.llbc')));
    const root = llbcDecls(doc.translated.fun_decls).find(f => f?.item_meta.name.Untagged.elem?.Ident?.[0] === (temporary ? 'pair' : 'lookup'));
    const body = root.body.Structured.body.statements;
    const steps = body.map(row => row.kind);
    const at = temporary ? 18 : 13;
    change({doc, body, steps, array: steps[temporary ? 6 : 2].Assign[1].Aggregate, call: steps[at].Call,
        deref: steps[at + 1].Assign[1].Use[0].Copy[0]});
    const input = save(label + '.llbc', JSON.stringify(doc));
    const output = path(label + '.mjs');
    for (const args of [
        ['--shared', input, output, bindings, '--canonical-output'],
        [input, output, bindings],
    ]) {
        const result = run(cli, args);
        const diagnostic = 'LLBC emission failed: ' + error + '\n';
        requireLeanRejection(result, label, diagnostic);
        assert.equal(result.stderr, diagnostic);
        assert.equal(result.stdout, '');
        assert(!existsSync(output) && !existsSync(path(label + '.d.mts')));
    }
}
console.log(temporary ? 'Temporary fixed arrays' : 'Local fixed arrays:', rows.length, 'native/pinned/Core/default CLI/canonical observations per width, exact failure order, strict TS,', mutations.length, 'malformed inputs rejected by both modes');
