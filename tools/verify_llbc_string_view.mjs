import { llbcDecls, llbcPath } from './llbc.mjs';
import assert from 'node:assert/strict';
import {spawnSync} from 'node:child_process';
import {existsSync, mkdtempSync, readFileSync, writeFileSync} from 'node:fs';
import {join} from 'node:path';
import {pathToFileURL} from 'node:url';
import {requireLeanRejection, requireProcessSuccess} from './lean_rejection.mjs';

const [emitter, reference, source, native, stage] = process.argv.slice(2);
assert(stage, 'expected EMITTER CORE-REFERENCE INPUT.llbc NATIVE STAGE');
const out = mkdtempSync(join(stage, 'llbc-string-view-'));
const manifest = join(out, 'unit.json');
const host = join(out, 'host.mjs');
const bindings = join(out, 'bindings.json');
writeFileSync(manifest, JSON.stringify({
    roots: ['restore_title'],
    exports: [{name: 'restore_title', function: 0}],
    boundary: 'checked_rust_scalars',
}));
writeFileSync(bindings, JSON.stringify({
    imports: {open_saved: ['./host.mjs', 'open_saved']},
    host_signatures: {open_saved: [['text'], '?{title:text}']},
}));
writeFileSync(host, `let fixture;
export function setFixture(value) { fixture = value; }
export function open_saved(key) {
    if (key !== 'text-view') throw new Error('wrong wire key');
    return fixture();
}`);
const run = (command, args, input = '') => spawnSync(command, args, {
    encoding: 'utf8', input, timeout: 30000,
});
const emit = (input, output, unit = manifest) => run(emitter, [
    'llbc', input, unit, output, '--host-bindings', bindings, '--wire-views',
]);
const output = join(out, 'unit.mjs');
requireProcessSuccess(emit(source, output), 'hosted String view emission');
assert.equal(readFileSync(join(out, 'unit.d.mts'), 'utf8'),
    'type $Record0 = { "title": string };\nexport function restore_title(): string;\n');
const {restore_title} = await import(pathToFileURL(output));
const {setFixture} = await import(pathToFileURL(host));
const cases = [null, '', 'plain text', 'a\0"\né😀', '\u0085\u2003\uFEFF'];
for (const input of cases) {
    const trace = [];
    setFixture(() => {
        trace.push('open');
        if (input === null) return null;
        return {
            get value() {
                trace.push('value');
                return {
                    get title() {
                        trace.push('title');
                        return input;
                    },
                };
            },
        };
    });
    const mode = input === null ? 'absent' : 'present';
    const expected = input ?? 'fallback';
    assert.equal(restore_title(), expected);
    assert.deepEqual(trace, input === null ? ['open'] : ['open', 'value', 'title']);
    for (const [runner, result] of [
        ['native', run(native, [mode], input ?? '')],
        ['Core', run(reference, [source, manifest, bindings, mode], input ?? '')],
    ]) {
        requireProcessSuccess(result, runner);
        assert.equal(result.stderr, '');
        assert.equal(result.stdout, expected);
    }
}
const failure = new TypeError('title observation failed');
let failures = 0;
setFixture(() => ({value: {get title() { failures++; throw failure; }}}));
assert.throws(restore_title, error => error === failure);
assert.equal(failures, 1);
const repeat = join(out, 'repeat.mjs');
requireProcessSuccess(emit(source, repeat), 'repeat String view emission');
for (const ext of ['mjs', 'd.mts']) {
    assert.deepEqual(readFileSync(join(out, 'unit.' + ext)), readFileSync(join(out, 'repeat.' + ext)));
}

const original = JSON.parse(readFileSync(source, 'utf8'));
function parts(document) {
    const functions = llbcDecls(document.translated.fun_decls);
    const declaration = functions.find(f => f?.item_meta.diagnostic_item === 'string_as_str');
    const root = functions.find(f => f?.item_meta.name.Untagged.elem?.Ident?.[0] === 'restore_title');
    const body = root.body.Structured.body.statements;
    const arms = body.find(row => row.kind.Switch).kind.Switch.branches;
    const statements = arms.find(arm => arm.statements.some(row =>
        row.kind.Call?.call.func.Regular.kind.Fun === declaration.def_id)).statements;
    const index = statements.findIndex(row =>
        row.kind.Call?.call.func.Regular.kind.Fun === declaration.def_id);
    const call = statements[index].kind.Call;
    const [dest, borrow] = statements[index - 1].kind.Assign;
    const reborrow = statements.slice(index + 1).find(row => row.kind.Assign?.[1]?.Ref).kind.Assign;
    const consumer = statements.slice(index + 1).find(row => row.kind.Call).kind.Call;
    const owner = borrow.Ref.place.kind.Projection[0].kind.Local;
    return {declaration, statements, index, call, dest, borrow: borrow.Ref, reborrow, consumer, owner};
}

const controls = [
    ['mutable-declaration', 'String::as_str declaration identity or signature mismatch',
        ({declaration}) => { declaration.signature.inputs[0].Untagged.Ref[2] = 'Mut'; }],
    ['wrong-impl', 'String::as_str declaration identity or signature mismatch',
        ({declaration}) => { declaration.src.InherentImpl.self_ty.Untagged.Adt.id = 1000000; }],
    ['wrong-call-region', 'String::as_str region out of scope',
        ({call}) => { call.call.func.Regular.generics.regions[0].Body = 1000000; }],
    ['mutable-receiver', 'String::as_str requires an immutable String borrow',
        ({borrow}) => { borrow.kind = 'Mut'; }],
    ['forged-thin-metadata', 'String::as_str loan requires exact unit pointer metadata',
        ({borrow}) => { borrow.ptr_metadata.Const.Untagged.ty.Untagged.Adt.id = 1000000; }],
    ['receiver-not-adjacent', 'String loan must be immediately consumed by String::as_str',
        ({statements, index, call}) => {
            statements.splice(index, 0, {kind: {StorageLive: call.dest.kind.Local}});
        }],
    ['receiver-escapes', 'String::as_str receiver escapes its adjacent shared loan',
        ({statements, dest}) => {
            statements.splice(statements.length - 1, 0, {kind: {Borrowck: {FakeRead: dest}}});
        }],
    ['retired-owner', 'String view outlives its source owner',
        ({statements, index, owner}) => {
            statements.splice(index + 1, 0, {kind: {StorageDead: owner}});
        }],
    ['retired-view', 'String view use requires its matching live local',
        ({statements, consumer, reborrow}) => {
            const index = statements.findIndex(row => row.kind.Call === consumer);
            statements.splice(index, 0, {kind: {StorageDead: reborrow[0].kind.Local}});
        }],
    ['bad-fat-metadata', 'string reborrow pointer metadata base/type mismatch',
        ({reborrow}) => {
            reborrow[1].Ref.ptr_metadata.Read.kind.Projection[0].kind.Local = 1000000;
        }],
    ['view-escapes', 'String view escapes its local scope',
        ({statements, call}) => {
            statements.splice(statements.length - 1, 0, {kind: {Borrowck: {FakeRead: call.dest}}});
        }],
    ['unproved-unwind', 'scalar Core refuses call unwind effects',
        ({call}) => { call.on_unwind.statements.at(-1).kind = 'UndefinedBehavior'; }],
];
for (const [label, diagnostic, mutate] of controls) {
    const document = structuredClone(original);
    mutate(parts(document));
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
console.log(`LLBC String view: ${cases.length} native/Core/Oxc cases and ${controls.length} exact source refusals`);

// The second pair of roots exercises the pinned readonly methods through the
// same owned wire String borrow. Expected trim values are Rust values.
const trimCases = [
    [null, 'fallback', false],
    ['', '', true],
    ['\u0085\u2003 \u0009', '', true],
    ['\u0085\uFEFF\u0085', '\uFEFF', false],
    [' \u180e\u0085😀\0é\u200B\u2003', '\u180e\u0085😀\0é\u200B', false],
    [' plain\u0085middle \t', 'plain\u0085middle', false],
];
const methodModes = [
    ['trim_saved_title', 'string', 1],
    ['saved_title_is_blank', 'boolean', 2],
    ['select_saved_title', 'string', 3],
];
const manifests = new Map();
for (const [name, type, column] of methodModes) {
    const rootManifest = join(out, name + '.json');
    manifests.set(name, rootManifest);
    writeFileSync(rootManifest, JSON.stringify({
        roots: [name],
        exports: [{name, function: 0}],
        boundary: 'checked_rust_scalars',
    }));
    const target = join(out, name + '.mjs');
    requireProcessSuccess(emit(source, target, rootManifest), name + ' emission');
    assert.equal(readFileSync(join(out, name + '.d.mts'), 'utf8'),
        'type $Record0 = { "title": string };\nexport function ' + name + '(): ' + type + ';\n');
    const emitted = await import(pathToFileURL(target));
    assert.deepEqual(Object.keys(emitted), [name]);
    for (const row of trimCases) {
        const input = row[0];
        const expected = column < 3 ? row[column] : row[2] ? 'blank' : row[1];
        let titles = 0;
        setFixture(() => input === null ? null : {value: {get title() { titles++; return input; }}});
        assert.equal(emitted[name](), expected);
        assert.equal(titles, input === null ? 0 : 1);
        const mode = input === null ? 'absent' : 'present';
        for (const [runner, result] of [
            ['native', run(native, [mode, name], input ?? '')],
            ['Core', run(reference, [source, rootManifest, bindings, mode], input ?? '')],
        ]) {
            requireProcessSuccess(result, runner + ' ' + name);
            assert.equal(result.stderr, '');
            assert.equal(result.stdout, String(expected));
        }
    }
    setFixture(() => ({value: {get title() { throw failure; }}}));
    assert.throws(emitted[name], error => error === failure);
    const repeat = join(out, name + '-repeat.mjs');
    requireProcessSuccess(emit(source, repeat, rootManifest), 'repeat ' + name);
    for (const ext of ['mjs', 'd.mts']) {
        assert.deepEqual(
            readFileSync(join(out, name + '.' + ext)),
            readFileSync(join(out, name + '-repeat.' + ext)),
        );
    }
}

function methodParts(document, rootName, method) {
    const functions = llbcDecls(document.translated.fun_decls);
    const declaration = functions.find(fun => fun?.item_meta.name.Untagged.elem?.Ident?.[0] === method &&
        llbcPath(fun.item_meta.name)[1]?.Ident?.[0] === 'str');
    const bodyName = rootName === 'select_saved_title' ? 'select_title' : rootName;
    const root = functions.find(fun => fun?.item_meta.name.Untagged.elem?.Ident?.[0] === bodyName);
    const matches = row => row.kind.Call?.call.func.Regular.kind.Fun === declaration.def_id;
    function findCall(statements) {
        const index = statements.findIndex(matches);
        if (index >= 0) return {declaration, statements, index, call: statements[index].kind.Call};
        for (const row of statements) {
            for (const branch of row.kind.Switch?.branches ?? []) {
                const result = findCall(branch.statements);
                if (result) return result;
            }
        }
        return null;
    }
    const parts = findCall(root.body.Structured.body.statements);
    assert(parts);
    return parts;
}

function ownerAndArms(statements, index) {
    const loan = statements.slice(0, index).find(row =>
        row.kind.Assign?.[1]?.Ref?.place.kind.Projection?.[1]?.Field);
    let place = loan.kind.Assign[1].Ref.place;
    while (place.kind.Projection) place = place.kind.Projection[0];
    const owner = place.kind.Local;
    assert(Number.isInteger(owner));
    const choice = statements.slice(index + 1).find(row => row.kind.Switch).kind.Switch;
    return {owner, arms: choice.branches};
}

const trim = 'trim_saved_title';
const blank = 'saved_title_is_blank';
const select = 'select_saved_title';
const methodControls = [
    [trim, 'trim', 'fake-trim-intrinsic', 'str::trim declaration identity or signature mismatch',
        ({declaration}) => { declaration.item_meta.diagnostic_item = 'wrong_trim'; }],
    [trim, 'trim', 'wrong-trim-self', 'str::trim declaration identity or signature mismatch',
        ({declaration}) => { declaration.src.InherentImpl.self_ty.Untagged.Adt.id = 1000000; }],
    [trim, 'trim', 'wrong-trim-region', 'str method destination or region escapes its readonly scope',
        ({call}) => { call.call.func.Regular.generics.regions[0].Body = 1000000; }],
    [trim, 'trim', 'trim-copies-receiver', 'str::trim requires one moved shared loan',
        ({call}) => { call.call.args[0] = {Copy: [call.call.args[0].Move, 'Yes']}; }],
    [trim, 'trim', 'trim-unproved-unwind', 'scalar Core refuses call unwind effects',
        ({call}) => { call.on_unwind.statements.at(-1).kind = 'UndefinedBehavior'; }],
    [blank, 'is_empty', 'wrong-empty-variance', 'str::is_empty declaration identity or signature mismatch',
        ({declaration}) => { declaration.generics.regions[0].variance = 'Invariant'; }],
    [blank, 'is_empty', 'nonboolean-empty', 'str::is_empty call instantiation or place mismatch',
        ({call}) => { call.dest.ty = call.call.args[0].Move.ty; }],
    [blank, 'is_empty', 'trim-result-escapes', 'String view escapes its local scope',
        ({statements, index, call}) => {
            const priorTrim = statements.slice(0, index)
                .filter(row => row.kind.Call).at(-1).kind.Call;
            assert.notEqual(priorTrim.call.func.Regular.kind.Fun, call.call.func.Regular.kind.Fun);
            statements.splice(statements.length - 1, 0, {kind: {Borrowck: {FakeRead: priorTrim.dest}}});
        }],
    [select, 'is_empty', 'one-arm-retires-owner', 'String view outlives its source owner',
        ({statements, index}) => {
            const {owner, arms} = ownerAndArms(statements, index);
            arms[0].statements.unshift({kind: {StorageDead: owner}});
        }],
    [select, 'is_empty', 'one-arm-keeps-alias', 'String view escapes a conditional arm',
        ({statements, index}) => {
            const {owner, arms} = ownerAndArms(statements, index);
            const branch = arms.find(arm => arm.statements.some(row =>
                row.kind.Assign?.[1]?.Use?.[0]?.Copy));
            const alias = branch.statements.find(row =>
                row.kind.Assign?.[1]?.Use?.[0]?.Copy).kind.Assign[0].kind.Local;
            const end = branch.statements.findIndex(row => row.kind.StorageDead === alias);
            assert(end >= 0);
            branch.statements.splice(end, 1);
            // Force the malformed arm to reach its join with the alias live.
            branch.statements = branch.statements.filter(row =>
                row.kind !== 'Return' && row.kind.StorageDead !== owner);
        }],
    [select, 'is_empty', 'inconsistent-arm-liveness', 'String view liveness differs across conditional exits',
        ({statements, index}) => {
            const {owner, arms} = ownerAndArms(statements, index);
            const returning = arms.find(arm => arm.statements.some(row => row.kind === 'Return'));
            returning.statements = returning.statements.filter(row =>
                row.kind !== 'Return' && row.kind.StorageDead !== owner);
        }],
    [select, 'is_empty', 'use-after-is-empty-move', 'String view use requires its matching live local',
        ({statements, index, call}) => {
            const {arms} = ownerAndArms(statements, index);
            arms[0].statements.unshift({kind: {Borrowck: {FakeRead: call.call.args[0].Move}}});
        }],
];
for (const [route, method, label, diagnostic, mutate] of methodControls) {
    const document = structuredClone(original);
    mutate(methodParts(document, route, method));
    assert.notDeepEqual(document, original);
    const input = join(out, label + '.llbc');
    const absent = join(out, label + '.mjs');
    writeFileSync(input, JSON.stringify(document));
    const result = emit(input, absent, manifests.get(route));
    const expected = 'scalar unit refused: ' + diagnostic;
    requireLeanRejection(result, label, expected);
    assert.equal(result.stdout, '');
    assert.equal(result.stderr.trimEnd(), expected);
    assert(!existsSync(absent) && !existsSync(absent.replace(/\.mjs$/, '.d.mts')));
}
console.log('LLBC trim and is_empty: ' + trimCases.length + ' native/Core/Oxc cases per method and ' +
    methodControls.length + ' exact source refusals');
