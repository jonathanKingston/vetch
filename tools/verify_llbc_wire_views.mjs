import { llbcDecls } from './llbc.mjs';
import assert from 'node:assert/strict';
import {spawnSync} from 'node:child_process';
import {existsSync, mkdtempSync, readFileSync, writeFileSync} from 'node:fs';
import {join} from 'node:path';
import {pathToFileURL} from 'node:url';
import {requireLeanRejection, requireProcessSuccess} from './lean_rejection.mjs';

const [emitter, reference, source, native, stage, route = 'inline'] = process.argv.slice(2);
assert(['inline', 'call'].includes(route));
const root = route === 'call' ? 'read_version_called' : 'read_version';
assert(stage, 'expected EMITTER CORE-REFERENCE INPUT.llbc NATIVE STAGE');
const out = mkdtempSync(join(stage, 'llbc-wire-'));
const manifest = join(out, 'unit.json');
const host = join(out, 'fixture-host.mjs');
const bindings = join(out, 'bindings.json');
writeFileSync(manifest, JSON.stringify({
    roots: [root],
    exports: [{name: root, function: 0}],
    boundary: 'checked_rust_scalars',
}));
const table = {
    imports: {open_saved: ['./fixture-host.mjs', 'open_saved']},
    host_signatures: {open_saved: [['text'], '?{version:u32,enabled:bool}']},
};
writeFileSync(bindings, JSON.stringify(table));
// Test-only checked host stand-in. The browser's real unchanged host module
// has independent producer/target controls in wire_target_checks.mjs.
writeFileSync(host, `let fixture;
export function install(value) { fixture = value; }
export function open_saved(key) {
    if (key !== 'wire-demo') throw new Error('unexpected fixture key');
    return fixture;
}
`);

const run = (command, args) => spawnSync(command, args, {encoding: 'utf8', timeout: 30000});
const emit = (input, output, authorization = bindings, views = true) => run(emitter, [
    'llbc', input, manifest, output, '--host-bindings', authorization, ...(views ? ['--wire-views'] : []),
]);
const output = join(out, 'unit.mjs');
const generated = emit(source, output);
requireProcessSuccess(generated, 'source wire fixture emission');
assert.equal(generated.stderr, '');
assert.equal(generated.stdout, '');
assert.equal(readFileSync(join(out, 'unit.d.mts'), 'utf8'),
    `type $Record0 = { "version": number; "enabled": boolean };\nexport function ${root}(): number;\n`);
const {[root]: read_version} = await import(pathToFileURL(output));
const {install} = await import(pathToFileURL(host));
const plain = [
    ['none', null, 23],
    ['disabled', {value: {enabled: false, version: 12}}, 0],
    ['enabled', {value: {enabled: true, version: 0xffffffff}}, 0xffffffff],
];
for (const [name, input, result] of plain) {
    install(input);
    assert.equal(read_version(), result);
    for (const [label, child] of [
        ['native', run(native, [name, route])],
        ['Core', run(reference, [source, manifest, bindings, name])],
    ]) {
        requireProcessSuccess(child, `${label} ${name}`);
        assert.equal(child.stdout, `${result}\n`);
        assert.equal(child.stderr, '');
    }
}

const trace = [];
const payload = {
    get enabled() { trace.push('enabled'); current = {version: 99, enabled: true}; return true; },
    get version() { trace.push('version'); return 9; },
};
let current = payload;
install({get value() { trace.push('value'); return current; }});
assert.equal(read_version(), 9);
assert.deepEqual(trace, ['value', 'enabled', 'version']);
const untouched = new Error('disabled path must skip version');
install({value: {enabled: false, get version() { throw untouched; }}});
assert.equal(read_version(), 0);
for (const cause of [new TypeError('getter'), new RangeError('getter')]) {
    install({value: {get enabled() { throw cause; }, get version() { throw untouched; }}});
    assert.throws(read_version, error => error === cause);
}

const original = JSON.parse(readFileSync(source, 'utf8'));
const caseView = doc => {
    const declaration = name => llbcDecls(doc.translated.fun_decls).find(f => f?.item_meta.name.Untagged.elem.Ident?.[0] === name);
    const decl = declaration(root);
    const choice = decl.body.Structured.body.statements.find(s => s.kind.Switch).kind.Switch;
    const statements = choice.branches.find(block => block.statements.some(s => s.kind.Assign?.[1]?.Ref)).statements;
    const borrows = statements.filter(s => s.kind.Assign?.[1]?.Ref).map(s => s.kind.Assign);
    const moved = statements.find(s => s.kind.Assign?.[1]?.Use).kind.Assign[1].Use[0].Move;
    const callee = route === 'call' ? declaration('selected') : null;
    const call = callee ? statements.find(s => s.kind.Call).kind.Call : null;
    const observations = callee ? callee.body.Structured.body.statements : statements;
    const checked = observations.find(s => s.kind.Assign?.[1]?.Use?.[0]?.Copy).kind.Assign;
    assert.equal(borrows.length, 2);
    const ownerMove = statements.find(s => s.kind.Assign?.[1]?.Use);
    const owner = ownerMove.kind.Assign[0].kind.Local;
    return {borrows, moved, checked, statements, owner, callee, call};
};
const controls = [
    ['mutable-borrow', 'checked wire records require a shared borrow', ({borrows}) => {
        borrows[0][1].Ref.kind = 'Mut';
    }],
    ['bad-metadata', 'borrow requires explicit unit pointer metadata', ({borrows}) => {
        delete borrows[0][1].Ref.ptr_metadata;
    }],
    ['forged-region', 'wire record borrow region out of scope', ({borrows}) => {
        borrows[0][0].ty.Untagged.Ref[0].Body = 1000000;
    }],
    ['fake-global', 'wire borrow requires a local or same-record shared reborrow', ({borrows}) => {
        borrows[0][1].Ref.place.kind = {Global: {
            id: 1000000, generics: {regions: [], types: [], const_generics: [], trait_refs: []},
        }};
    }],
    ['forged-payload', 'wire owner requires the checked Some payload move', ({moved}) => {
        moved.kind.Projection[1].Field[0] = 0;
    }],
    ['dead-owner-observation', 'wire use requires a live owner or shared loan',
        ({statements, owner, checked, call}) => {
            const dead = statements.findIndex(s => s.kind.StorageDead === owner);
            const observe = statements.findIndex(s => call ? s.kind.Call === call : s.kind.Assign === checked);
            assert(dead > observe);
            statements.splice(observe, 0, statements.splice(dead, 1)[0]);
        }],
    ['dead-owner-reborrow', 'wire use requires a live owner or shared loan',
        ({statements, owner, borrows}) => {
            const dead = statements.findIndex(s => s.kind.StorageDead === owner);
            const reborrow = statements.findIndex(s => s.kind.Assign === borrows[1]);
            assert(dead > reborrow);
            statements.splice(reborrow, 0, statements.splice(dead, 1)[0]);
        }],
    ['storage-live-does-not-revive-loan', 'wire use requires a live owner or shared loan',
        ({statements, owner, checked, call}) => {
            const observe = statements.findIndex(s => call ? s.kind.Call === call : s.kind.Assign === checked);
            statements.splice(observe, 0, {kind: {StorageDead: owner}}, {kind: {StorageLive: owner}});
        }],
    ['wire-write', 'writes through checked wire records are refused', ({checked}) => {
        checked[0] = structuredClone(checked[1].Use[0].Copy[0]);
    }],
];
if (route === 'call') {
    controls.push(
        ['forged-call-region', 'wire call requires exact readonly body region instantiation', ({call}) => {
            call.call.func.Regular.generics.regions[0].Body = 1000000;
        }],
        ['forged-callee-abi', 'wire callee requires one readonly late-bound region and an owned result', ({callee}) => {
            callee.signature.abi = 'C';
        }],
        ['owned-instead-of-loan', 'wire call needs a matching shared local loan', ({call}) => {
            const operand = call.call.args[0].Move;
            operand.ty = structuredClone(operand.ty.Untagged.Ref[1]);
        }],
        ['dead-loan-on-fallthrough', 'wire use requires a live owner or shared loan', ({callee}) => {
            const body = callee.body.Structured.body.statements;
            const branch = body.find(s => s.kind.Switch).kind.Switch.branches
                .find(arm => arm.statements.at(-1)?.kind === 'Return');
            assert.equal(branch.statements.pop().kind, 'Return');
        }],
        ['added-unwind-effect', 'scalar Core refuses call unwind effects', ({call}) => {
            call.on_unwind.statements.unshift({kind: 'UndefinedBehavior'});
        }],
    );
}
function refusal(label, result, absent, reason) {
    const expected = 'scalar unit refused: ' + reason;
    requireLeanRejection(result, label, expected);
    assert.equal(result.stdout, '');
    assert.equal(result.stderr.trimEnd(), expected);
    assert(!existsSync(absent) && !existsSync(absent.replace(/\.mjs$/, '.d.mts')));
}
for (const [name, reason, change] of controls) {
    const input = join(out, name + '.llbc');
    const copy = structuredClone(original);
    change(caseView(copy));
    assert.notDeepEqual(copy, original);
    writeFileSync(input, JSON.stringify(copy));
    const absent = join(out, name + '.mjs');
    refusal(name, emit(input, absent), absent, reason);
}
const altered = join(out, 'forged-bindings.json');
const forged = structuredClone(table);
forged.host_signatures.open_saved[1] = '?{version:bool,enabled:bool}';
writeFileSync(altered, JSON.stringify(forged));
const unavailable = join(out, 'forged-bindings.mjs');
refusal('changed authorization', emit(source, unavailable, altered), unavailable,
    'host schema disagrees with authorized capability: open_saved');
const noViews = join(out, 'no-wire-authorization.mjs');
refusal('wire mode absent', emit(source, noViews, bindings, false), noViews,
    'storage plan requires u32/bool/unit or flat records');
console.log(`LLBC wire views (${route}): ${plain.length} native/Core/Oxc cases, exact dynamic read order and exceptions, ${controls.length+2} source refusals`);
