import { llbcDecls } from './llbc.mjs';
import assert from 'node:assert/strict';
import {spawnSync} from 'node:child_process';
import {existsSync, mkdtempSync, readFileSync, writeFileSync} from 'node:fs';
import {join} from 'node:path';
import {pathToFileURL} from 'node:url';
import {requireLeanRejection, requireProcessSuccess} from './lean_rejection.mjs';

const [emitter, reference, source, native, stage, root = 'observe_and_update', tsc] = process.argv.slice(2);
assert(['observe_and_update', 'observe_owned', 'observe_release', 'observe_text_helper', 'observe_vec_append', 'observe_snapshot', 'observe_snapshot_vec', 'observe_readonly', 'observe_readonly_host', 'observe_static_host'].includes(root));
const snapshotVector = root === 'observe_snapshot_vec';
const observesAppend = root === 'observe_vec_append' || snapshotVector;
const observesText = root === 'observe_text_helper' || observesAppend;
const original = JSON.parse(readFileSync(source, 'utf8'));
const hasTextHost = llbcDecls(original.translated.fun_decls).some(declaration =>
    declaration?.item_meta.is_extern && declaration.item_meta.name.Untagged.elem?.Ident?.[0] === 'text_word');

const snapshot = root === 'observe_snapshot';
const staticHost = root === 'observe_static_host';
const readonlyHost = root === 'observe_readonly_host' || staticHost;
const readonly = root === 'observe_readonly' || readonlyHost;
if (snapshot || snapshotVector) assert(tsc, 'expected TSC for the owned result control');
assert(stage, 'expected EMITTER CORE-REFERENCE INPUT.llbc NATIVE STAGE');
const out = mkdtempSync(join(stage, 'llbc-mixed-storage-'));
const manifest = join(out, 'unit.json');
const host = join(out, 'fixture-host.mjs');
const bindings = join(out, 'bindings.json');
writeFileSync(manifest, JSON.stringify({
    roots: [root],
    exports: [{name: root, function: 0}],
    boundary: 'checked_rust_scalars',
}));
const targets = {
    imports: {open_saved: ['./fixture-host.mjs', 'open_saved']},
    host_signatures: {open_saved: [['text'], '?{value:u32}']},
};
if (hasTextHost) {
    targets.imports.text_word = ['./fixture-host.mjs', 'text_word'];
    targets.host_signatures.text_word = [['text'], 'u32'];
}
if (llbcDecls(original.translated.fun_decls).some(declaration =>
    declaration?.item_meta.is_extern && declaration.item_meta.name.Untagged.elem?.Ident?.[0] === 'read_host')) {
    targets.imports.read_host = ['./fixture-host.mjs', 'read_host'];
    targets.host_signatures.read_host = [['u32', 'text', 'u32'], 'u32'];
}

writeFileSync(bindings, JSON.stringify(targets));
writeFileSync(host, `let fixture;
export function install(value) { fixture = value; }
export function open_saved(key) {
    if (key !== 'wire-and-storage') throw new Error('unexpected key');
    return fixture();
}
let text;
export function installText(target) { text = target; }
export function text_word(value) { return text(value); }
let leaf;
export function installRead(target) { leaf = target; }
export function read_host(raw, label, argument) { return leaf(raw, label, argument); }
`);
const run = (command, args) => spawnSync(command, args, {encoding: 'utf8', timeout: 30000});
const emit = (input, output) => run(emitter, [
    'llbc', input, manifest, output, '--host-bindings', bindings, '--wire-views',
]);
const output = join(out, 'unit.mjs');
requireProcessSuccess(emit(source, output), 'mixed storage emission');
const declarations = readFileSync(join(out, 'unit.d.mts'), 'utf8');
if (snapshot || snapshotVector) {
    assert.match(declarations, new RegExp('export function ' + root + '\\(p0: number\\): \\$Record[0-9]+;\\n$'));
    const consumer = join(out, 'consumer.mts');
    writeFileSync(consumer, `
import { ${root} as result } from './unit.mjs';
type State = ${snapshot ? '{ cell: { value: number }; stable: number }' : '{ value: { value: number }; bytes: number[] }'};
declare const state: State;
const returned: ReturnType<typeof result> = state;
const expected: State = result(0);
// @ts-expect-error the returned value is a named record, not a number
const scalar: number = result(0);
// @ts-expect-error checked scalar arguments use Number
result(0n);
`);
    requireProcessSuccess(run(process.execPath, [tsc, '--strict', '--noEmit', '--target', 'ES2022',
        '--module', 'NodeNext', consumer]), 'owned result TypeScript consumer');
} else {
    assert(declarations.endsWith(`export function ${root}(p0: number): number;\n`));
}
const {[root]: observe_and_update} = await import(pathToFileURL(output));
const {install, installText, installRead} = await import(pathToFileURL(host));
const cases = [
    ['none', 10, 33],
    ['0', 8, 8],
    ['12', 0, 12],
    ['4294967294', 1, 0xffffffff],
    ['4294967295', 1, 'overflow'],
];
const resultValue = value => snapshot ? {cell: {value}, stable: 5} : snapshotVector ? {value: {value}, bytes: [0]} : value;
for (const [saved, delta, expected] of cases) {
    const trace = [];
    install(() => {
        trace.push('open');
        if (saved === 'none') return null;
        return {value: {get value() { trace.push('value'); return Number(saved); }}};
    });
    installText(value => {
        assert.equal(value, 'suffix-text');
        trace.push('text');
        return 0;
    });
    installRead((raw, label, argument) => {
        assert.equal(raw, saved === 'none' ? 23 : Number(saved));
        assert.equal(label, 'leaf-text');
        assert.equal(argument, expected);
        trace.push('leaf');
        return argument;
    });
    if (expected === 'overflow') assert.throws(() => observe_and_update(delta), /^Error: Rust panic$/);
    else assert.deepEqual(observe_and_update(delta), resultValue(expected));
    const expectedTrace = saved === 'none' ? ['open'] : ['open', 'value'];
    if (observesText && expected !== 'overflow') expectedTrace.push('text');
    if (readonlyHost && expected !== 'overflow') expectedTrace.push('leaf');
    assert.deepEqual(trace, expectedTrace);
    for (const [runner, result] of [
        ['native', run(native, [saved, String(delta), root])],
        ['Core', run(reference, [source, manifest, bindings, saved, String(delta), root])],
    ]) {
        requireProcessSuccess(result, runner);
        assert.equal(result.stderr, '');
        if (expected === 'overflow') assert.equal(result.stdout, 'overflow\n');
        else assert.deepEqual(JSON.parse(result.stdout), resultValue(expected));
    }
}
const failure = new TypeError('selected getter failure');
install(() => ({value: {get value() { throw failure; }}}));
assert.throws(() => observe_and_update(0xffffffff), error => error === failure);
install(() => null);
installRead((raw, label, argument) => argument);
assert.deepEqual(observe_and_update(1), resultValue(24));
if (readonlyHost) {
    const hostError = new URIError('readonly receiver host failure');
    installRead(() => { throw hostError; });
    assert.throws(() => observe_and_update(1), error => error === hostError);
}

if (snapshot) {
    const first = observe_and_update(1);
    assert.deepEqual(Object.keys(first), ['cell', 'stable']);
    assert.deepEqual(Object.keys(first.cell), ['value']);
    assert.equal(Object.getPrototypeOf(first), Object.prototype);
    first.cell.value = 19;
    first.stable = 1;
    assert.deepEqual(observe_and_update(2), {cell: {value: 25}, stable: 5});
}

function inventory(doc) {
    const declaration = llbcDecls(doc.translated.fun_decls).find(f =>
        f?.item_meta.name.Untagged.elem.Ident?.[0] === root);
    const originals = declaration.body.Structured.body.statements;
    const site = originals.find(s => {
        const borrow = s.kind.Assign?.[1]?.Ref;
        return readonly
            ? borrow?.kind === 'Shared' && borrow.place.kind.Local !== undefined
            : borrow?.kind === 'TwoPhaseMut';
    });
    assert(site, 'missing original two-phase receiver');
    const borrow = site.kind.Assign[1].Ref;
    const receiver = borrow.place.kind.Projection?.[0] ?? borrow.place;
    const callee = readonly && llbcDecls(doc.translated.fun_decls).find(f =>
        f?.item_meta.name.Untagged.elem?.Ident?.[0] === (staticHost ? 'observe_static' : readonlyHost ? 'observe' : 'read_shared')).def_id;
    const call = originals.find(s => readonly
        ? s.kind.Call?.call.func.Regular.kind.Fun === callee
        : s.kind.Call?.call.args.some(a => a.Move?.kind.Local === site.kind.Assign[0].kind.Local));
    const choice = originals.find(s => s.kind.Switch);
    const move = originals.find(s => s.kind.Assign?.[0]?.kind.Local === 0
        && s.kind.Assign[1].Use?.[0]?.Move?.kind.Local === receiver.kind.Local);
    const owner = move?.kind.Assign[1].Use[0].Move;
    return {originals, site, borrow, receiver, call, choice, move, owner,
        locals: declaration.body.Structured.locals.locals};
}

// Use the genuine receiver and consuming call to build a checked parent/leaf
// pair. The negative changes only where the parent capability ends.
function extraReborrow({originals, site, borrow, call, move, locals}, retainParent) {
    const parent = structuredClone(site.kind.Assign[0]);
    const leaf = structuredClone(parent);
    const id = Math.max(...locals.map(local => local.index)) + 1;
    leaf.kind.Local = id;
    const declaration = locals.find(local => local.index === parent.kind.Local);
    assert(declaration);
    locals.push({...structuredClone(declaration), index: id});
    const index = originals.indexOf(site);
    const projected = {...structuredClone(borrow.place), kind: {Projection: [parent, 'Deref']}};
    const reborrow = {...structuredClone(borrow), place: projected};
    originals.splice(index, 0, {kind: {StorageLive: id}});
    originals.splice(index + 2, 0, {kind: {Assign: [leaf, {Ref: reborrow}]}});
    borrow.kind = 'Mut';
    const movedLeaf = call.kind.Call.call.args.find(arg => arg.Move?.kind.Local === parent.kind.Local);
    assert(movedLeaf);
    movedLeaf.Move.kind.Local = id;
    originals.splice(originals.indexOf(call) + 1, 0, {kind: {StorageDead: id}});
    if (retainParent) {
        const end = originals.findIndex(statement => statement.kind.StorageDead === parent.kind.Local);
        assert(end > originals.indexOf(call) && end < originals.indexOf(move));
        const [marker] = originals.splice(end, 1);
        originals.splice(originals.indexOf(move) + 1, 0, marker);
    }
}
const controls = [
    ['owner-in-prelude', 'mixed storage requires an owned value from the prelude',
        ({originals, receiver, choice}) => {
            originals.splice(originals.indexOf(choice), 0, {kind: {Borrowck: {FakeRead: receiver}}});
        }],
    ['forged-shared-reservation', root === 'observe_release' ? 'borrow kind/access mismatch' : 'projected storage borrow requires writable access',
        ({borrow}) => { borrow.kind = 'Shared'; }],
    ['kill-owner-during-reservation', 'two-phase borrow died before call',
        ({originals, call, receiver}) => {
            originals.splice(originals.indexOf(call), 0, {kind: {StorageDead: receiver.kind.Local}});
        }],
    ['wrong-call-region', 'storage call region instantiation mismatch',
        ({call}) => { call.kind.Call.call.func.Regular.generics.regions[0].Body = 1000000; }],
];
if (readonly) {
    controls.splice(0, controls.length,
        ['mutate-shared-loan', 'borrow kind/access mismatch', ({borrow}) => {
            borrow.kind = 'Mut';
        }],
        ['end-owner-before-use', 'standalone readonly loan must end at its checked call',
            ({originals, call, receiver}) => {
                originals.splice(originals.indexOf(call), 0, {kind: {StorageDead: receiver.kind.Local}});
            }],
        ['wrong-shared-call-region', 'storage call region instantiation mismatch', ({call}) => {
            call.kind.Call.call.func.Regular.generics.regions[0].Body = 1000000;
        }],
        ['reuse-borrow-after-call', readonlyHost ? 'fake read of uninitialized local' : 'readonly temporary used after its consuming call',
            ({originals, site, call}) => {
                originals.splice(originals.indexOf(call) + 1, 0, {
                    kind: {Borrowck: {FakeRead: site.kind.Assign[0]}},
                });
            }],
    );
}
if (staticHost) {
    controls.push(['retired-static-promoted-input', 'readonly host static text must move a promoted string',
        ({originals, call}) => {
            const local = call.kind.Call.call.args[1].Move.kind.Local;
            originals.splice(originals.indexOf(call), 0, {kind: {StorageLive: local}});
        }]);
}
if (root === 'observe_owned') {
    controls.push(
        ['retired-prelude-owner', 'mixed storage transfer requires a live owned record on each incoming path',
            ({originals, receiver}) => {
                const edge = originals.findIndex(s => s.kind.StorageLive === receiver.kind.Local);
                const carrier = originals.slice(0, edge).reverse().find(s =>
                    s.kind.Assign?.[1]?.Use?.[0]?.Move?.ty?.Untagged?.Adt);
                assert(edge > 0 && carrier);
                const incoming = carrier.kind.Assign[0].kind.Local;
                originals.splice(edge, 0, {kind: {StorageDead: incoming}});
            }],
        ['copied-instead-of-moved', 'storage plan refuses whole-record moves or copies',
            ({originals, receiver}) => {
                const edge = originals.findIndex(s => s.kind.StorageLive === receiver.kind.Local);
                const first = originals.slice(edge).find(s =>
                    s.kind.Assign?.[1]?.Use?.[0]?.Move?.ty?.Untagged?.Adt);
                const use = first.kind.Assign[1].Use;
                use[0] = {Copy: [use[0].Move, null]};
            }],
    );
}
if (root === 'observe_release' || observesAppend) {
    function ownerCleanup({call, receiver}) {
        const block = call.kind.Call.on_unwind.statements;
        const local = receiver.kind.Local;
        const drop = block.find(statement => statement.kind.Drop?.place.kind.Local === local);
        assert(drop, 'missing original owner cleanup');
        return {block, local, drop};
    }
    controls.push(
        ['unwind-renamed-glue', 'wire release requires exact generated drop instantiation', found => {
            ownerCleanup(found).drop.kind.Drop.fn_ptr.kind.Fun = 1000000;
        }],
        ['unwind-owner-storage-dead', 'storage unwind requires one live exclusive or unborrowed owner', found => {
            const {block, local, drop} = ownerCleanup(found);
            block.splice(block.indexOf(drop), 0, {kind: {StorageDead: local}});
        }],
        ['unwind-observable-effect', 'nontrivial unwind effects', found => {
            ownerCleanup(found).block.unshift({kind: 'UndefinedBehavior'});
        }],
    );
}
if (observesText) {
    const describe = docName => llbcDecls(original.translated.fun_decls).find(f =>
        f?.item_meta.name.Untagged.elem?.Ident?.[0] === docName);
    const target = describe(observesAppend ? 'prepare_append' : 'load_word').def_id;
    controls.push(
        ['wrong-text-call-region', 'storage call region instantiation mismatch', ({originals}) => {
            const helper = originals.find(statement =>
                statement.kind.Call?.call.func.Regular.kind.Fun === target);
            helper.kind.Call.call.func.Regular.generics.regions[0].Body = 1000000;
        }],
        ['foreign-text-callee-abi', 'closed text callee requires exact readonly regions and an owned result', (_, copy) => {
            const helper = llbcDecls(copy.translated.fun_decls).find(f => f?.def_id === target);
            helper.signature.abi = 'C';
        }],
        ['escaping-text-result', 'closed text callee requires exact readonly regions and an owned result', (_, copy) => {
            const helper = llbcDecls(copy.translated.fun_decls).find(f => f?.def_id === target);
            helper.signature.output = structuredClone(helper.signature.inputs[0]);
        }],
    );
    const textFailure = new URIError('text observer failure');
    install(() => null);
    installText(() => { throw textFailure; });
    assert.throws(() => observe_and_update(1), error => error === textFailure);
}
const nominal = name => llbcDecls(original.translated.type_decls).find(
    type => type?.item_meta.name.Untagged.elem?.Ident?.[0] === name,
)?.def_id;
const constructor = (statements, id) => statements.find(statement =>
    statement.kind.Assign?.[1]?.Aggregate?.[0]?.Adt?.[0].id === id &&
    statement.kind.Assign[1].Aggregate[0].Adt[1] !== null);
const option = nominal('Option');
if (option !== undefined && constructor(inventory(original).originals, option)) {
    assert.match(declarations, /"editing": null \| \{ value: number \}/);
    controls.push(['wrong-editing-tag', 'storage optional constructor variant or payload mismatch',
        ({originals}) => {
            constructor(originals, option).kind.Assign[1].Aggregate[0].Adt[1] = 1000000;
        }]);
}
const mode = nominal('Mode');
if (mode !== undefined && constructor(inventory(original).originals, mode)) {
    assert.match(declarations, /"mode": 0 \| 7/);
    controls.push(['wrong-mode-tag', 'unknown fieldless enum variant',
        ({originals}) => {
            constructor(originals, mode).kind.Assign[1].Aggregate[0].Adt[1] = 1000000;
        }]);
}
if (snapshot) {
    const terminal = 'owned storage move must end in a terminal return';
    const ready = 'owned storage return requires an initialized matching owner and a fresh return slot';
    controls.push(
        ['false-owner-copy', 'storage plan refuses whole-record moves or copies', ({move, owner}) => {
            move.kind.Assign[1].Use[0] = {Copy: [owner, null]};
        }],
        ['false-move-mode', ready, ({move}) => {
            move.kind.Assign[1].Use[1] = 'No';
        }],
        ['wrong-owner-nominal', 'storage-plan place annotation mismatch', ({owner, borrow}) => {
            owner.ty = structuredClone(borrow.place.ty);
        }],
        ['expired-owner', ready, ({originals, move, owner}) => {
            originals.splice(originals.indexOf(move), 0, {kind: {StorageDead: owner.kind.Local}});
        }],
        ['previously-written-return-slot', ready, ({originals, move, owner}) => {
            const id = owner.kind.Local;
            const begin = originals.findIndex(s => s.kind.StorageLive === id);
            const construct = originals.findIndex(s => s.kind.Assign?.[0]?.kind.Local === id
                && s.kind.Assign[1].Aggregate);
            assert(begin >= 0 && construct > begin && 'StorageDead' in originals[construct + 1].kind);
            // The owner slot remains live. Restarting its lifetime would
            // move the earlier return assignment into the unowned prelude.
            const reconstruct = structuredClone(originals.slice(begin + 1, construct + 2));
            originals.splice(construct + 2, 0, structuredClone(move),
                {kind: {StorageDead: 0}}, {kind: {StorageLive: 0}}, ...reconstruct);
        }],
        ['still-reserved-owner', 'effect during two-phase reservation', ({originals, call, move}) => {
            originals.splice(originals.indexOf(move), 1);
            originals.splice(originals.indexOf(call), 0, move);
        }],
        ['live-reborrow-parent', 'owned storage return requires all loans to have ended',
            inventory => extraReborrow(inventory, true)],
        ['read-moved-owner', terminal, ({originals, move, owner}) => {
            originals.splice(originals.indexOf(move) + 1, 0, {kind: {Borrowck: {FakeRead: owner}}});
        }],
        ['replace-moved-owner', terminal, ({originals, move, owner}) => {
            const constructor = originals.find(s => s.kind.Assign?.[0]?.kind.Local === owner.kind.Local
                && s.kind.Assign[1].Aggregate);
            assert(constructor);
            originals.splice(originals.indexOf(move) + 1, 0, structuredClone(constructor));
        }],
        ['drop-moved-owner', terminal, ({originals, move, owner}) => {
            originals.splice(originals.indexOf(move) + 1, 0, {kind: {Drop: {place: owner}}});
        }],
    );
}
if (snapshotVector) {
    const terminalDrop = ({originals, receiver}) => {
        const returned = originals.findIndex(({kind}) =>
            kind.Assign?.[0]?.kind.Local === 0 && kind.Assign[1]?.Use?.[0]?.Move);
        assert(returned >= 0, 'missing terminal owned move');
        const statement = originals.slice(returned + 1).find(({kind}) =>
            kind.Drop?.place.kind.Local === receiver.kind.Local);
        assert(statement, 'missing generated post-move drop');
        return statement.kind.Drop;
    };
    controls.push(
        ['unknown-terminal-drop', 'moved record requires exact conditional drop glue', inventory => {
            terminalDrop(inventory).fn_ptr.kind.Fun = 1000000;
        }],
        ['forged-terminal-unwind', 'known empty Option requires storage cleanup and resume', inventory => {
            terminalDrop(inventory).on_unwind.statements.unshift({kind: 'UndefinedBehavior'});
        }],
    );
}
for (const [name, diagnostic, mutate] of controls) {
    const copy = structuredClone(original);
    mutate(inventory(copy), copy);
    assert.notDeepEqual(copy, original);
    const input = join(out, name + '.llbc');
    const absent = join(out, name + '.mjs');
    writeFileSync(input, JSON.stringify(copy));
    const result = emit(input, absent);
    const expected = 'scalar unit refused: ' + diagnostic;
    requireLeanRejection(result, name, expected);
    assert.equal(result.stdout, '');
    assert.equal(result.stderr.trimEnd(), expected);
    assert(!existsSync(absent) && !existsSync(absent.replace(/\.mjs$/, '.d.mts')));
}
if (snapshot) {
    const endsBeforeReturn = structuredClone(original);
    extraReborrow(inventory(endsBeforeReturn), false);
    const input = join(out, 'ended-reborrow-parent.llbc');
    const output = join(out, 'ended-reborrow-parent.mjs');
    writeFileSync(input, JSON.stringify(endsBeforeReturn));
    requireProcessSuccess(emit(input, output), 'reborrow parent ends before owned return');
    const {observe_snapshot} = await import(pathToFileURL(output));
    assert.deepEqual(observe_snapshot(3), {cell: {value: 26}, stable: 5});
}
console.log(`LLBC mixed storage: ${cases.length} native/Core/Oxc rows and ${controls.length} exact source refusals`);
