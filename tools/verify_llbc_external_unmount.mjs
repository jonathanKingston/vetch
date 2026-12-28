// This stage verifies an opt-in root and its existing checked host. It leaves
// whole-app browser parity and the default emitter to their regular gate.
import { llbcDecls } from './llbc.mjs';
import assert from 'node:assert/strict';
import {spawnSync} from 'node:child_process';
import {copyFileSync, existsSync, mkdtempSync, readFileSync, writeFileSync} from 'node:fs';
import {join} from 'node:path';
import {pathToFileURL} from 'node:url';
import {requireLeanRejection, requireProcessSuccess} from './lean_rejection.mjs';

const [emitter, stage, native, actual, bindings, checkedHost, tsc] = process.argv.slice(2);
assert(tsc, 'expected EMITTER STAGE NATIVE ACTUAL.llbc DOM_BINDINGS CHECKED_HOST TSC');
const out = mkdtempSync(join(stage, 'external-unmount-'));
const artifact = name => join(out, name);
const imported = name => import(pathToFileURL(artifact(name)));
const processOptions = {encoding: 'utf8', timeout: 30000};
const manifest = root => {
    const file = artifact(root + '.json');
    writeFileSync(file, JSON.stringify({
        roots: [root],
        exports: [{name: root, function: 0}],
        boundary: 'checked_rust_scalars',
    }));
    return file;
};
const host = artifact('host.json');
writeFileSync(host, JSON.stringify({
    imports: {dispose_value: ['./fixture.mjs', 'dispose_value']},
    host_signatures: {dispose_value: [['u32'], 'unit']},
}));
writeFileSync(artifact('fixture.mjs'), `
export const observed = [];
export let failure;
export const failWith = error => failure = error;
export function dispose_value(value) {
    if (!(Number.isInteger(value) && value >= 0 && value <= 0xffffffff)) {
        throw new TypeError('expected u32');
    }
    observed.push(value);
    if (failure) throw failure;
}
`);

function emit(name, input, config, table, external = true) {
    const flags = ['--host-bindings', table, '--wire-views'];
    if (external) flags.push('--external-views');
    return spawnSync(emitter, ['llbc', input, config, artifact(name + '.mjs'), ...flags], processOptions);
}

function refuse(name, input, config, table, diagnostic, external = true) {
    const result = emit(name, input, config, table, external);
    requireLeanRejection(result, name, 'scalar unit refused: ' + diagnostic);
    assert.equal(result.stdout, '');
    assert(!existsSync(artifact(name + '.mjs')) && !existsSync(artifact(name + '.d.mts')));
}

function sameBytes(a, b) {
    for (const ext of ['.mjs', '.d.mts']) {
        assert.deepEqual(readFileSync(artifact(a + ext)), readFileSync(artifact(b + ext)));
    }
}

const config = manifest('drain');
const oracle = spawnSync(native, [], processOptions);
requireProcessSuccess(oracle, 'native scoped removal');
const nativeCalls = JSON.parse(oracle.stdout);
for (const profile of ['host', 'wasm32']) {
    const input = join(stage, profile + '.llbc');
    requireProcessSuccess(emit(profile, input, config, host), profile + ' scoped removal');
    refuse(profile + '-custom', join(stage, profile + '-custom-drop.llbc'), config, host,
        'external removal refuses a retained element destructor');

    const {drain} = await imported(profile + '.mjs');
    const fixture = await imported('fixture.mjs');
    const entry = value => ({selected: true, value});
    const bucket = values => ({label: 81, entries: values.map(entry), alternate: [entry(11)]});
    const normal = bucket([0, 7, 0xffffffff]), original = normal.entries;
    assert.equal(drain(normal), undefined);
    assert.equal(drain(normal), undefined);
    assert.equal(normal.entries, original);
    assert.deepEqual(original, []);
    assert.deepEqual(normal.alternate, [entry(11)]);
    assert.equal(normal.label, 81);

    const marker = new RangeError('late host failure');
    fixture.failWith(marker);
    const failing = bucket([12, 13]);
    assert.throws(() => drain(failing), error => error === marker);
    assert.deepEqual(failing.entries, [entry(13)]);
    assert.deepEqual(failing.alternate, [entry(11)]);
    assert.deepEqual(fixture.observed.splice(0), nativeCalls);
    fixture.failWith(undefined);
}
sameBytes('host', 'wasm32');

const unmount = manifest('unmount');
requireProcessSuccess(emit('actual', actual, unmount, bindings), 'unchanged TodoMVC unmount');
requireProcessSuccess(emit('repeat', actual, unmount, bindings), 'repeat unchanged TodoMVC unmount');
sameBytes('actual', 'repeat');
refuse('old-mode', actual, unmount, bindings, 'storage plan refuses public or returned references', false);
const forgedEvent = JSON.parse(readFileSync(actual, 'utf8'));
const eventRoot = llbcDecls(forgedEvent.translated.fun_decls).find(declaration =>
    declaration?.item_meta.name.Untagged.elem?.Ident?.[0] === 'on_event');
const finishArgument = eventRoot.body.Structured.body.statements[16].kind.Switch.branches[4]
    .statements[6].kind.Call.call.args[2].Const.Untagged;
assert.equal(finishArgument.ty.Untagged.Scalar, 'Bool');
finishArgument.ty.Untagged.Scalar = {Integer: {Unsigned: 'U32'}};
const forgedEventInput = artifact('forged-event.llbc');
writeFileSync(forgedEventInput, JSON.stringify(forgedEvent));
refuse('forged-on-event', forgedEventInput, manifest('on_event'), bindings,
    'direct event arm requires its original scoped App and Event arguments');

writeFileSync(artifact('types.mts'), `
import {unmount} from './actual.mjs';
const app: Parameters<typeof unmount>[0] = {
    model: {tasks: [], next_id: 0, filter: 0},
    editing: null,
    listeners: [{raw: 7}],
};
app.listeners.push({raw: 8});
app.editing = {value: 1};
const result: void = unmount(app);
void result;
// @ts-expect-error The listener field is an exact checked scalar.
app.listeners.push({raw: '8'});
// @ts-expect-error External structural receiver is required.
unmount(1);
`);
requireProcessSuccess(spawnSync(process.execPath, [tsc, '--strict', '--noEmit',
    '--target', 'es2024', '--module', 'NodeNext', artifact('types.mts')], processOptions),
'emitted external root declarations');

copyFileSync(checkedHost, artifact('dom-checked.mjs'));
const {unmount: drainActual} = await imported('actual.mjs');
const {start, dom_listen} = await imported('dom-checked.mjs');
globalThis.window = new EventTarget();
const originalFailure = new TypeError('removed listener raw getter');
const trace = [];
let state, failures = 0, events = 0;
const stop = start(
    () => {
        const id = dom_listen(0, 'tracked-listener', 99);
        const secondId = dom_listen(0, 'tracked-listener', 99);
        const listeners = [];
        const removed = {get raw() {
            const present = listeners.includes(removed);
            trace.push(present);
            if (!present) throw originalFailure;
            return id;
        }};
        listeners.push(removed, {raw: secondId});
        state = {model: {tasks: [], next_id: 1, filter: 0}, editing: null, listeners};
        return state;
    },
    () => { events++; },
    state => { failures++; return drainActual(state); },
);
const originalListeners = state.listeners;
window.dispatchEvent(new Event('tracked-listener'));
assert.equal(events, 2);
assert.throws(stop, error => error === originalFailure);
assert.deepEqual(trace, [true, true, true, false]);
assert.equal(state.listeners, originalListeners);
assert.equal(originalListeners.length, 1);
stop();
window.dispatchEvent(new Event('tracked-listener'));
assert.equal(events, 2);
assert.equal(failures, 1);
