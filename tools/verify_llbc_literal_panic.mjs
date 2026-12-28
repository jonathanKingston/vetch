import { llbcDecls, llbcPath } from './llbc.mjs';
import assert from 'node:assert/strict';
import {spawnSync} from 'node:child_process';
import {existsSync, mkdtempSync, readFileSync, writeFileSync} from 'node:fs';
import {join} from 'node:path';
import {pathToFileURL} from 'node:url';
import {requireLeanRejection, requireProcessSuccess} from './lean_rejection.mjs';

const [emit, check, llbc, native, stage, tsc] = process.argv.slice(2);
assert(tsc, 'expected EMITTER CORE-CHECK INPUT.llbc NATIVE STAGE TSC');
const out = mkdtempSync(join(stage, 'literal-panic-'));
function manifest(label, roots) {
    const file = join(out, label + '.json');
    writeFileSync(file, JSON.stringify({
        roots, exports: roots.map((name, index) => ({name, function: index})),
        boundary: 'checked_rust_scalars',
    }));
    return file;
}
function run(binary, args, input = undefined) {
    return spawnSync(binary, args, {encoding: 'utf8', input, timeout: 30000});
}
const roots = ['check', 'ordered', 'delayed'];
const bindings = manifest('unit', roots);
const output = join(out, 'unit.mjs');
const compiler = run(emit, ['llbc', llbc, bindings, output]);
requireProcessSuccess(compiler, 'literal panic compiler');
assert.equal(compiler.stderr, '');
const module = await import(pathToFileURL(output));
const maximum = 4294967295;
const cases = [
    ['check', true, 0, '0'],
    ['check', true, maximum, String(maximum)],
    ['check', false, 0, 'explicit'],
    ['check', false, maximum, 'explicit'],
    ['ordered', true, maximum - 1, String(maximum)],
    ['ordered', false, 0, 'explicit'],
    ['ordered', false, maximum, 'overflow'],
    ['ordered', true, maximum, 'overflow'],
    ['delayed', true, maximum - 3, String(maximum)],
    ['delayed', false, 0, 'explicit'],
    ['delayed', false, maximum - 2, 'explicit'],
    ['delayed', false, maximum - 1, 'overflow'],
    ['delayed', false, maximum, 'overflow'],
    ['delayed', true, maximum - 2, 'overflow'],
];
const nativeInput = cases.map(row => row.slice(0, 3).join(' ')).join('\n') + '\n';
const coreInput = cases.map(([name, flag, value]) => `${roots.indexOf(name)} ${flag} ${value}`).join('\n') + '\n';
const nativeResult = run(native, [], nativeInput);
const coreResult = run(check, ['llbc', llbc, bindings], coreInput);
requireProcessSuccess(nativeResult, 'literal panic native');
requireProcessSuccess(coreResult, 'literal panic Core');
assert.equal(nativeResult.stderr, '');
assert.equal(coreResult.stderr, '');
assert.deepEqual(nativeResult.stdout.trim().split('\n'), cases.map(row => row[3]));
// The public error token alone cannot expose a reordered addition and panic.
const detail = run(check, ['--trap-kind', 'llbc', llbc, bindings], coreInput);
requireProcessSuccess(detail, 'literal panic Core failure order');
assert.equal(detail.stderr, '');
assert.deepEqual(detail.stdout.trim().split('\n'), cases.map(([, , , kind]) =>
    ({explicit: 'trap:Explicit', overflow: 'trap:Overflow'})[kind] ?? kind));
const boundaryResult = value => value === 'explicit' || value === 'overflow' ? 'panic' : value;
assert.deepEqual(coreResult.stdout.trim().split('\n'), cases.map(row => boundaryResult(row[3])));
for (const [name, flag, value, expect] of cases) {
    if (boundaryResult(expect) === 'panic') {
        assert.throws(() => module[name](flag, value), e => e.constructor === Error && e.message === 'Rust panic');
    } else {
        assert.equal(module[name](flag, value), Number(expect));
    }
}
assert.match(readFileSync(output, 'utf8'), /throw new Error\("Rust panic"\);/);
assert.equal(readFileSync(join(out, 'unit.d.mts'), 'utf8'), [
    'export function check(p0: boolean, p1: number): number;',
    'export function ordered(p0: boolean, p1: number): number;',
    'export function delayed(p0: boolean, p1: number): number;',
    '',
].join('\n'));
const consumer = join(out, 'consumer.mts');
writeFileSync(consumer, `
import {check, ordered} from './unit.mjs';
const before: number = check(true, 0);
const after: number = ordered(true, before);
// @ts-expect-error boolean gates the literal panic
check(1, after);
// @ts-expect-error a checked u32 parameter uses number
ordered(false, 0n);
`);
requireProcessSuccess(run(process.execPath, [tsc, '--strict', '--noEmit', '--target', 'ES2022',
    '--module', 'NodeNext', consumer]), 'literal panic TypeScript declarations');

function inspect(document) {
    const slots = document.translated.fun_decls;
    const functions = llbcDecls(slots);
    const selected = functions.find(f => f?.item_meta.name.Untagged.elem?.Ident?.[0] === 'check');
    const body = selected.body.Structured;
    const branch = body.body.statements.find(s => s.kind.Switch).kind.Switch.branches
        .find(b => b.statements.some(s => s.kind.Panic));
    const constructor = branch.statements.find(s => s.kind.Call).kind.Call;
    const panic = branch.statements.at(-1).kind.Panic;
    const constructorDecl = functions.find(f => f?.def_id === constructor.call.func.Regular.kind.Fun);
    const panicDecl = functions.find(f => f?.def_id === panic.call.func.Regular.kind.Fun);
    const formattingType = llbcDecls(document.translated.type_decls).find(t => t?.def_id === constructor.dest.ty.Untagged.Adt.id);
    return {slots, body, branch, constructor, panic, constructorDecl, panicDecl, formattingType};
}

function refuses(label, diagnostic, input, root = 'check') {
    const file = join(out, label + '.mjs');
    const result = run(emit, ['llbc', input, manifest(label, [root]), file]);
    const expected = `scalar unit refused: ${diagnostic}\n`;
    requireLeanRejection(result, label, expected);
    assert.equal(result.stdout, '');
    assert.equal(result.stderr, expected);
    assert(!existsSync(file) && !existsSync(join(out, label + '.d.mts')));
}

const confirmed = JSON.parse(readFileSync(llbc, 'utf8'));
const regions = 'literal panic requires exactly typed local and call regions';
const cleanup = 'literal panic refuses observable or unclassified unwind effects';
const controls = [
    ['foreign-inherent-owner', 'literal panic requires the exact standard from_str declaration', ({constructorDecl}) => {
        llbcPath(constructorDecl.item_meta.name)[2].Impl.Ty.skip_binder.Untagged.Adt.id = 1000000;
    }],
    ['wrong-formal-region', 'literal panic requires the exact standard from_str declaration', ({constructorDecl}) => {
        constructorDecl.signature.output.Untagged.Adt.generics.regions[0].Var.Free = 1;
    }],
    ['wrong-panic-identity', 'literal panic requires the exact standard PanicFmt declaration', ({panicDecl}) => {
        panicDecl.item_meta.lang_item = null;
    }],
    ['wrong-format-type', 'literal panic requires the exact standard formatting arguments type', ({formattingType}) => {
        formattingType.item_meta.lang_item = null;
    }],
    ['duplicate-panic-identity', 'literal panic requires unique standard formatting declarations', ({slots, panicDecl}) => {
        const duplicate = structuredClone(panicDecl);
        duplicate.def_id = slots.length;
        slots.push({Ok: duplicate});
    }],
    ['wrong-body-region', regions, ({panic, body}) => {
        panic.call.func.Regular.generics.regions[0].Body = body.bound_body_regions;
    }],
    ['unsafe-constructor', regions, ({constructor}) => { constructor.call.safety = 'Unsafe'; }],
    ['different-format-local', 'literal panic temporaries must each have exactly one checked use', ({panic}) => {
        panic.call.args[0].Move.kind.Local = 0;
    }],
    ['alternate-format-local-use', 'literal panic temporaries must each have exactly one checked use', ({body, constructor}) => {
        body.body.statements.splice(0, 0, {kind: {Borrowck: {FakeRead: constructor.dest}}});
    }],
    ['nonterminal-panic', 'literal panic requires one adjacent promoted string constructor and terminal PanicFmt', ({branch}) => {
        branch.statements.push({kind: 'Return'});
    }],
    ['observable-constructor-unwind', cleanup, ({body, constructor}) => {
        const value = body.locals.locals.find(local => local.index === 2);
        constructor.on_unwind.statements.unshift({kind: {Drop: {place: {kind: {Local: value.index}, ty: value.ty}}}});
    }],
    ['observable-panic-unwind', cleanup, ({body, panic}) => {
        const value = body.locals.locals.find(local => local.index === 2);
        panic.on_unwind.statements.unshift({kind: {Drop: {place: {kind: {Local: value.index}, ty: value.ty}}}});
    }],
    ['bad-literal-width', 'promoted string UTF-8 byte length metadata mismatch', ({branch}) => {
        const borrow = branch.statements.find(s => s.kind.Assign?.[1]?.Ref).kind.Assign[1].Ref;
        borrow.ptr_metadata.Const.Untagged.kind.Integer.Unsigned[1] = '0';
    }],
    ['unknown-unwind-local', cleanup, ({panic}) => {
        panic.on_unwind.statements.unshift({kind: {StorageDead: 1000000}});
    }],
];
for (const [name, diagnostic, mutate] of controls) {
    const document = structuredClone(confirmed);
    mutate(inspect(document));
    assert.notDeepEqual(document, confirmed, name);
    const input = join(out, name + '.llbc');
    writeFileSync(input, JSON.stringify(document));
    refuses(name, diagnostic, input);
}
refuses('dynamic-panic', 'scalar Core refuses statement/effect', llbc, 'dyn_format');
console.log(`LLBC literal panic: ${cases.length} native/Core/Oxc rows, strict TypeScript and ${controls.length + 1} exact refusals`);
