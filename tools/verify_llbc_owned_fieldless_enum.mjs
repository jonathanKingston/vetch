import { llbcDecls, llbcPath } from './llbc.mjs';
import assert from 'node:assert/strict';
import {spawnSync} from 'node:child_process';
import {existsSync, mkdtempSync, readFileSync, writeFileSync} from 'node:fs';
import {join} from 'node:path';
import {pathToFileURL} from 'node:url';
import {requireLeanRejection, requireProcessSuccess} from './lean_rejection.mjs';

const [emit, check, source, native, stage, tsc] = process.argv.slice(2);
assert(tsc, 'expected EMITTER CORE-CHECK INPUT.llbc NATIVE STAGE TSC');
const out = mkdtempSync(join(stage, 'owned-fieldless-'));
function config(label, roots) {
    const path = join(out, label + '.json');
    writeFileSync(path, JSON.stringify({
        roots, exports: roots.map((name, index) => ({name, function: index})),
        boundary: 'checked_rust_scalars',
    }));
    return path;
}
function run(binary, args, input = undefined) {
    return spawnSync(binary, args, {encoding:'utf8', input, timeout:30000});
}
const roots = ['owned_free', 'owned_zero'];
const bindings = config('unit', roots);
const script = join(out, 'unit.mjs');
requireProcessSuccess(run(emit, ['llbc', source, bindings, script]), 'owned enum Oxc');
const result = await import(pathToFileURL(script));
const rust = run(native, ['owned']);
const expected = [4294967295, 8, 0];
requireProcessSuccess(rust, 'owned enum native');
assert.equal(rust.stdout, expected.join(' ') + '\n');
assert.deepEqual([result.owned_free(false), result.owned_free(true), result.owned_zero()], expected);
const reference = run(check, ['llbc', source, bindings], '0 false\n0 true\n1\n');
requireProcessSuccess(reference, 'owned enum Core');
assert.equal(reference.stdout, [4294967295, 8, 0].join('\n') + '\n');
assert.equal(readFileSync(join(out, 'unit.d.mts'), 'utf8'), [
    'export function owned_free(p0: boolean): number;',
    'export function owned_zero(): 0 | 8 | 4294967295;',
    '',
].join('\n'));
const consumer = join(out, 'consumer.mts');
writeFileSync(consumer, `
import {owned_free, owned_zero} from './unit.mjs';
const value: 0 | 8 | 4294967295 = owned_zero();
const moved: number = owned_free(true);
// @ts-expect-error arbitrary numbers cannot replace the finite result tag
const bad: 0 | 8 | 4294967295 = 3;
// @ts-expect-error the selecting parameter is a boolean
owned_free(1);
`);
requireProcessSuccess(run(process.execPath, [tsc, '--strict', '--noEmit', '--target', 'ES2022',
    '--module', 'NodeNext', consumer]), 'owned enum TypeScript');

function refuse(label, reason, input = source, root = 'owned_free') {
    const output = join(out, label + '.mjs');
    const result = run(emit, ['llbc', input, config(label, [root]), output]);
    const diagnostic = `scalar unit refused: ${reason}\n`;
    requireLeanRejection(result, label, diagnostic);
    assert.equal(result.stdout, '');
    assert.equal(result.stderr, diagnostic);
    assert(!existsSync(output) && !existsSync(join(out, label + '.d.mts')));
}
const controlRoot = [
    ['public-enum-parameter', 'UnsupportedSignature', 'consume'],
    ['borrowed-enum', 'scalar Core refuses statement/effect', 'borrowed_owned'],
    ['owned-drop', 'fieldless enum with an explicit Drop implementation is refused', 'refuse_drop'],
];
for (const [label, reason, root] of controlRoot) refuse(label, reason, source, root);

const original = JSON.parse(readFileSync(source, 'utf8'));
function inspect(document) {
    const translated = document.translated;
    const name = entry => entry?.item_meta.name.Untagged.elem?.Ident?.[0];
    const layout = llbcDecls(translated.type_decls).find(d => name(d) === 'OwnedAction');
    const root = llbcDecls(translated.fun_decls).find(d => name(d) === 'owned_free');
    const statements = root.body.Structured.body.statements;
    const call = statements.find(s => s.kind.Call);
    assert(call.kind.Call.call.args[0].Move);
    return {translated, layout, statements, call};
}
const mutations = [
    ['forged-copy', 'source Copy requires a fieldless enum Copy witness', ({call}) => {
        const args = call.kind.Call.call.args;
        args[0] = {Copy: [args[0].Move, null]};
    }],
    ['moved-enum-reused', 'uninitialized record/scalar local', ({statements, call}) => {
        statements.splice(statements.indexOf(call) + 1, 0, structuredClone(call));
    }],
    ['missing-trait-table', 'fieldless enum requires explicit trait implementation metadata', ({translated}) => {
        delete translated.trait_impls;
    }],
    ['wrong-nominal-tag', 'fieldless enum discriminator does not match its declared tag', ({layout}) => {
        layout.kind.Enum[0].discriminant.Unsigned[1] = '1';
    }],
    ['wrong-tag-layout', 'fieldless enum layout is not a direct u32 tag', ({layout}) => {
        layout.layout[0].value.discriminator.Branch.offset.chosen = 1;
    }],
    ['malformed-owned-impl', 'malformed trait implementation for fieldless enum', ({translated, layout}) => {
        const clone = llbcDecls(translated.trait_decls).find(d => d?.item_meta.name.Untagged.elem?.Ident?.[0] === 'Clone');
        const entry = llbcDecls(translated.trait_impls).find(i => i?.impl_trait.id === clone.def_id);
        const forged = structuredClone(entry);
        forged.def_id = Math.max(...llbcDecls(translated.trait_impls).filter(Boolean).map(i => i.def_id)) + 1;
        forged.impl_trait.generics.types[0].Untagged.Adt.id = layout.def_id;
        forged.is_unsafe = true;
        translated.trait_impls.push({Ok: forged});
    }],
    ['hidden-drop-impl', 'fieldless enum with an explicit Drop implementation is refused', ({translated}) => {
        const witness = llbcDecls(translated.trait_decls).find(d => d?.item_meta.lang_item === 'Drop');
        translated.trait_impls = translated.trait_impls.filter(i => i.Ok?.impl_trait.id !== witness.def_id);
    }, 'refuse_drop'],
];
for (const [name, reason, mutate, root] of mutations) {
    const document = structuredClone(original);
    mutate(inspect(document));
    const path = join(out, name + '.llbc');
    writeFileSync(path, JSON.stringify(document));
    refuse(name, reason, path, root);
}
console.log(`LLBC owned fieldless enum: three native/Core/Oxc comparisons, strict TypeScript and ${mutations.length + controlRoot.length} exact refusals`);

const methodBindings = config('method', ['owned_method']);
const methodScript = join(out, 'method.mjs');
requireProcessSuccess(run(emit, ['llbc', source, methodBindings, methodScript]), 'owned method Oxc');
const methodModule = await import(pathToFileURL(methodScript));
const methodInputs = [0, 1, 4294967295];
const methodOutputs = [0, 8, 4294967295];
const methodNative = run(native, ['method']);
requireProcessSuccess(methodNative, 'owned method native');
assert.equal(methodNative.stdout, methodOutputs.join(' ') + '\n');
assert.deepEqual(methodInputs.map(input => methodModule.owned_method(input)), methodOutputs);
const methodCore = run(check, ['llbc', source, methodBindings], methodInputs.map(input => `0 ${input}\n`).join(''));
requireProcessSuccess(methodCore, 'owned method Core');
assert.equal(methodCore.stdout, methodOutputs.join('\n') + '\n');
assert.equal(readFileSync(join(out, 'method.d.mts'), 'utf8'),
    'export function owned_method(p0: number): number;\n');
const methodConsumer = join(out, 'method-consumer.mts');
writeFileSync(methodConsumer, `
import {owned_method} from './method.mjs';
const code: number = owned_method(42);
// @ts-expect-error the public wrapper accepts a number
owned_method(true);
// @ts-expect-error the inherent method remains private to the compiled unit
import {discriminant} from './method.mjs';
`);
requireProcessSuccess(run(process.execPath, [tsc, '--strict', '--noEmit', '--target', 'ES2022',
    '--module', 'NodeNext', methodConsumer]), 'owned method TypeScript');
refuse('method-root', 'LLBC root must resolve uniquely', source, 'discriminant');

function inspectMethod(document) {
    const functions = llbcDecls(document.translated.fun_decls);
    const root = functions.find(d => d?.item_meta.name.Untagged.elem?.Ident?.[0] === 'owned_method');
    const statement = root.body.Structured.body.statements.find(s => s.kind.Call);
    const call = statement.kind.Call;
    const method = functions.find(d => d?.def_id === call.call.func.Regular.kind.Fun);
    const pathImpl = llbcPath(method.item_meta.name).at(-2).Impl.Ty;
    assert.equal(pathImpl.kind, 'InherentImplBlock');
    assert.deepEqual(pathImpl.skip_binder, method.src.InherentImpl.self_ty);
    assert.deepEqual(call.call.args[0].Move.ty, pathImpl.skip_binder);
    return {call, method, pathImpl};
}
const ownerMismatch = 'fieldless inherent method owner metadata mismatch';
const shapeMismatch = 'fieldless inherent method requires a closed by-value receiver and u32 result';
const callMismatch = 'fieldless inherent method call requires one checked local receiver move';
const methodMutations = [
    ['wrong-owner', ownerMismatch, ({pathImpl}) => {
        pathImpl.skip_binder.Untagged.Adt.id = 9999;
    }],
    ['wrong-owner-crate', ownerMismatch, ({method}) => {
        llbcPath(method.item_meta.name)[0].Ident[0] = 'foreign';
    }],
    ['forged-free-method', ownerMismatch, ({method}) => {
        method.src = 'Normal';
    }],
    ['open-method', shapeMismatch, ({method}) => {
        delete method.generics.regions;
    }],
    ['wrong-signature', shapeMismatch, ({method}) => {
        method.signature.output.Untagged.Scalar = 'Bool';
    }],
    ['receiver-copy', callMismatch, ({call}) => {
        const [argument] = call.call.args;
        call.call.args[0] = {Copy: [argument.Move, null]};
    }],
    ['missing-call-regions', callMismatch, ({call}) => {
        delete call.call.func.Regular.generics.regions;
    }],
    ['unsafe-method-call', callMismatch, ({call}) => {
        call.call.safety = 'Unsafe';
    }],
    ['method-unwind-return', 'scalar Core refuses call unwind effects', ({call}) => {
        call.on_unwind.statements.at(-1).kind = 'Return';
    }],
];
for (const [name, reason, mutate] of methodMutations) {
    const document = structuredClone(original);
    mutate(inspectMethod(document));
    const path = join(out, name + '.llbc');
    writeFileSync(path, JSON.stringify(document));
    refuse(name, reason, path, 'owned_method');
}
console.log(`LLBC fieldless inherent method: three native/Core/Oxc comparisons, strict TypeScript and ${methodMutations.length + 1} exact refusals`);
