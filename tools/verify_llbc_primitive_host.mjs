import { llbcDecls } from './llbc.mjs';
import assert from 'node:assert/strict';
import { spawnSync } from 'node:child_process';
import { copyFileSync, existsSync, mkdtempSync, readFileSync, writeFileSync } from 'node:fs';
import { dirname, join } from 'node:path';
import { pathToFileURL } from 'node:url';
import { requireLeanRejection, requireProcessSuccess } from './lean_rejection.mjs';

const [emitter, reference, source, native, bindings, checkedModule, stage] = process.argv.slice(2);
assert(stage, 'expected EMITTER REFERENCE INPUT.llbc NATIVE BINDINGS CHECKED_MODULE STAGE');
const out = mkdtempSync(join(stage, 'primitive-host-'));
const manifest = join(out, 'unit.json');
writeFileSync(manifest, JSON.stringify({
  roots: ['matches','differs'],
  exports: ['matches','differs'].map((name, functionId) => ({name, function:functionId})),
  boundary: 'checked_rust_scalars',
}));
copyFileSync(checkedModule, join(out, 'dom-checked.mjs'));
// The checked module imports the generated Web IDL bindings beside it.
copyFileSync(join(dirname(checkedModule), 'dom-idl.mjs'), join(out, 'dom-idl.mjs'));
const run = (command, args) => spawnSync(command, args, { encoding: 'utf8' });
const compile = (input, output, table = bindings) =>
  run(emitter, ['llbc',input,manifest,output,...(table ? ['--host-bindings',table] : [])]);
const rust = run(native, []);
const core = run(reference, [source,manifest,bindings]);
for (const [label, process] of [['native fixture',rust], ['Core fixture',core]]) {
  requireProcessSuccess(process,label);
  assert.equal(process.stdout,'true\nfalse\n');
  assert.equal(process.stderr,'');
}
const output = join(out,'unit.mjs');
requireProcessSuccess(compile(source,output),'Oxc checked host fixture');
const {matches,differs} = await import(pathToFileURL(output));
assert.deepEqual([matches(),differs()],[true,false]);
assert.equal(readFileSync(join(out,'unit.d.mts'),'utf8'),
  'export function matches(): boolean;\nexport function differs(): boolean;\n');

function refuses(label, input, reason, table = bindings) {
  const file = join(out,label+'.mjs');
  const result = compile(input,file,table);
  const expected = 'scalar unit refused: '+reason;
  requireLeanRejection(result,label,expected);
  assert.equal(result.stderr.trimEnd(),expected);
  assert.equal(result.stdout,'');
  assert(!existsSync(file) && !existsSync(join(out,label+'.d.mts')));
}
refuses('no-authorized-table',source,'scalar Core refuses generic calls',null);
const revoked = JSON.parse(readFileSync(bindings,'utf8'));
delete revoked.imports.dom_text_eq;
delete revoked.host_signatures.dom_text_eq;
const table = join(out,'revoked.json');
writeFileSync(table,JSON.stringify(revoked));
refuses('revoked-capability',source,'unauthorized host symbol',table);

const document = JSON.parse(readFileSync(source,'utf8'));
const instance = 'host call requires exact readonly region instantiation';
const controls = [
  ['out-of-scope-call-region','host call region out of scope',call => {
    call.call.func.Regular.generics.regions[0].Body = 1000000;
  }],
  ['out-of-scope-operand-region','host text argument region or place mismatch',call => {
    call.call.args[0].Move.ty.Untagged.Ref[0].Body = 1000000;
  }],
  ['missing-region',instance,call => {
    call.call.func.Regular.generics.regions.pop();
  }],
  ['forged-type-argument',instance,call => {
    call.call.func.Regular.generics.types.push({Untagged:{Scalar:'Bool'}});
  }],
  ['unsafe-call',instance,call => { call.call.safety = 'Unsafe'; }],
  ['mut-text-operand','host text argument requires an immutable borrow',call => {
    call.call.args[0].Move.ty.Untagged.Ref[2] = 'Mut';
  }],
  ['wrong-arity','host call operand arity or destination type mismatch',call => {
    call.call.args.pop();
  }],
  ['non-resuming-cleanup','scalar Core refuses call unwind effects',call => {
    call.on_unwind.statements.at(-1).kind = 'UndefinedBehavior';
  }],
];
for (const [label,reason,modify] of controls) {
  const copy = structuredClone(document);
  const root = llbcDecls(copy.translated.fun_decls).find(entry => entry?.item_meta.name.Untagged.elem?.Ident?.[0] === 'matches');
  modify(root.body.Structured.body.statements.find(statement => statement.kind.Call).kind.Call);
  const input = join(out,label+'.llbc');
  writeFileSync(input,JSON.stringify(copy));
  refuses(label,input,reason);
}
console.log(`LLBC checked host calls: native/Core/Oxc equality and ${controls.length+2} exact refusals`);
