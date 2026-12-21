import { llbcDecls } from './llbc.mjs';
import assert from 'node:assert/strict';
import { spawnSync } from 'node:child_process';
import { existsSync, mkdtempSync, readFileSync, writeFileSync } from 'node:fs';
import { join } from 'node:path';
import { pathToFileURL } from 'node:url';
import { requireLeanRejection, requireProcessSuccess } from './lean_rejection.mjs';

const [emitter, reference, source, native, stage] = process.argv.slice(2);
assert(stage, 'expected EMITTER CORE-CHECK INPUT.llbc NATIVE STAGE');
const out = mkdtempSync(join(stage,'known-none-'));
const manifest = join(out,'unit.json');
writeFileSync(manifest, JSON.stringify({
  roots:['absent'], exports:[{name:'absent',function:0}], boundary:'checked_rust_scalars',
}));
const run = (command,args,input) => spawnSync(command,args,{encoding:'utf8',input});
const expected = '1\n4294967295\npanic\n';
for (const [label, result] of [
  ['native', run(native,[])],
  ['Core', run(reference,['llbc',source,manifest],'0 0\n0 4294967294\n0 4294967295\n')],
]) {
  requireProcessSuccess(result,label);
  assert.equal(result.stdout,expected);
  assert.equal(result.stderr,'');
}
const output = join(out,'unit.mjs');
requireProcessSuccess(run(emitter,['llbc',source,manifest,output]),'Oxc known None fixture');
const {absent} = await import(pathToFileURL(output));
assert.equal(absent(0),1);
assert.equal(absent(4294967294),4294967295);
assert.throws(() => absent(4294967295), {name:"Error", message:"Rust panic"});
assert.equal(readFileSync(join(out,'unit.d.mts'),'utf8'),
  'type $Record0 = { "title": string };\nexport function absent(p0: number): number;\n');

const doc = JSON.parse(readFileSync(source,'utf8'));
const normalCleanup = 'scalar Core refuses call unwind effects';
const exactGlue = 'known empty Option requires exact conditional drop glue';
const controls = [
  ['loss-of-known-tag',normalCleanup,({absent}) => { absent[0].Adt[1] = 1; }],
  ['false-cleanup-function',exactGlue,({cleanupDrop}) => { cleanupDrop.fn_ptr.kind.Fun = 1000000; }],
  ['bad-drop-region',exactGlue,({normalDrop}) => { normalDrop.fn_ptr.generics.regions[0].Body = 1000000; }],
  ['unconditional-drop',exactGlue,({normalDrop}) => { normalDrop.kind = 'Unconditional'; }],
  ['wrong-double-unwind','known empty Option cleanup termination mismatch',({cleanupDrop}) => {
    cleanupDrop.on_unwind.statements.at(-1).kind.UnwindTerminate[1].id = 1000000;
  }],
  ['double-cleanup','known empty Option cleanup repeats or follows storage death',({cleanup,dropIndex}) => {
    cleanup.splice(dropIndex, 0, structuredClone(cleanup[dropIndex]));
  }],
  ['other-cleanup-effect',normalCleanup,({cleanup}) => {
    cleanup.splice(cleanup.length-1, 0, {kind:'UndefinedBehavior'});
  }],
  ['escape-to-called-function',normalCleanup,({call,cleanupDrop}) => {
    call.call.args[0] = {Move:structuredClone(cleanupDrop.place)};
  }],
  ['storage-death-before-call',normalCleanup,({body,callIndex,cleanupDrop}) => {
    body.splice(callIndex,0,{kind:{StorageDead:cleanupDrop.place.kind.Local}});
  }],
  ['forged-option-body','invalid generated Destruct metadata join',({fn}) => {
    fn.body = {Extern:{symbol:'forged',definition:'Unlinked'}};
  }],
];
for (const [label,reason,modify] of controls) {
  const copy = structuredClone(doc);
  const functions = llbcDecls(copy.translated.fun_decls);
  const root = functions.find(f => f?.item_meta.name.Untagged.elem?.Ident?.[0]==='absent');
  const body = root.body.Structured.body.statements;
  const absent = body.find(statement => statement.kind.Assign?.[1]?.Aggregate).kind.Assign[1].Aggregate;
  const callIndex = body.findIndex(statement => statement.kind.Call);
  const call = body[callIndex].kind.Call;
  const cleanup = call.on_unwind.statements;
  const dropIndex = cleanup.findIndex(statement => statement.kind.Drop);
  const cleanupDrop = cleanup[dropIndex].kind.Drop;
  const normalDrop = body.find(statement => statement.kind.Drop).kind.Drop;
  const fn = functions.find(f => f?.def_id===normalDrop.fn_ptr.kind.Fun);
  modify({absent,body,callIndex,call,cleanup,dropIndex,cleanupDrop,normalDrop,fn});
  const input = join(out,label+'.llbc');
  writeFileSync(input,JSON.stringify(copy));
  const resultFile = join(out,label+'.mjs');
  const result = run(emitter,['llbc',input,manifest,resultFile]);
  const stderr = 'scalar unit refused: '+reason;
  requireLeanRejection(result,label,stderr);
  assert.equal(result.stderr.trimEnd(),stderr);
  assert.equal(result.stdout,'');
  assert(!existsSync(resultFile) && !existsSync(join(out,label+'.d.mts')));
}
console.log(`LLBC known None: native/Core/Oxc success and panic parity; ${controls.length} exact source refusals`);
