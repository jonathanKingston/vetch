// Extends PR44's process/resource regression cases; no proof/compiler job runs.
import test from 'node:test';
import assert from 'node:assert/strict';
import {spawnSync} from 'node:child_process';
import {fileURLToPath} from 'node:url';
import {readFileSync} from 'node:fs';
import {requireLeanRejection,requireAeneasExporterRejection,requireKernelFalseClaim,requireProcessSuccess,requireLeanSuccess} from './lean_rejection.mjs';
const failure = {status: 1, signal: null, stdout: 'Artifact.lean:1:0: error: Tactic `rfl` failed', stderr: ''};
const resourceMessages = [
  'maximum number of heartbeats (4000000) has been reached',
  'maximum recursion depth has been reached', 'maximum memory has been reached',
  'out of memory', 'out-of-memory', 'out of\nmemory', 'memory allocation failed',
  'failed to allocate memory', 'allocation failure', 'std::bad_alloc',
  'stack overflow', 'interrupted', 'deterministic timeout', '(deterministic) timeout at isDefEq',
  'memory limit exceeded', 'excessive memory consumption', 'resource temporarily unavailable',
  'time limit exceeded', 'timed out', 'killed', 'segmentation fault', 'bus error',
  'illegal instruction', 'aborted', "thread 'main' panicked at src/main.rs", 'internal compiler error',
  'failed to load shared library', 'no such file or directory', 'permission denied',
  'unknown module prefix', 'object file Foo.olean does not exist',
  'overflowed its stack', 'excessively deep recursion', 'recursion limit reached',
  'failed to initialize runtime', 'cannot open input', 'unknown package',
  'incompatible olean version', 'invalid object file', 'fatal error', 'uncaught exception',
];
test('accepts normal Lean checking failure from either stream', () => {
  assert.equal(requireLeanRejection(failure), failure.stdout);
  assert.equal(requireLeanRejection({...failure, stdout: '', stderr: failure.stdout}), failure.stdout);
});
test('only normal exit1 counts, even with an otherwise valid error', () => {
  for (const status of [0, 2, 124, 125, 137, -9, null, undefined, true, '1'])
    assert.throws(() => requireLeanRejection({...failure, status}));
  for (const signal of ['SIGTERM', 'SIGKILL', 'SIGSEGV', undefined])
    assert.throws(() => requireLeanRejection({...failure, signal}));
  assert.throws(() => requireLeanRejection({...failure, error: new Error('ENOENT')}));
  assert.throws(() => requireLeanRejection({...failure, stdout: ''}));
});
test('resource/startup/internal diagnostics in either stream never count', () => {
  for (const message of resourceMessages) {
    assert.throws(() => requireLeanRejection({...failure, stdout: failure.stdout + '\nerror: ' + message}), message);
    assert.throws(() => requireLeanRejection({...failure, stderr: 'error: ' + message}), message);
  }
});
test('explicit refusal requires the original diagnostic in stderr', () => {
  const marker = 'translation validation rejected';
  const refusal = {...failure, stdout: '', stderr: marker};
  assert.equal(requireLeanRejection(refusal, 'driver', marker), marker);
  assert.throws(() => requireLeanRejection({...refusal, stdout: marker, stderr: ''}, 'driver', marker));
  for (const status of [0, 2, 124, 125, 137])
    assert.throws(() => requireLeanRejection({...refusal, status}, 'driver', marker));
  for (const message of resourceMessages)
    assert.throws(() => requireLeanRejection({...refusal, stdout: message}, 'driver', marker));
  assert.throws(() => requireLeanRejection(refusal, 'driver', ''));
  assert.equal(requireLeanRejection({...refusal, stderr: 'host signature disagrees'}, 'compiler', 'host signature disagrees'), 'host signature disagrees');
});
test('JSON-stdin bridge preserves the same fail-closed classification', () => {
  const cli = fileURLToPath(new URL('./lean_rejection_cli.mjs', import.meta.url));
  const invoke = request => spawnSync(process.execPath, [cli], {input: JSON.stringify(request), encoding: 'utf8'});
  const accepted = invoke({result: failure, label: 'bridge'});
  assert.equal(accepted.status, 0); assert.equal(JSON.parse(accepted.stdout), failure.stdout);
  for (const result of [{...failure, status: 137}, {...failure, signal: 'SIGKILL'}, {...failure, stderr: 'out of memory'}])
    assert.equal(invoke({result}).status, 1);
  const explicit = invoke({result: {...failure, stderr: 'unsupported rvalue'}, diagnostic: 'unsupported rvalue'});
  assert.equal(explicit.status, 0);
});

const recorded=JSON.parse(readFileSync(new URL('./fixtures/pr28-exporter-refusals.json',import.meta.url)));
const reasons=[{kind:'unsupported-functional-effect'},{kind:'unsupported-u64'},{kind:'unknown-constant',declaration:'Fixture.missing'}];
test('only captured exporter admission classes accept their leading exception marker',()=>{
 for(const [i,item]of recorded.cases.entries()){assert.throws(()=>requireLeanRejection(item.result));assert.equal(requireAeneasExporterRejection(item.result,item.name,reasons[i]),item.result.stderr);}
});
test('exporter admission keeps resource, process and unknown-exception failures fatal',()=>{
 const original=recorded.cases[0].result,reason=reasons[0];
 for(const status of [0,2,124,125,137,-9,null])assert.throws(()=>requireAeneasExporterRejection({...original,status},'exporter',reason));
 assert.throws(()=>requireAeneasExporterRejection({...original,signal:'SIGKILL'},'exporter',reason));
 for(const message of resourceMessages){assert.throws(()=>requireAeneasExporterRejection({...original,stdout:message},'exporter',reason),message);assert.throws(()=>requireAeneasExporterRejection({...original,stderr:original.stderr+'\n'+message},'exporter',reason),message);}
 for(const stderr of ['uncaught exception: unexpected runtime failure','uncaught exception: out of memory '+original.stderr,original.stderr.replace('unsupported functional operation/effect:','unsupported typo:')])assert.throws(()=>requireAeneasExporterRejection({...original,stderr},'exporter',reason));
 assert.throws(()=>requireAeneasExporterRejection(recorded.cases[2].result,'missing',{kind:'unknown-constant',declaration:'Other.missing'}));
 assert.throws(()=>requireAeneasExporterRejection(original,'exporter',{kind:'anything'}));
});
test('kernel false claims require checking/equality evidence and never accept admission exceptions',()=>{
 assert.equal(requireKernelFalseClaim(failure,'kernel'),failure.stdout);
 assert.throws(()=>requireKernelFalseClaim({...failure,stdout:'file.lean:1:0: error: unexpected token'},'kernel'));
 for(const item of recorded.cases)assert.throws(()=>requireKernelFalseClaim(item.result,'kernel'));
});
test('JSON bridge selects only the explicit closed classification modes',()=>{
 const cli=fileURLToPath(new URL('./lean_rejection_cli.mjs',import.meta.url));const invoke=request=>spawnSync(process.execPath,[cli],{input:JSON.stringify(request),encoding:'utf8'});
 for(const [i,item]of recorded.cases.entries())assert.equal(invoke({result:item.result,mode:'aeneas-exporter-admission',reason:reasons[i]}).status,0);
 assert.equal(invoke({result:failure,mode:'kernel-false-claim'}).status,0);
 assert.equal(invoke({result:failure,mode:'unknown'}).status,1);
 assert.equal(invoke({result:recorded.cases[0].result,mode:'default'}).status,1);
});

test('captured PR31 paired matcher shape admits only the exact exporter refusal',()=>{
 const record=JSON.parse(readFileSync(new URL('./fixtures/pr31-matcher-refusal.json',import.meta.url)));
 const reason={kind:'unsupported-matcher-shape'},original=record.result;
 assert.equal(record.jsonExists,false);assert.equal(record.certificateExists,false);
 assert.equal(requireAeneasExporterRejection(original,'paired matcher',reason),original.stderr);
 assert.throws(()=>requireLeanRejection(original));assert.throws(()=>requireKernelFalseClaim(original,'kernel'));
 for(const status of [0,2,124,125,137,-9,null])assert.throws(()=>requireAeneasExporterRejection({...original,status},'paired matcher',reason));
 for(const message of resourceMessages){assert.throws(()=>requireAeneasExporterRejection({...original,stdout:message},'paired matcher',reason));assert.throws(()=>requireAeneasExporterRejection({...original,stderr:original.stderr+message},'paired matcher',reason));}
 for(const stderr of [original.stderr+'extra',original.stderr.replace('matcher shape','matcher alternative'),'uncaught exception: expected u32 matcher\n'])assert.throws(()=>requireAeneasExporterRejection({...original,stderr},'paired matcher',reason));
});

test('captured PR36 foreign callee refuses only its exact source-owner diagnostic',()=>{
 const record=JSON.parse(readFileSync(new URL('./fixtures/pr36-foreign-callee-refusal.json',import.meta.url)));
 const reason={kind:'foreign-source-callee',declaration:'SharedCalls.subtract'},original=record.result;
 assert.equal(record.jsonExists,false);assert.equal(record.certificateExists,false);
 assert.equal(requireAeneasExporterRejection(original,'foreign callee',reason),original.stderr);
 assert.throws(()=>requireLeanRejection(original));assert.throws(()=>requireKernelFalseClaim(original,'kernel'));
 for(const declaration of ['Other.subtract','SharedCalls.subtract;evil',''])assert.throws(()=>requireAeneasExporterRejection(original,'foreign callee',{...reason,declaration}));
 for(const status of [0,2,124,125,137,-9,null])assert.throws(()=>requireAeneasExporterRejection({...original,status},'foreign callee',reason));
 assert.throws(()=>requireAeneasExporterRejection({...original,signal:'SIGTERM'},'foreign callee',reason));
 for(const message of resourceMessages){assert.throws(()=>requireAeneasExporterRejection({...original,stdout:message},'foreign callee',reason));assert.throws(()=>requireAeneasExporterRejection({...original,stderr:original.stderr+message},'foreign callee',reason));}
 for(const stderr of [original.stderr+'extra','uncaught exception: source declaration has no imported owner\n'])assert.throws(()=>requireAeneasExporterRejection({...original,stderr},'foreign callee',reason));
});

test('historical captured nominal refusals stay exact, scoped and distinct from old U64',()=>{
 const receipt=JSON.parse(readFileSync(new URL('./fixtures/pr40-41-exporter-refusals.json',import.meta.url)));
 const reasons=[{kind:'nominal-metadata',reason:'version'},{kind:'nominal-metadata',reason:'version'},{kind:'nominal-metadata',reason:'crate'},{kind:'nominal-metadata',reason:'duplicate'},...Array.from({length:3},()=>({kind:'erased-nominal',declaration:'EmptySource.Empty'})),{kind:'nominal-metadata',reason:'unknown-id'},{kind:'nominal-metadata',reason:'rust-path'},{kind:'nominal-metadata',reason:'module-name'},{kind:'erased-nominal',declaration:'EmptySource.Empty'},{kind:'erased-nominal',declaration:'EmptySource.Empty'}];
 assert.equal(receipt.rows.length,15);
 for(const row of receipt.rows){
  const at=row.argv.indexOf('--run'),selected=row.argv[at+3];let reason;
  if(selected==='Refusal.wide')reason={kind:'unsupported-nominal-u64'};
  else if(selected==='RecordSource.empty')reason={kind:'erased-nominal',declaration:'RecordSource.Empty'};
  else if(selected==='foreignRecord')reason={kind:'foreign-record'};
  else {const input=row.argv.find(arg=>/bad-meta-\d+\.json$/.test(arg));const index=Number(input?.match(/bad-meta-(\d+)\.json$/)?.[1]);assert(Number.isInteger(index)&&index>=0&&index<reasons.length);reason=reasons[index];}
  const result={status:row.status,signal:row.signal,...row.streams};
  assert.equal(requireAeneasExporterRejection(result,'historical nominal',reason),result.stdout+result.stderr);
  assert.throws(()=>requireLeanRejection(result));assert.throws(()=>requireKernelFalseClaim(result,'kernel'));
  for(const status of [0,2,124,125,137,-9,null])assert.throws(()=>requireAeneasExporterRejection({...result,status},'nominal',reason));
  for(const message of resourceMessages){assert.throws(()=>requireAeneasExporterRejection({...result,stdout:message},'nominal',reason));assert.throws(()=>requireAeneasExporterRejection({...result,stderr:result.stderr+message},'nominal',reason));}
  assert.throws(()=>requireAeneasExporterRejection({...result,stderr:result.stderr+'extra'},'nominal',reason));
  if(reason.declaration)assert.throws(()=>requireAeneasExporterRejection(result,'nominal',{...reason,declaration:'Wrong.Type'}));
  if(reason.kind==='unsupported-nominal-u64')assert.throws(()=>requireAeneasExporterRejection(result,'nominal',{kind:'unsupported-u64'}));
 }
 assert.throws(()=>requireAeneasExporterRejection(recorded.cases[1].result,'old U64',{kind:'unsupported-nominal-u64'}));
 for(const reason of ['constructor','__proto__','unknown'])assert.throws(()=>requireAeneasExporterRejection({status:1,signal:null,stdout:'',stderr:'uncaught exception: nominal metadata version mismatch\n'},'metadata',{kind:'nominal-metadata',reason}));
});

test('kernel false-claim guard recognizes the observed apply unification failure only',()=>{
 const captured=JSON.parse(readFileSync(new URL('./fixtures/pr31-source-forgery-refusal.json',import.meta.url)));
 const normal=captured.result;
 assert.match(normal.stdout,/Tactic `apply` failed: could not unify the conclusion of the term/);
 assert.equal(requireKernelFalseClaim(normal,'source forgery'),normal.stdout);
 for(const stdout of ['error: Tactic `apply` failed','error: Tactic `apply` failed: unknown constant','error: unsolved goals'])assert.throws(()=>requireKernelFalseClaim({...normal,stdout},'source forgery'));
 for(const status of [0,2,124,125,137,null])assert.throws(()=>requireKernelFalseClaim({...normal,status},'source forgery'));
 for(const message of resourceMessages)for(const stream of ['stdout','stderr'])assert.throws(()=>requireKernelFalseClaim({...normal,[stream]:normal[stream]+'\n'+message},'source forgery'));
});

test('captured trait-table refusals bind the repaired checker and remain closed',async()=>{
 const {createHash}=await import('node:crypto');
 const previous=readFileSync(new URL('./fixtures/pr41-nominal-trait-refusals.json',import.meta.url));
 const receipt=JSON.parse(readFileSync(new URL('./fixtures/charon-343-nominal-trait-refusals.json',import.meta.url)));
 assert.equal(receipt.previousSha256,createHash('sha256').update(previous).digest('hex'));
 const diagnostics=({label,expected,status,signal,stdout,stderr})=>({label,expected,status,signal,stdout,stderr});
 assert.deepEqual(receipt.receipts.map(diagnostics),JSON.parse(previous).receipts.map(diagnostics));
 assert.equal(receipt.checkerHash,createHash('sha256').update(readFileSync(new URL('../proof/AeneasNominal.lean',import.meta.url))).digest('hex'));
 assert.equal(receipt.receipts.length,18);
 for(const row of receipt.receipts){
  const result={status:row.status,signal:row.signal,stdout:row.stdout,stderr:row.stderr};
  assert.equal(row.jsonExists,false);assert.equal(row.certificateExists,false);
  assert.equal(requireAeneasExporterRejection(result,row.label,row.expected),row.stdout+row.stderr);
  assert.throws(()=>requireLeanRejection(result));assert.throws(()=>requireKernelFalseClaim(result,'kernel'));
  for(const status of [0,2,124,125,137,-9,null])assert.throws(()=>requireAeneasExporterRejection({...result,status},row.label,row.expected));
  for(const message of resourceMessages)for(const stream of ['stdout','stderr'])assert.throws(()=>requireAeneasExporterRejection({...result,[stream]:result[stream]+message},row.label,row.expected));
  assert.throws(()=>requireAeneasExporterRejection({...result,stderr:result.stderr+'unexpected'},row.label,row.expected));
 }
 for(const reason of ['constructor','__proto__','unknown'])assert.throws(()=>requireAeneasExporterRejection({status:1,signal:null,stdout:'',stderr:'uncaught exception: nominal metadata requires trait implementation table\n'},'trait metadata',{kind:'nominal-trait-metadata',reason}));
});


test('generic process success and proof completion stay distinct',()=>{
 const command={status:0,signal:null,stdout:'',stderr:''};
 assert.equal(requireProcessSuccess(command,'silent native command'),'');
 assert.throws(()=>requireLeanSuccess(command,'proof'));
 assert.throws(()=>requireLeanSuccess(command,'proof','EXPECTED COMPLETE'));
 const proof={...command,stdout:'EXPECTED COMPLETE\n'};
 assert.equal(requireLeanSuccess(proof,'proof','EXPECTED COMPLETE'),proof.stdout);
 assert.throws(()=>requireLeanSuccess({...proof,stderr:'sorryAx'},'proof','EXPECTED COMPLETE'));
 for(const result of [{...command,error:new Error('spawn')},{...command,signal:'SIGTERM'},
     ...[1,2,124,125,137,null].map(status=>({...command,status}))]){
  assert.throws(()=>requireProcessSuccess(result));
  assert.throws(()=>requireLeanSuccess({...result,stdout:proof.stdout},'proof','EXPECTED COMPLETE'));
 }
 for(const message of resourceMessages)for(const stream of ['stdout','stderr']){
  assert.throws(()=>requireProcessSuccess({...command,[stream]:message}));
  assert.throws(()=>requireLeanSuccess({...proof,[stream]:proof[stream]+message},'proof','EXPECTED COMPLETE'));
 }
});

const internalFault = JSON.parse(readFileSync(new URL('./fixtures/lean-array-get-internal-fault.json', import.meta.url)));
const exceptionAt = internalFault.result.stderr.indexOf('uncaught exception: ');
assert(exceptionAt > 0);
const capturedLeanBacktrace = internalFault.result.stderr.slice(0, exceptionAt);
const capturedDummyException = internalFault.result.stderr.slice(exceptionAt);
const capturedDummyDiagnostic = capturedDummyException.slice('uncaught exception: '.length);

test('captured focused03 runtime failure retains exact bytes and actual normal1 identity', async () => {
  const {createHash} = await import('node:crypto');
  for (const stream of ['stdout', 'stderr']) assert.equal(createHash('sha256').update(internalFault.result[stream]).digest('hex'), internalFault[stream + 'Sha256']);
  assert.equal(internalFault.actualStatus, 1);
  assert.equal(internalFault.actualSignal, null);
  assert.equal(internalFault.result.stdout, '');
  assert.equal(Buffer.byteLength(internalFault.result.stderr), 4196);
  assert.match(capturedLeanBacktrace, /^Error: index out of bounds\nbacktrace:\n/);
  assert.match(capturedLeanBacktrace, /libleanshared\.dylib[^\n]*lean_array_get_panic/);
  assert.equal(capturedDummyException, 'uncaught exception: Unknown constant `_inhabitedExprDummy`\n');
  // The actual complete stream was already rejected by the old uncaught-
  // exception guard. No historical proof/admission success is reclassified.
  assert.throws(() => requireLeanRejection(internalFault.result, 'actual focused03'), /process\/resource failure/);
});

test('captured Lean panic and root-dummy fragments override semantic markers in either stream/position', () => {
  // These are synthetic combinations/exit statuses of the captured fragments,
  // not additional recorded Lean invocations or proof outcomes.
  const diagnostics = [capturedLeanBacktrace, capturedDummyDiagnostic,
    'Artifact.lean:9:0: error: Unknown constant `_inhabitedExprDummy`\n'];
  for (const diagnostic of diagnostics) for (const stream of ['stdout', 'stderr']) for (const before of [true, false]) {
    const inject = result => ({...result, [stream]: before ? diagnostic + '\n' + result[stream] : result[stream] + '\n' + diagnostic});
    const negative = inject(failure);
    assert.throws(() => requireLeanRejection(negative, 'internal fault'), /process\/resource failure/);
    assert.throws(() => requireKernelFalseClaim(negative, 'internal fault'), /process\/resource failure/);
    const quiet = inject({status: 0, signal: null, stdout: '', stderr: ''});
    assert.throws(() => requireProcessSuccess(quiet, 'synthetic quiet0'), /process\/resource failure/);
    const positive = inject({status: 0, signal: null, stdout: 'EXPECTED COMPLETE\n', stderr: ''});
    assert.throws(() => requireLeanSuccess(positive, 'synthetic ledger+fault', 'EXPECTED COMPLETE'), /process\/resource failure/);
  }
});

test('internal elaborator dummy never becomes an expected exporter admission', () => {
  assert.throws(() => requireAeneasExporterRejection({status: 1, signal: null, stdout: '', stderr: capturedDummyException}, 'internal dummy', {kind: 'unknown-constant', declaration: '_inhabitedExprDummy'}), /process\/resource failure/);
  const legitimate = 'uncaught exception: Unknown constant `SharedCalls.subtract`\n';
  assert.equal(requireAeneasExporterRejection({status: 1, signal: null, stdout: '', stderr: legitimate}, 'ordinary source refusal', {kind: 'unknown-constant', declaration: 'SharedCalls.subtract'}), legitimate);
});

test('panic/source names and ordinary bounds errors are not broad internal-fault matches', () => {
  for (const mention of ['Rust panic', 'PANIC at SourceGoal', 'Array.get!', 'lean_array_get_panic',
    '⊢ "Unknown constant `_inhabitedExprDummy`" = text',
    'Error: index out of bounds\nbacktrace:\n0 rust_program::index\n']) {
    const semantic = {...failure, stdout: failure.stdout + '\n' + mention};
    assert.equal(requireKernelFalseClaim(semantic, 'ordinary source goal'), semantic.stdout);
  }
  const namespaced = 'uncaught exception: Unknown constant `Source._inhabitedExprDummy`\n';
  assert.equal(requireAeneasExporterRejection({status: 1, signal: null, stdout: '', stderr: namespaced}, 'namespaced source refusal', {kind: 'unknown-constant', declaration: 'Source._inhabitedExprDummy'}), namespaced);
});

test('signed store refusals require the exact diagnostic and normal exit',()=>{
 const reason={kind:'signed-store'};
 const stderr='uncaught exception: expected a direct replacement of one signed i32 field\n';
 const ok={status:1,signal:null,error:undefined,stdout:'',stderr};
 const check=patch=>requireAeneasExporterRejection({...ok,...patch},'signed store',reason);
 assert.equal(check({}),stderr);
 for(const patch of [{status:0},{status:2},{status:137},{signal:'SIGKILL'},{error:new Error('spawn')},
   {stdout:'unexpected'},{stderr:stderr+'out of memory'},{stderr:'uncaught exception: unknown declaration'}]){
   assert.throws(()=>check(patch));
 }
});
