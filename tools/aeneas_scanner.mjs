// Actual unchanged Rust scanner; this is a correctness harness, not a benchmark
// or a proof of the Charon/Aeneas/Core/Oxc/JavaScript preservation bridges.
import assert from 'node:assert/strict';
import fs from 'node:fs';
import path from 'node:path';
import {spawnSync} from 'node:child_process';
import {createHash, randomBytes} from 'node:crypto';
import {requireProcessSuccess, requireLeanSuccess, requireLeanRejection, requireKernelFalseClaim} from './lean_rejection.mjs';
import {wrongScannerDecoder,wrongScannerHeader,requireScannerSourceForgery} from './aeneas_scanner_certificate.mjs';
import {checkProfileRefusals} from './aeneas_scanner_controls.mjs';
import {requireClosedCompletion} from './aeneas_completion.mjs';
import {publishScanner, publishedNames, hashFile} from './scanner_unit_freshness.mjs';
import {mutateProgramCertificate, withoutSourceProofs} from './aeneas_certificate.mjs';
const [stage, root, llbc, leanSource, namespace, legacy, ...extra] = process.argv.slice(2);
assert(stage && root && llbc && leanSource && namespace && legacy && extra.length === 0,
  'usage: aeneas_scanner.mjs STAGE ROOT LLBC LEAN_SOURCE NAMESPACE SHIPPED_LEGACY');
assert(/^[A-Za-z_][A-Za-z0-9_]*(\.[A-Za-z_][A-Za-z0-9_]*)*$/.test(namespace));
assert.equal(path.basename(leanSource), 'Scanner.lean');
const sha = p => createHash('sha256').update(fs.readFileSync(p)).digest('hex');
const outputRoot = path.join(root, 'target/browser-fixtures/aeneas-scanner');
fs.mkdirSync(outputRoot, {recursive:true});
const out = fs.mkdtempSync(path.join(outputRoot, 'run-'));
const env = {...process.env, LEAN_PATH: out + ':' + stage + ':' + (process.env.LEAN_PATH ?? '')};
// The unchanged Linux scanner certificate peaks above the general 4 GiB cap.
// Apply the measured scanner-only budget to all its proof processes. Negative
// controls elaborate shared source lemmas before reaching their exact checks.
const flags = ['-j1','-M6144','-DElab.async=false','-DwarningAsError=true'];
const report = {complete:false, frontend:'aeneas', scope:'Exact scanner source/header certificates and native/Core/Oxc correctness; no benchmark or complete compiler verification', source:sha(path.join(root,'src/scanner.rs')), inputs:{llbc:sha(llbc),lean:sha(leanSource),driver:sha(new URL(import.meta.url)),compiledScanner:Object.fromEntries(fs.readdirSync(stage).filter(n=>n.startsWith('Scanner.olean')||n==='Scanner.ir'||n==='Scanner.ir.sig').map(n=>[n,sha(path.join(stage,n))]))}, commands:[]};
assert(Object.hasOwn(report.inputs.compiledScanner,'Scanner.olean'),'exact staged Scanner.olean must be bound');
const save = () => fs.writeFileSync(path.join(out,'report.json'), JSON.stringify(report,null,2)+'\n');
save();
function invoke(label, command, args, customEnv=env) {
  console.log('START '+label);
  const result=spawnSync(command,args,{cwd:root,env:customEnv,encoding:'utf8',maxBuffer:64*1024*1024});
  for(const stream of ['stdout','stderr']) fs.writeFileSync(path.join(out,label+'.'+stream),result[stream]??'');
  report.commands.push({label,argv:[command,...args],status:result.status,signal:result.signal,error:result.error?.message??null,stdoutSha256:sha(path.join(out,label+'.stdout')),stderrSha256:sha(path.join(out,label+'.stderr'))});
  save(); return result;
}
function run(label,command,args,customEnv=env) {const r=invoke(label,command,args,customEnv);requireProcessSuccess(r,label);return r;}
try {
  assert.equal(report.source,'79ccca1eefe5eaa010bd687c1219b8e9028bcf3c4a43993cec337917536caf77','scanner source must remain unchanged');
  const llbcBytes=fs.readFileSync(llbc), leanBytes=fs.readFileSync(leanSource);
  const extraction=JSON.parse(llbcBytes),targets=extraction.translated.target_information;
  assert.equal(extraction.has_errors,false);assert.equal(extraction.charon_version,'0.1.343');assert.equal(extraction.translated.preset,'Aeneas');
  assert.equal(targets.length,1);assert.equal(targets[0].value.target_pointer_size,8);
  const widthSource=path.join(out,'Width.lean');fs.writeFileSync(widthSource,'def main : IO Unit := IO.println System.Platform.numBits\n');
  const observed=run('runtime-width','lean',['-DwarningAsError=true','--run',widthSource]).stdout.trim();assert.equal(observed,'64');
  const header={version:1,module_name:'Scanner',target_key:targets[0].key,pointer_bytes:8,lean_pointer_bits:Number(observed),llbc_sha256:sha(llbc),llbc_bytes:llbcBytes.length,lean_sha256:sha(leanSource),lean_bytes:leanBytes.length};
  const headerPath=path.join(out,'source-target.json');fs.writeFileSync(headerPath,JSON.stringify(header));
  const doc=path.join(out,'unit.json'),cert=path.join(out,'Artifact.lean');
  assert(!fs.existsSync(doc)&&!fs.existsSync(cert));
  run('source-export','lean',['-DwarningAsError=true','--run',path.join(root,'proof/RunAeneasScalar.lean'),'Scanner',namespace+'.scan',doc,cert,'unit.json','--closed-calls','--source-target64',headerPath,llbc,leanSource]);
  const originalJSON=fs.readFileSync(doc,'utf8'),originalCert=fs.readFileSync(cert,'utf8'),json=JSON.parse(originalJSON);
  assert.deepEqual(json.source_target,header);
  assert.deepEqual(json.functions.map(f=>f.name),[namespace+'.scan',namespace+'.scan_loop']);
  requireClosedCompletion(invoke('whole-kernel','lean',[...flags,cert]),originalCert,'Actual scanner source/header/bytes',2);
  const manifest=path.join(out,'manifest.json');
  fs.writeFileSync(manifest,JSON.stringify({roots:[namespace+'.scan'],exports:[{name:'scan',function:0}],boundary:'checked_rust_scalars',source_artifacts:{module_name:'Scanner',llbc:llbcBytes.toString('utf8'),lean_module:leanBytes.toString('utf8')}}));
  const emitter=path.join(root,'target/emitter/debug/scalar-unit-emit'),checker=path.join(root,'target/emitter/debug/scalar-unit-check');
  const module=path.join(out,'scanner.mjs'),native=path.join(out,'native');
  report.binaries={emitter:sha(emitter),checker:sha(checker)};save();
  run('emit-unit',emitter,['aeneas',doc,manifest,module]);
  const rustEnv={...process.env};for(const key of ['DYLD_LIBRARY_PATH','DYLD_FALLBACK_LIBRARY_PATH','LD_LIBRARY_PATH'])delete rustEnv[key];
  run('compile-native','rustc',['--edition=2024','-C','overflow-checks=on',path.join(root,'tools/scanner_native.rs'),'-o',native],rustEnv);
  const requestId=randomBytes(16).toString('hex'),parity=path.join(out,'parity');
  run('native-core-oxc-ts',process.execPath,[path.join(root,'tools/scanner_unit.mjs'),native,module,legacy,checker,doc,manifest,parity,path.join(root,'node_modules/typescript/bin/tsc'),requestId,'aeneas',path.dirname(legacy)]);
  const accepted=JSON.parse(fs.readFileSync(path.join(parity,'report.json')));
  assert.equal(accepted.complete,true);assert.equal(accepted.requestId,requestId);assert.equal(accepted.frontend,'aeneas');
  assert.equal(accepted.histories,4247);assert.equal(accepted.coreTransitions,6526);assert.equal(accepted.changingLengthControls,8);
  report.parity=accepted;save();
  // A stale JSON document must be rejected by its exact-byte claim.
  try {
    assert(originalJSON.includes('["byte_literal",10]'));
    fs.writeFileSync(doc,originalJSON.replace('["byte_literal",10]','["byte_literal",11]'));
    requireKernelFalseClaim(invoke('stale-json-negative','lean',[...flags,cert]),'Scanner stale exact bytes');
    // Change only the selected loop program and every matching byte witness.
    const from='(.byteLiteral ⟨10, by decide⟩)',to='(.byteLiteral ⟨11, by decide⟩)';
    const forged=mutateProgramCertificate(originalCert,1,from,to,'["byte_literal",10]','["byte_literal",11]');
    const bytesOnly=withoutSourceProofs(forged);fs.writeFileSync(cert,bytesOnly);
    requireClosedCompletion(invoke('coherent-bytes-positive','lean',[...flags,cert]),bytesOnly,'Scanner coherent bytes',2,'callee-only');
    fs.writeFileSync(cert,forged);
    requireScannerSourceForgery(invoke('coherent-source-negative','lean',[...flags,cert]),forged,cert);
  } finally {fs.writeFileSync(doc,originalJSON);fs.writeFileSync(cert,originalCert);}
  try {
    const decoder=wrongScannerDecoder(originalCert,namespace);
    const prefix=path.join(out,'TypedDecoder.lean'),object=path.join(out,'TypedDecoder.olean');
    fs.writeFileSync(prefix,decoder.prefix);assert(!fs.existsSync(object));
    requireLeanSuccess(invoke('typed-decoder-prefix','lean',[...flags,'--root='+out,'-o',object,prefix]),'Scanner wrong decoder is well typed','AENEAS SCANNER TYPED DECODER PREFIX COMPLETE');assert(fs.existsSync(object));
    fs.writeFileSync(cert,decoder.certificate);
    requireKernelFalseClaim(invoke('typed-decoder-falseclaim','lean',[...flags,cert]),'Scanner wrong phase decoder');
    const changedHeader=wrongScannerHeader(originalCert,originalJSON);
    fs.writeFileSync(doc,changedHeader.json);fs.writeFileSync(cert,originalCert);
    requireKernelFalseClaim(invoke('stale-header-byte-negative','lean',[...flags,cert]),'Scanner source header exact bytes');
    fs.writeFileSync(cert,changedHeader.certificate);
    requireClosedCompletion(invoke('coherent-header-byte-positive','lean',[...flags,cert]),changedHeader.certificate,'Coherent header byte/source certificate is not target preservation',2);
    const refused=path.join(out,'wrong-header.mjs'),declarations=path.join(out,'wrong-header.d.mts');
    assert(!fs.existsSync(refused)&&!fs.existsSync(declarations));
    requireLeanRejection(invoke('coherent-header-profile-refusal',emitter,['aeneas',doc,manifest,refused]),'Coherent header operational profile refusal','scalar unit refused: Aeneas pointer admission requires explicit matching 64-bit source and Lean widths');
    assert(!fs.existsSync(refused)&&!fs.existsSync(declarations));
  } finally {fs.writeFileSync(doc,originalJSON);fs.writeFileSync(cert,originalCert);}
  report.profileRefusals=checkProfileRefusals({out:path.join(out,'profile-refusals'),document:json,manifest:JSON.parse(fs.readFileSync(manifest)),emitter,invoke});
  report.header=header;report.files=Object.fromEntries(['unit.json','Artifact.lean','manifest.json','scanner.mjs','scanner.d.mts'].map(n=>[n,sha(path.join(out,n))]));
  report.complete=true;save();
  const delivery=fs.mkdtempSync(path.join(outputRoot,'delivery-'));
  for(const name of publishedNames){const from=path.join(accepted.attempt,name),to=path.join(delivery,name);assert.equal(hashFile(from),accepted.publishedFiles[name]);fs.copyFileSync(from,to);assert.equal(hashFile(to),accepted.publishedFiles[name]);}
  publishScanner(outputRoot,delivery,{...accepted,sourceAcceptance:{run:out,reportSha256:sha(path.join(out,'report.json'))}});
  fs.writeFileSync(path.join(outputRoot,'latest-report.json'),JSON.stringify({run:out,...report},null,2)+'\n');
  console.log('AENEAS SCANNER SOURCE/NATIVE/CORE/OXC COMPLETE');
} catch(error) {report.complete=false;report.failure=String(error);save();throw error;}
