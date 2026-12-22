// Extract the original two CLI inputs for each Rust width. The source/callee
// certificates and the exact compact JS certificate have different jobs.
// A bounded read theorem assumes a bounded view. Observable access order is
// checked separately, including changing and throwing length getters.
import assert from 'node:assert/strict';
import {copyFileSync, mkdirSync, statSync} from 'node:fs';
import {join, resolve} from 'node:path';
import {legacyReference} from './aeneas_legacy_reference.mjs';
import {functionalFixture} from './aeneas_functional_fixture.mjs';
import {requireClosedCompletion} from './aeneas_completion.mjs';
import {requireLeanSuccess} from './lean_rejection.mjs';
import {Contracts, absent, hash, load, matchPair, moduleAt, pair, read, root, save} from './cli_parity/checks.mjs';
import {checkTemporary} from './aeneas_guard_body.mjs';
import {checkGuardOrder} from './guard_order_cases.mjs';
import {checkByteReads, checkGuardReads} from './cli_equivalence/byte_reads.mjs';
import {scannerCases, observeScanner, checkScannerBoundary, checkScannerChangingLength} from './scanner_unit_cases.mjs';
import {checkByteIndex} from './byte_index_cases.mjs';
import {checkClaims, checkRejections, checkEdits, checkMixedExits, checkMixedBoundary} from './aeneas_bounded_controls.mjs';

assert.equal(process.argv.length, 9);
const [stage, bundle, bin, compact, runtime, shipped, dest] = process.argv.slice(2).map(v => resolve(v));
mkdirSync(dest);
const types = new Contracts(dest);
const report = {modules: {}, compact: hash(compact), unit: hash(join(bin,'scalar-unit-emit'))};
const native = functionalFixture({root, stage, bundle, out: dest, lean: 'lean', integrated: true});
const inputs = scannerCases();
const lines = inputs.map(({phase, headings, chunks}) =>
  [phase, headings, ...chunks.map(c => Buffer.from(c).toString('hex') || '-')].join(' '));
native.run('native', 'rustc', ['--edition=2024', '-C', 'overflow-checks=on',
  join(root,'tools/scanner_native.rs'), '-o', join(dest,'scanner-native')]);
const expected = native.run('oracle', join(dest,'scanner-native'), [], lines.join('\n')+'\n').trimEnd().split('\n');
assert.equal(expected.length, inputs.length);
assert.equal(inputs.length, 4247);
assert.equal(expected.filter(x => x === 'panic').length, 13);
report.expected = hash(save(join(dest,'expected.json'), expected));
report.histories = expected.length;
const width = save(join(dest,'Width.lean'), 'def main : IO Unit := IO.println System.Platform.numBits\n');
const leanBits = Number(native.run('width', 'lean', ['-DwarningAsError=true','--run',width]));
assert.equal(leanBits, 64);

function extract(f, out, bits, {source,names,module,crate,functions}) {
  // The LLBC file stem also names the module emitted by Aeneas. Isolate
  // module names and paths from Scanner.olean in the existing host gate.
  const llbc = join(out, module+'.llbc');
  f.run('charon', join(bundle,'charon'), [
    'rustc', '--preset=aeneas', '--sysroot=default', '--no-dedup-serialized-ast',
    '--dest-file='+llbc, '--', '--crate-type=lib', '--crate-name='+crate, '--edition=2024',
    '--out-dir='+out, '-C', 'overflow-checks=on',
    ...(bits === 32 ? ['--target=wasm32-unknown-unknown'] : []), source,
  ], undefined, root);
  return translate(f,out,bits,{source,names,module,functions});
}

function translate(f,out,bits,{source,names,module,functions}) {
  const llbc = join(out, module+'.llbc'), lean = join(out, module+'.lean');
  const {has_errors, translated} = load(llbc);
  assert.equal(has_errors, false);
  assert.equal(translated.target_information.length, 1);
  const [target] = translated.target_information;
  assert.equal(target.value.target_pointer_size, bits/8);
  if (bits === 32) assert.equal(target.key, 'wasm32-unknown-unknown');
  f.run('aeneas', join(bundle,'aeneas'), ['-backend','lean',llbc,'-dest',out,'-namespace','Bounded']);
  f.run('module', 'lean', [...f.kernel,'-o',join(out,module+'.olean'),lean]);
  const header = {version:1, module_name:module, target_key:target.key, pointer_bytes:bits/8,
    lean_pointer_bits:leanBits, llbc_sha256:hash(llbc), llbc_bytes:statSync(llbc).size,
    lean_sha256:hash(lean), lean_bytes:statSync(lean).size};
  const files = [save(join(out,'header.json'),header),llbc,lean];
  const roots = names.map(name=>'Bounded.'+name);
  const opposite = bits === 32 ? '--source-target64' : '--bounded-byte-slices32';
  const reason = bits === 32 ? 'source target requires matching 64-bit Rust and Lean widths'
    : 'bounded byte slices require a 32-bit source and 64-bit Lean';
  f.refused(f.invoke('other', 'lean', f.exportArgs(module,roots,'other',[opposite,...files])),
    reason, 'uncaught exception: ', 'other', ['.json','.lean']);
  const flag = bits === 32 ? '--bounded-byte-slices32' : '--source-target64';
  f.run('export', 'lean', f.exportArgs(module,roots,'unit',[flag,...files]));
  const unit = join(out,'unit.json'), certificate = join(out,'SourceUnit.lean');
  copyFileSync(join(out,'unit.lean'),certificate);
  assert.deepEqual(load(unit).source_target,header);
  const sourceResult = f.invoke('source', 'lean', [...f.kernel,'-o',join(out,'SourceUnit.olean'),certificate]);
  requireClosedCompletion(sourceResult, read(certificate), 'bounded source', functions);
  const selection = {roots, exports:names.map((name,i)=>({name,function:i})), boundary:'checked_rust_scalars',
    source_artifacts:{module_name:module, llbc:read(llbc), lean_module:read(lean)}};
  const spec = save(join(out,'selection.json'),selection);
  f.receipt.extraction = {rust:hash(join(root,source)), header, unit:hash(unit),
    certificate:hash(certificate), selection:hash(spec)};
  return {llbc, unit, certificate, spec};
}

function certify(f, out, names, profile, js, index, direct=false) {
  const proof = join(out,index ? 'BoundedIndexArtifact.lean' : profile+'.lean');
  const driver = f.invoke(profile+'-driver','lean',[...f.kernel,'--run',join(root,'proof/ValidateAeneasJsMain.lean'),
    ...(direct ? ['--direct-kernel'] : []),'ValidateBytes',proof,'SourceUnit','SourceUnit.lean','unit.json','selection.json','unit.mjs','unit.mjs',js,js]);
  requireLeanSuccess(driver,profile,'Aeneas exports certified: '+names.length+' ('+names.join(', ')+'); not certified: 0.');
  const claims = names.flatMap((name,i)=>['e'+i+'_'+name+'_agrees','e'+i+'_'+name+'_rejects']);
  const source = read(proof);
  for (const theorem of ['bytes_match0','parses',...claims])
    assert(source.includes('theorem '+theorem+' '), theorem);
  const build = index ? ['-o',join(out,'BoundedIndexArtifact.olean')] : [];
  // The joint module checks four exports in one kernel process.
  const result = f.invoke(profile+'-kernel','lean',[...f.kernel,...build,proof],undefined,out,
    names.length > 1 ? 300_000 : undefined);
  for (const claim of claims)
    requireLeanSuccess(result, profile, "'ValidateBytes."+claim+"'");
  if (index) {
    const bounds = join(root,'proof/AeneasBoundedIndex.lean');
    const checked = f.invoke('bounds','lean',[...f.kernel.filter(arg => !arg.startsWith('--root=')),'--root='+join(root,'proof'),bounds]);
    for (const theorem of ['AeneasJsCoreCheck.export_bad_offset','ValidateBytes.index_bounds'])
      requireLeanSuccess(checked,theorem,"'"+theorem+"' depends on axioms:");
    f.receipt.bounds = hash(bounds);
  }
  return hash(proof);
}

// The same unchanged mixed unit contains two scalar-only exports, an
// increment before the loop condition, and a read from a second receiver.
async function checkMixedUnit() {
  const out = join(dest,'guard64');
  mkdirSync(out);
  const f = functionalFixture({root, stage, bundle, out, lean:'lean', integrated:true});
  const names = ['guard_order','other_slice','comparison_order','false_only'];
  const {llbc,unit,spec} = extract(f,out,64,{source:'tools/guard_order.rs',names,
    module:'Guards',crate:'guard_order',functions:6});
  const source = join(root,'tools/guard_order_native.rs');
  f.run('native','rustc',['--edition=2024','-C','overflow-checks=on',source,'-o',join(out,'native')]);
  const native = f.run('rust',join(out,'native'),[]).trim().split('\n');
  assert.equal(native.length,27);
  const local = save(join(out,'compact.json'),{readable_locals:true,compact_locals:true});
  const legacy = join(out,'legacy.mjs');
  copyFileSync(join(runtime,'scalar.mjs'),join(out,'scalar.mjs'));
  f.run('legacy',legacyReference(bin),[llbc,legacy,local]);
  await checkGuardOrder(legacy,native);
  const original = await moduleAt(legacy);
  const surface = await types.surface(legacy,names);
  const mixed = {legacy:hash(legacy), variants:{}};
  for (const [label,command] of [['default',join(bin,'scalar-unit-emit')],['compact',compact]]) {
    const file = join(out,label+'.mjs');
    for (const reuse of [false,true]) {
      const dest = reuse ? join(out,label+'-reuse.mjs') : file;
      const flags = ['--bounded-byte-slices64',...(reuse ? ['--reuse-byte-guards'] : [])];
      absent(pair(dest));
      f.run(label+(reuse ? '-reuse' : ''),command,['aeneas',unit,spec,dest,...flags]);
      // Neither a different receiver nor a non-leading comparison may
      // suppress the bounds observation, even with explicit permission.
      if (reuse) matchPair(file,dest);
    }
    types.compare(surface,await types.surface(file,names),Object.fromEntries(names.map(n=>[n,n])));
    await checkGuardOrder(file,native);
    const histories = checkGuardReads(original,await moduleAt(file));
    assert.equal(histories,27);
    mixed.variants[label] = {sha:hash(file),ts:hash(pair(file)[1]),histories};
  }
  f.kernel[f.kernel.indexOf('-M4096')] = '-M8192';
  mixed.proof = certify(f,out,names,'mixed','compact.mjs',false);
  mixed.directProof = certify(f,out,names,'mixed-direct','compact.mjs',false,true);
  checkMixedExits(f,out);
  mixed.refusals = checkMixedBoundary(f,out,[join(bin,'scalar-unit-emit'),compact],unit,spec);
  assert.equal(mixed.refusals,8);
  f.receipt.mixed = mixed;
  f.receipt.complete = true;
  f.save();
  return mixed;
}

for (const bits of [32,64]) for (const index of [true,false]) {
  const group = (index ? 'index' : 'scanner')+bits;
  const out = join(dest,group);
  mkdirSync(out);
  const f = functionalFixture({root,stage,bundle,out,lean:'lean',integrated:true});
  if (!index) f.kernel[f.kernel.indexOf('-M4096')] = '-M6144';
  const name = index ? 'read_byte' : 'scan';
  const {llbc, unit, certificate, spec} = extract(f,out,bits,index
    ? {source:'tools/byte_index.rs',names:[name],module:'Offset',crate:'byte_index',functions:1}
    : {source:'src/scanner.rs',names:[name],module:'Chunk',crate:'scanner',functions:2});
  const mode = '--bounded-byte-slices'+bits;
  const selection = save(join(out,'llbc.json'),{roots:[name],exports:[{name,function:0}],boundary:'checked_rust_scalars'});
  const plain = save(join(out,'plain.json'),{});
  for (const helper of ['scalar.mjs','scalar-add.mjs']) copyFileSync(join(runtime,helper),join(out,helper));
  const profiles = index ? ['ordinary'] : ['ordinary','reuse'];
  f.receipt.profiles = {};
  for (const profile of profiles) {
    const reuse = profile === 'reuse';
    const id = group+'-'+profile;
    const legacy = join(out,profile+'-legacy.mjs');
    f.run(profile+'-legacy',legacyReference(bin),[llbc,legacy,reuse ? join(root,'scanner-bindings.json') : plain]);
    const original = (await moduleAt(legacy))[name];
    const surface = await types.surface(legacy,[name]);
    const entry = {legacy: hash(legacy), variants: {}};
    const variants = reuse ? ['llbc','llbc-default','default','compact'] : ['llbc','default','compact'];
    for (const variant of variants) {
      const label = profile+'-'+variant;
      const file = join(out,label+'.mjs');
      const args = variant.startsWith('llbc')
        ? ['llbc',llbc,selection,file,...(reuse ? [] : ['--checked-byte-reads'])]
        : ['aeneas',unit,spec,file,mode,...(reuse ? ['--reuse-byte-guards'] : [])];
      const compactBuild = variant === 'compact' || (variant === 'llbc' && reuse);
      const command = compactBuild ? compact : join(bin,'scalar-unit-emit');
      absent(pair(file));
      f.run(label,command,args);
      const repeat = join(out,label+'-again.mjs');
      args[3] = repeat;
      f.run(label+'-again',command,args);
      matchPair(file,repeat);
      const fn = (await moduleAt(file))[name];
      types.compare(surface,await types.surface(file,[name]),{[name]:name});
      const row = {sha:hash(file),ts:hash(pair(file)[1]),bytes:statSync(file).size};
      if (reuse && variant.startsWith('llbc')) {
        assert.equal(row.sha,compactBuild
          ? 'cd3b535a1d4f6d825db07665ed2394c63eaedb83196fbabf0a88bbdeacd6f8e5'
          : '54528cbcf1e94df40aa825f41005d5ded3db3cddca57c801de7df15275c74f66');
      }
      if (variant === 'compact') {
        row.proof = certify(f,out,[name],profile,label+'.mjs',index);
        if (reuse) {
          // This identical module is independently checked against the eleven
          // shipped scanner mutations. Charge its runtime in the same budget.
          matchPair(file,shipped);
          assert.equal(row.sha,'76557141fccc32a938677bb50c83cd75707bfd522942f691908f95f9fdd27032');
          assert(row.bytes+statSync(join(out,'scalar-add.mjs')).size <= 2048);
        } else if (bits === 32) {
          row.directProof = certify(f,out,[name],profile+'-direct',label+'.mjs',false,true);
          checkEdits(f,out,name,label+'.mjs');
        }
      }
      if (index) row.getters = checkByteIndex(fn,original,assert);
      else {
        for (const [i,c] of inputs.entries()) {
          if (variant === 'llbc') assert.equal(observeScanner(original,c),expected[i],id+' legacy '+i);
          assert.equal(observeScanner(fn,c),expected[i],label+' '+i);
        }
        checkScannerBoundary(original,assert);
        checkScannerBoundary(fn,assert);
        row.getters = checkByteReads(original,fn,!reuse).histories;
        if (reuse) row.changes = checkScannerChangingLength(fn,original,assert);
      }
      entry.variants[variant] = row;
    }
    report.modules[id] = f.receipt.profiles[profile] = entry;
  }
  f.receipt.refusals = checkRejections(f,out,compact,unit,spec,bits,index);
  if (bits === 32) checkClaims(f,out,index,unit,certificate);
  assert.equal(hash(unit),f.receipt.extraction.unit);
  assert.equal(hash(certificate),f.receipt.extraction.certificate);
  f.receipt.complete = true;
  f.save();
  console.log('Bounded',group,profiles,f.receipt.refusals);
}
// The readable-order fixture inserts two assignments after Charon. Keep
// its oracle separate from the unmodified scanner's native and size checks.
{
  const out = join(dest,'temporary64');
  mkdirSync(out);
  const f = functionalFixture({root,stage,bundle,out,lean:'lean',integrated:true});
  f.kernel[f.kernel.indexOf('-M4096')] = '-M6144';
  report.temporary64 = await checkTemporary({f,out,bin,compact,runtime,
    scanner:join(dest,'scanner64/Chunk.llbc'),types,inputs,translate,certify,checkClaims,checkEdits});
}
report.guard64 = await checkMixedUnit();
types.check();
assert.equal(Object.keys(report.modules).length,6);
native.receipt.complete = true;
native.save();
save(join(dest,'checked.json'),{...report, complete:true});
console.log('Bounded byte views passed both widths with exact source and compact JS checks.');
