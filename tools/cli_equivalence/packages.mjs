import assert from 'node:assert/strict';
import {loopRequests, checkAeneasLoops, normalizeLoopRow} from '../aeneas_loop_checks.mjs';
import {spawnSync} from 'node:child_process';
import {copyFileSync,cpSync,mkdirSync,mkdtempSync,readdirSync,statSync,writeFileSync} from 'node:fs';
import {tmpdir} from 'node:os';
import {basename,dirname,join} from 'node:path';
import {publicRoots} from './public_roots.mjs';
import {livePayload} from '../observable_views/live_payload.mjs';
import {absent,artifacts,hash,load,matchPair,moduleAt,pair,read,root,run,save,success} from '../cli_parity/checks.mjs';
import {checkOrder} from '../compact_scanner_controls.mjs';
import {checkByteReads,checkGuardReads} from './byte_reads.mjs';
import {reviewed} from '../cli_parity/cases.mjs';
import {bundle,site} from '../cli_parity/dom.mjs';
import {checkPackage} from '../cli_parity/package.mjs';
import {checkGuardOrder} from '../guard_order_cases.mjs';
import {scannerCases,observeScanner,checkScannerBoundary,checkScannerChangingLength} from '../scanner_unit_cases.mjs';

const command = (name,...args)=>success(run(process.execPath,[join(root,'tools',name),...args]),name).trim();
// The strict audit's legacy packages come from the default emitter, which
// names private functions `$f_` where the frozen reference printed `$rust_`.
// Bundle a copy of the reference's sources with exactly that rename applied,
// so every other byte must still match.
function legacyBundle(dir,assets) {
  bundle(dir,assets);
  const copy=mkdtempSync(join(tmpdir(),'legacy-todo-'));
  for (const name of [...assets,'todo-dom.mjs','todo-dom.d.mts']) {
    writeFileSync(join(copy,name),read(join(dir,name)).replaceAll('$rust_','$f_'));
  }
  return bundle(copy,assets);
}

function stage(js,dir) {
  mkdirSync(dir,{recursive:true});
  for (const f of pair(js)) copyFileSync(f,join(dir,basename(f)));
  matchPair(join(dir,basename(js)),js);
}

async function scanner({inputs,files,dir,report}) {
  const cases=scannerCases();
  const input=cases.map(({phase,headings,chunks})=>
    [phase,headings,...chunks.map(c=>Buffer.from(c).toString('hex')||'-')].join(' ')).join('\n')+'\n';
  const expected=success(spawnSync(join(inputs,'scanner-native'),[],{input,encoding:'utf8',timeout:60000}),
    'scanner oracle').trimEnd().split('\n');
  assert.equal(expected.length,cases.length);
  const reused=['scanner-host','scanner-wasm32','scanner-host-dist','scanner-wasm32-dist'];
  const indexed=['scanner-default','scanner-readable','scanner-compact',
    'scanner-host-ordinary','scanner-wasm32-ordinary'];
  const ids=[...reused,...indexed];
  assert.deepEqual(Object.keys(files).filter(n=>n.startsWith('scanner-')).sort(),[...ids].sort());
  const results={histories:cases.length,profiles:{},getterDifferences:[]};
  const shipped=(await moduleAt(files['scanner-host'].before)).scan;
  const pins={
    strict:'54528cbcf1e94df40aa825f41005d5ded3db3cddca57c801de7df15275c74f66',
    dispatch:'0b66d8b6c81594e97cbca30319754f2c736654854ee51b43b34a35cd194a990f',
    control:'cd3b535a1d4f6d825db07665ed2394c63eaedb83196fbabf0a88bbdeacd6f8e5',
  };
  for (const id of ids) {
    const {before,after}=files[id];
    const repeated=indexed.includes(id);
    const previous=repeated?join(dir,'direct/dist',id+'-guarded.mjs'):after;
    assert.equal(hash(previous),pins[report.cases[id].profile]);
    const {scan:old}=await moduleAt(before);
    const {scan}=await moduleAt(after);
    const {scan:guarded}=await moduleAt(previous);
    for (const fn of new Set([old,scan,guarded])) {
      for (const [i,c] of cases.entries()) assert.equal(observeScanner(fn,c),expected[i],id+' '+i);
      checkScannerBoundary(fn,assert);
    }
    checkOrder(guarded);
    const changed=checkScannerChangingLength(guarded,shipped,assert);
    const observations=checkByteReads(old,scan,repeated);
    results.profiles[id]={changed,observations,guarded:hash(previous),sha256:hash(after),bytes:statSync(after).size};
  }
  const compact=files['scanner-host'].after;
  matchPair(compact,files['scanner-wasm32'].after);
  assert.equal(hash(compact),'cd3b535a1d4f6d825db07665ed2394c63eaedb83196fbabf0a88bbdeacd6f8e5');
  for(const id of reused) matchPair(files[id].after,compact);
  for(const id of indexed) assert.notEqual(hash(files[id].after),results.profiles[id].guarded);
  assert.equal(new Set(['scanner-default','scanner-readable','scanner-host'].map(id=>hash(files[id].after))).size,3);
  const dist=join(dir,'scanner/dist');
  stage(compact,dist);
  // Preserve the published sidecar path and charge it even though the
  // certified control program embeds its checked addition.
  const runtime=join(dist,'scalar-add.mjs');
  copyFileSync(join(inputs,'scalar-add.mjs'),runtime);
  assert.deepEqual(readdirSync(dist).sort(),['scalar-add.mjs','scanner.d.mts','scanner.mjs']);
  assert.equal(hash(runtime),'6b8e36bbff2cbf49a803625f525524e504e21fc57e386efe5b7302fd82d61fec');
  results.raw=statSync(compact).size+statSync(runtime).size;
  assert(results.raw<=2048);
  assert.deepEqual(report.cases['scanner-host'].reference.imports,['./scalar-add.mjs']);
  assert.deepEqual(report.cases['scanner-readable'].reference.imports,['./scalar.mjs']);
  assert.deepEqual(report.cases['scanner-host'].shared.imports,[]);
  for (const side of ['before','after']) {
    const saved=(await moduleAt(files['comparison-write'][side])).scan;
    assert.deepEqual(saved(Uint8Array.of(32),1,0),{phase:2,headings:1});
    assert.deepEqual(saved(Uint8Array.of(32),0,0),{phase:2,headings:0});
    const guard=(await moduleAt(files['guard-body-use'][side])).scan;
    assert.deepEqual(guard(Uint8Array.of(65),0,0),{phase:2,headings:9});
  }
  return results;
}

// The original build also publishes five independent unit/Aeneas files.
// Keep those outside this comparison of the public CLI's own package.
function production({inputs,files,dir,work},side) {
  const out=join(dir,'production',side,'dist');
  const bundle=dirname(files.revised[side]);
  const receipt={};
  const add=(source)=>{
    const name=basename(source);
    const destination=join(out,name);
    assert(!Object.hasOwn(receipt,name));
    copyFileSync(source,destination);
    receipt[name]=hash(destination);
    assert.equal(receipt[name],hash(source));
  };
  mkdirSync(out,{recursive:true});
  for (const id of ['counter','core','host','scanner-host','todo','revised']) {
    for (const file of pair(files[id][side])) add(file);
  }
  for (const name of ['scalar.mjs','scalar-add.mjs']) add(join(inputs,name));
  for (const name of ['dom-checked.mjs','dom-idl.mjs','todo-entry.mjs','todo-app.mjs']) add(join(bundle,name));
  const expected=read(join(work,'reference/tools/build.sh')).match(/^artifacts=\(([^)]+)\)/m)[1].trim().split(/\s+/)
    .filter(name=>!/^counter-(?:unit-llbc|aeneas)\./.test(name));
  assert.deepEqual(readdirSync(out).sort(),expected.sort());
  return receipt;
}

function liveModule({dir,inputs,shared}) {
  const policy = join(root,'bindings.json'), source=join(inputs,'payload_enum.llbc');
  const emit=name=>{
    const file=join(dir,name+'.mjs');
    absent(pair(file));
    assert.equal(success(run(shared,[source,file,policy,'--live-payloads'],{PATH:''}),name),'');
    return file;
  };
  const js=emit('live');
  matchPair(js,emit('live-repeat'));
  const pin=load(join(root,'tools/observable_views/live_payload_bytes.json'));
  assert.deepEqual(artifacts(js).map(a=>a.sha256),[pin.js,pin.types]);
  return js;
}

async function liveCodec(context) {
  const {before,after}=context.files.payload_enum;
  const live=liveModule(context);
  const {examples,summary}=livePayload(await moduleAt(before),await moduleAt(after),await moduleAt(live));
  assert.deepEqual(summary,{pinned:11,histories:106,cuts:2225,invalid:45});
  return {examples,summary,artifacts:artifacts(live)};
}

export async function checkPackages(context) {
  const {inputs,files,dir,strict,report,work}=context;
  const prior=load(join(strict,'report.json'));
  const receipts={scanner:await scanner(context),livePayload:await liveCodec(context)};
  receipts.publicRoots=await publicRoots(context);
  const requests = loopRequests();
  assert.equal(requests.length,400);
  const nativeLoops = spawnSync(join(work,'public/native-loops'),[],
    {input:requests.map(row=>row.join(' ')).join('\n')+'\n',encoding:'utf8',timeout:30000});
  const results = success(nativeLoops,'native loop controls').trim().split('\n').map(normalizeLoopRow);
  assert.equal(results.length,requests.length);
  for (const side of ['before','after']) {
    checkAeneasLoops(await moduleAt(files['loop-proof'][side]),requests,results);
  }
  receipts.loops = requests.length;
  const generated=load(join(work,'public/generated-scalars.json'));
  for (const side of ['before','after']) {
    const profiles=generated.profiles.map(p=>({...p,file:files['generated-'+p.name][side]}));
    const manifest=save(join(dir,'generated-'+side+'.json'),{...generated,profiles});
    command('generated_scalars.mjs',manifest);
    for (const width of ['host','wasm32']) {
      const control=width==='host'?[]:[join(work,'public/control.wasm')];
      assert.equal(command('llbc_u8_switch_checks.mjs',files['bridge-'+width][side],'bridge',...control),'U8 SWITCH BRIDGE COMPLETE 256');
    }
  }
  receipts.generated={inputs:generated.inputs.length,programs:Object.keys(generated.expected).length,profiles:generated.profiles.length};
  const folder=join(dir,'counter');
  for (const id of ['counter','core','host']) {
    assert.deepEqual(artifacts(files[id].after).map(a=>a.sha256),reviewed[id==='host'?'host':'counter']);
    stage(files[id].after,join(folder,'dist'));
  }
  assert.deepEqual(report.cases.host.shared.imports,['../browser/host.mjs']);
  for (const part of ['browser','node_modules/d3-format']) cpSync(join(strict,part),join(folder,part),{recursive:true});
  receipts.counter=await checkPackage(folder);
  assert.equal(receipts.counter.bundle,prior.package.bundle);
  receipts.counter.native=command('scalar_core_parity.mjs',files.counter.before,files.core.after,join(inputs,'counter-native'));
  matchPair(files.counter.after,files.core.after);
  const guards=success(run(join(inputs,'guard-order-native'),[]),'guard native').trim().split('\n');
  assert.equal(guards.length,27);
  receipts.guardReads={};
  for (const [name,{before,after}] of Object.entries(files)) {
    if (/^guard-(?:\d|all|default|compact|readable)$/.test(name)) await checkGuardOrder(after,guards);
    if (name.startsWith('guard-')||name==='comparison-write') {
      receipts.guardReads[name]=checkGuardReads(await moduleAt(before),await moduleAt(after));
    }
    if (/^todo(?:_json_fixture)?(?:-\d)?$/.test(name)) {
      for (const program of ['todo.mjs','todo_sequences.mjs']) command(program,join(inputs,'todo-native'),after);
    }
  }
  stage(files.todo.after,join(dir,'standalone/dist'));
  for (const name of ['original','revised']) {
    const revised=name==='revised';
    const assets=['dom-checked.mjs','todo-entry.mjs'];
    if (revised) assets.push('dom-idl.mjs');
    const {before,after}=files[name];
    const legacy=legacyBundle(dirname(before),[...assets,'scalar.mjs']);
    assert.deepEqual(legacy,prior.todoPackages[name].legacy);
    const shared=bundle(dirname(after),assets);
    assert.deepEqual(report.cases[name].shared.imports,['./dom-checked.mjs']);
    const page=site(revised?root:join(inputs,name,'source'),join(dir,name,'site'),join(dirname(after),'todo-app.mjs'));
    assert.equal(page['dist/todo-app.mjs'],shared['todo-app.mjs']);
    receipts[name]={legacy,shared,page};
  }
  receipts.production={reference:production(context,'before'),shared:production(context,'after')};
  return receipts;
}
