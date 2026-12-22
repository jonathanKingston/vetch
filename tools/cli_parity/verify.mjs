// Separate, non-default companion to verify_retirement.mjs.
import assert from 'node:assert/strict';
import {copyFileSync, cpSync, mkdirSync, readdirSync} from 'node:fs';
import {extname, join, resolve} from 'node:path';
// TypeScript 7 has no compatible public JavaScript compiler API.
import ts from 'typescript-legacy-parser';
import {names as aliasesForOneRoot, checkExports} from '../export_name_checks.mjs';
import {checkGuardOrder} from '../guard_order_cases.mjs';
import {checkLlbcUnsigned} from '../llbc_unsigned_assertions.mjs';
import {absent, artifacts, Contracts, hash, load, matchPair, moduleAt, pair, read, refusal, root, run, save, success} from './checks.mjs';
import {callbacks, callbackErrors, profiles, reviewed, roots, typed} from './cases.mjs';
import {checkProfiles} from './profiles.mjs';
import {checkDom} from './dom.mjs';
import {checkPackage} from './package.mjs';
import {checkInvalid} from './invalid.mjs';

const args = process.argv.slice(2);
assert.equal(args.length, 3, 'expected FRESH_INPUTS BIN_DIR NEW_OUTPUT');
const [inputs, bin, dir] = args.map(arg=>resolve(arg));
const path = name => join(dir,name);
const input = name => join(inputs,name+'.llbc');
const prod = join(bin,'llbc-emit-js');
const reference = join(bin,'llbc-emit-js-legacy-reference');
const unit = join(bin,'scalar-unit-emit');
const isolated = join(bin,'isolated');
const config = (label, value) => save(path('manifests/'+label+'.json'),value);
const cli = name => join(root,name+'.json');
const policy = cli('counter-host-bindings');
const checked = ['--host-bindings',policy];
const types = new Contracts(dir);
const report = {inputs:{}, runs:{}, standalone:0, gaps:[]};
mkdirSync(dir);
for (const name of ['manifests','dist','browser','legacy','direct','bridge','isolated']) mkdirSync(path(name));
for (const file of ['host.mjs','main.mjs','test.html','index.html']) {
  copyFileSync(join(root,'browser',file),path('browser/'+file));
}
cpSync(join(root,'node_modules/d3-format'),path('node_modules/d3-format'),{recursive:true});
for (const file of ['scalar.mjs','scalar-add.mjs']) copyFileSync(join(inputs,file),path('legacy/'+file));
for (const file of ['typed-host-platform.mjs','host-callbacks-platform.mjs']) {
  copyFileSync(new URL(file,import.meta.url),path('legacy/'+file));
}
for (const filename of readdirSync(inputs).filter(f=>f.endsWith('.llbc'))) {
  const source = join(inputs,filename);
  const {target_information:targets} = load(source).translated;
  const wasm = filename.endsWith('-wasm32.llbc');
  assert.equal(targets.length,1);
  assert.equal(targets[0].value.target_pointer_size,wasm?4:8,filename);
  assert.equal(targets[0].key==='wasm32-unknown-unknown',wasm,filename);
  report.inputs[filename] = {sha256:hash(source), target:targets[0].key};
}

function invoke(label, executable, argv, outputs, reason) {
  assert(!Object.hasOwn(report.runs,label),label);
  const files = outputs.flatMap(pair);
  absent(files);
  const result = run(executable,argv);
  // Replay every opt-in operation in a separate crate that has no legacy
  // printer or CLI dispatch. A different rejection is a regression too.
  if (executable===prod && argv[0]==='--shared') {
    const copies = outputs.map((file,i)=>path('isolated/'+label.replace('/','-')+'-'+i+extname(file)));
    absent(copies.flatMap(pair));
    const replay = run(isolated,argv.map(a=>outputs.includes(a)?copies[outputs.indexOf(a)]:a),{PATH:''});
    if (reason) {
      refusal(replay,label+' standalone','LLBC emission failed: '+reason,copies.flatMap(pair));
    } else {
      assert.equal(success(replay,label+' standalone'),'');
      assert.equal(replay.stderr,'');
      copies.forEach((js,i)=>matchPair(js,outputs[i]));
    }
    report.standalone++;
  }
  const entry = {command:executable===reference?'llbc-emit-js-legacy-reference':executable===prod?'llbc-emit-js':'scalar-unit-emit',
    arguments:argv.map(v=>v.replace(dir+'/', '').replace(inputs+'/', 'inputs/').replace(root,''))};
  report.runs[label] = entry;
  if (reason) {
    const prefix = executable===unit ? 'scalar unit refused: ' : 'LLBC emission failed: ';
    refusal(result,label,prefix+reason,files);
    entry.refused = reason;
    return;
  }
  assert.equal(success(result,label),'');
  assert.equal(result.stderr,'',label);
  entry.outputs = outputs.map(artifacts);
  return outputs[0];
}
function old(id, source, bindings, reason, js=path('legacy/'+id+'.mjs')) {
  return invoke('legacy/'+id,reference,[source,js,bindings],[js],reason);
}
function direct(id, source, selected, {rename={},flags=[],reason,output,manifest}={}) {
  const spec = {roots:selected,exports:selected.map((name,i)=>({name:Object.hasOwn(rename,name)?rename[name]:name,function:i})),
    boundary:'checked_rust_scalars'};
  if (manifest) assert.deepEqual(load(manifest),spec);
  else manifest = config('unit-'+id,spec);
  const js = output ?? path('direct/'+id+'.mjs');
  return invoke('direct/'+id,unit,['llbc',source,manifest,js,...flags],[js],reason);
}
function bridge(id, source, bindings, reason, flags=[], js=path('bridge/'+id+'.mjs')) {
  return invoke('bridge/'+id,prod,['--shared',source,js,bindings,...flags],[js],reason);
}
const identity = names => Object.fromEntries(names.map(n=>[n,n]));
async function compare(a,b,names) {
  const left = await types.surface(a,names);
  const right = await types.surface(b,names);
  types.compare(left,right,identity(names));
}
const command = (script,...args) => console.log(success(run(process.execPath,[join(root,'tools',script),...args]),script).trim());
const profileGap = 'unsupported shared output profile';
const unknown = (key, line, column) => 'shared bindings JSON: unknown field `'+key+
  '`, expected one of `exports`, `imports`, `export_only`, `owned_collections`, `checked_add_only`, `readable_locals`, `compact_locals`, `scalar_core_root`, `host_signatures`, `callback_state` at line '+line+' column '+column;
const unused = 'unused shared rename, import or host authority';
const storage = 'storage plan refuses public or returned references';
const combined = cli('bindings');
const counter = input('counter');
const host = input('host');
const rename = {update_count:'update'};
assert.deepEqual(load(combined),{exports:rename,imports:load(policy).imports});
const projected = config('counter',{exports:rename});
const before = old('counter',counter,combined);
const hostBefore = old('host',host,combined);
const counterDirect = direct('counter',counter,roots.counter,{rename,manifest:cli('shared-llbc-counter')});
const hostDirect = direct('host',host,roots.host,{flags:checked});
const counterJs = path('dist/counter.mjs');
const hostJs = path('dist/host.mjs');
invoke('package',prod,['--shared',counter,counterJs,combined,'--with',host,hostJs,...checked],[counterJs,hostJs]);
assert.deepEqual(readdirSync(path('dist')).sort(),['counter.d.mts','counter.mjs','host.d.mts','host.mjs']);
for (const [name,js,reference,legacy,names] of [
  ['counter',counterJs,counterDirect,before,['update','update_mut']],['host',hostJs,hostDirect,hostBefore,roots.host],
]) {
  matchPair(js,reference);
  assert.deepEqual(artifacts(js).map(a=>a.sha256),reviewed[name]);
  assert.notEqual(hash(js),hash(legacy));
  await compare(legacy,js,names);
}
matchPair(bridge('counter',counter,projected),counterJs);
const render = bridge('render',host,config('render',{imports:load(combined).imports,export_only:['render']}),null,checked);
matchPair(render,direct('render',host,['render'],{flags:checked}));
types.compare(await types.surface(hostBefore,roots.host),await types.surface(render,['render']),{render:'render'});
for (const [file,label] of [[hostBefore,'old'],[hostJs,'whole'],[render,'root-render']]) {
  copyFileSync(file,path('legacy/host.'+label+'.mjs'));
}
command('verify_counter_host.mjs',path('legacy'));
command('scalar_core_parity.mjs',before,counterJs,join(inputs,'counter-native'));
const hybrid = old('core',counter,cli('core-counter-bindings'));
await compare(hybrid,counterJs,['update','update_mut']);
bridge('core',counter,cli('core-counter-bindings'),profileGap);
report.gaps.push('canonical counter-core uses two shared roots, without hybrid emission');

// Keyword export names are valid JS aliases. The legacy declaration printer
// produces TS1359. Compare each alias to the valid original declaration.
const aliasFile = path('direct/alias.mjs');
invoke('direct/alias',unit,['llbc',counter,cli('scalar-counter-unit'),aliasFile],[aliasFile]);
await compare(before,aliasFile,['update','update_mut']);
assert.notEqual(hash(aliasFile),hash(counterJs),'the one-root alias cannot stand in for update_mut');
const allAliases = path('direct/all-aliases.mjs');
const aliasConfig = config('all-aliases',{roots:['update_count'],boundary:'checked_rust_scalars',
  exports:aliasesForOneRoot.map(name=>({name,function:0}))});
invoke('direct/all-aliases',unit,['llbc',counter,aliasConfig,allAliases],[allAliases]);
checkExports(await moduleAt(allAliases),(await moduleAt(before)).update);
const aliasType = await types.surface(allAliases,aliasesForOneRoot);
const oldType = await types.surface(before,['update','update_mut']);
for (const name of aliasesForOneRoot) types.compare(oldType,aliasType,{update:name});

const aliases = {update_count:'default',update_mut:'class'};
const keywords = config('keywords',{exports:aliases});
const keywordOld = old('keywords',counter,keywords);
const decl = pair(keywordOld)[1];
const diagnostics = ts.createSourceFile(decl,read(decl),ts.ScriptTarget.ES2024).parseDiagnostics;
assert.deepEqual(diagnostics.filter(d=>d.code===1359).map(d=>read(decl).slice(d.start,d.start+d.length)),['default','class']);
report.gaps.push('legacy keyword declaration TS1359');
const keywordJs = bridge('keywords',counter,keywords);
matchPair(keywordJs,direct('keywords',counter,roots.counter,{rename:aliases}));
types.compare(await types.surface(before,['update','update_mut']),await types.surface(keywordJs,['default','class']),
  {update:'default',update_mut:'class'});
for (const file of [keywordOld,keywordJs]) {
  const api = await moduleAt(file);
  assert.deepEqual(Object.keys(api),['class','default']);
  for (const key of ['default','class']) {
    assert.equal(api[key](9,true),10);
    assert(Object.is(api[key](-0,false),-0));
    assert.throws(()=>api[key](0,1),TypeError);
  }
}

const records = input('record_value_fixture');
const flatOnly = config('flat-only',{});
old('nested',records,flatOnly,'snapshot: record fields must be u32, i32, f64, bool or enums');
bridge('nested',records,flatOnly,'unsupported shared record layout');
for (const selected of [['snapshot','empty'],['rewrite']]) {
  const id = selected[0];
  const bindings = config(id,{owned_collections:true,export_only:selected});
  const js = bridge(id,records,bindings);
  matchPair(js,direct(id,records,selected));
  const legacy = old(id,records,bindings);
  await compare(legacy,js,selected);
  for (const choose of [true,false]) {
    const value = (await moduleAt(js))[id](1,true,choose);
    assert.deepEqual(value,(await moduleAt(legacy))[id](1,true,choose));
    const saved = value.alias.count;
    value.before.count = 77;
    assert.equal(value.alias.count,saved);
  }
}

const empty = config('plain',{});
for (const profile of ['host','wasm32']) {
  const name = 'index-'+profile;
  const js = bridge(name,input(name),empty);
  matchPair(js,direct(name,input(name),['read_byte']));
  const legacy = old(name,input(name),empty);
  await compare(legacy,js,['read_byte']);
  for (const file of [legacy,js]) {
    const {read_byte} = await moduleAt(file);
    assert.equal(read_byte(Uint8Array.of(255),0),255);
    assert.throws(()=>read_byte(Uint8Array.of(1),1),/^Error: Rust panic$/);
    assert.throws(()=>read_byte(null,-1),TypeError);
  }
  const word = 'unsigned-'+profile;
  old(word,input(word),empty,'size: public inputs must be u32, i32, f64 or bool');
  bridge(word,input(word),empty,'unsupported shared public signature');
  const wide = direct(word,input(word),roots.unsigned);
  const type = await types.surface(wide,roots.unsigned);
  const width = profile==='host' ? 'number | bigint' : 'number';
  types.lines.push('type Width'+type+' = Assert<Equal<'+type+'["size"], (x: '+width+') => '+width+'>>;');
  checkLlbcUnsigned(await moduleAt(wide),profile==='host'?64:32);
  const scanner = 'scanner-'+profile;
  const baseline = old(scanner,input(scanner),cli('scanner-bindings'));
  bridge(scanner,input(scanner),cli('scanner-bindings'),profileGap);
  const raw = direct(scanner,input(scanner),['scan'],{manifest:cli('scanner-scalar-unit')});
  const ordinary = old(scanner+'-ordinary',input(scanner),empty);
  const candidate = bridge(scanner+'-ordinary',input(scanner),empty);
  matchPair(candidate,raw);
  await compare(ordinary,candidate,['scan']);
  await compare(baseline,raw,['scan']);
  for (const file of [baseline,raw]) {
    const {scan} = await moduleAt(file);
    assert.deepEqual(scan(new TextEncoder().encode('# one\n# two'),0,0),{phase:2,headings:2});
    assert.throws(()=>scan(Uint8Array.of(35,32),0,0xffffffff),/^Error: Rust panic$/);
  }
}
report.gaps.push('legacy unsigned public ABI','canonical scanner retains the shared source size and spelling');

const guard = input('guard_order');
const remap = {other_slice:'for',comparison_order:'saved'};
const selected = ['other_slice','comparison_order'];
const selectedConfig = config('remapped',{exports:remap,export_only:[...selected].reverse()});
const selectedJs = bridge('remapped',guard,selectedConfig);
matchPair(selectedJs,direct('remapped',guard,selected,{rename:remap}));
types.compare(await types.surface(old('guard-all',guard,empty),roots.guard_order),
  await types.surface(selectedJs,Object.values(remap)),remap);
const selectedApi = await moduleAt(selectedJs);
assert.equal(selectedApi.for(Uint8Array.of(0),Uint8Array.of(10)),1);
assert.equal(selectedApi.saved(0),1);
assert.throws(()=>selectedApi.saved(0xffffffff),/^Error: Rust panic$/);
const native = success(run(join(inputs,'guard-order-native'),[]),'guard order').trim().split('\n');
assert.equal(native.length,27);
const guardJs = direct('guard',guard,roots.guard_order);
await checkGuardOrder(guardJs,native);
const add = input('checked_add');
const addJs = direct('addition',add,['checked_add']);
command('checked_add.mjs',addJs);
const todo = input('todo');
const json = input('todo_json_fixture');
const noHosts = config('todo-no-hosts',{imports:{},host_signatures:{}});
for (const name of ['todo','todo_json_fixture']) {
  // The flagless unit command selects the standalone external route.
  matchPair(direct(name,input(name),roots[name]),direct(name+'-views',input(name),roots[name],
    {flags:['--host-bindings',noHosts,'--wire-views','--external-views']}));
  bridge(name,input(name),cli('todo-bindings'),profileGap);
  await types.surface(old(name,input(name),cli('todo-bindings')),roots[name]);
}
const nonAdd = 'add-only runtime requested for a non-add scalar operation';
for (const [i,profile] of profiles.entries()) {
  const bindings = config('profile-'+i,profile);
  const checkedAdd = old('add-'+i,add,bindings);
  await compare(checkedAdd,addJs,['checked_add']);
  const {checked_add} = await moduleAt(checkedAdd);
  assert.equal(checked_add(2,3),5);
  assert.throws(()=>checked_add(0xffffffff,1),/^Error: Rust panic$/);
  const bridged = bridge('add-'+i,add,bindings,i ? profileGap : null);
  if (!i) matchPair(bridged,addJs);
  const withOwned = config('owned-'+i,{owned_collections:true,...profile});
  const refused = profile.checked_add_only ? 'restore: '+nonAdd : null;
  for (const [name,source] of [['todo',todo],['todo_json_fixture',json]]) {
    const legacy = old(name+'-'+i,source,withOwned,refused);
    if (!refused) await types.surface(legacy,roots[name]);
    bridge(name+'-'+i,source,withOwned,i ? profileGap : name==='todo'?storage:'expected crate-level public root');
  }
  if (!profile.checked_add_only) {
    const baseline = old('guard-'+i,guard,bindings);
    await compare(baseline,guardJs,roots.guard_order);
    await checkGuardOrder(baseline,native);
    const result = bridge('guard-'+i,guard,bindings,i ? profileGap : null);
    if (!i) matchPair(result,guardJs);
  }
}
old('subtraction',counter,config('subtraction',{checked_add_only:true}),'update_count: '+nonAdd);
bridge('subtraction',counter,path('manifests/subtraction.json'),profileGap);
report.gaps.push('canonical output has no legacy runtime or local spelling','nested JSON roots require a direct unit manifest');

// Legacy authority is passed unchanged to the unit CLI. A refusal in one
// mode must not cover the result of an independently requested mode.
const cb = input('host_callbacks');
const query = input('typed_host');
const authorityGap = 'explicit external host authority required';
for (const [name,source,table,blocked,external] of [
  ['host_callbacks',cb,callbacks,storage,'registration requires the original fresh state constructor'],
  ['typed_host',query,typed,'scalar Core refuses statement/effect','external ABI requires an exported witnessed mutable record root'],
]) {
  for (const compact of [false,true]) {
    const id = name+'-'+compact;
    const bindings = config(id,{...table,readable_locals:compact,compact_locals:compact});
    const js = old(id,source,bindings);
    await types.surface(js,roots[name]);
    const api = await moduleAt(js);
    if (source===cb) {
      const {handlers} = await moduleAt(path('legacy/host-callbacks-platform.mjs'));
      handlers.length=0;
      const app = api.mount();
      const [click,tick] = handlers;
      assert.deepEqual(app.handles.map(api.handle),[1,2]);
      click(app,{raw:7}); click(app,{raw:9}); tick(app);
      assert.throws(()=>click(app,7),/Invalid Rust value/);
      assert.throws(()=>tick(null),/Invalid Rust value/);
      assert.deepEqual([app.clicks,app.last,app.ticks],[2,9,1]);
    } else {
      const {marks,setFailure} = await moduleAt(path('legacy/typed-host-platform.mjs'));
      assert.deepEqual([api.find(0),api.find(1),api.find(2)],[null,{value:null},{value:{value:'café'}}]);
      assert.throws(()=>api.absent({value:false}),/Invalid Rust value/);
      assert.deepEqual(api.evaluation_order(),[8,9]);
      assert.deepEqual(marks.splice(0),[7,8,9]);
      const token = {};
      setFailure(token);
      assert.throws(api.evaluation_order,e=>e===token);
      assert.deepEqual(marks.splice(0),[7,8]);
      setFailure(null);
    }
    const flags = ['--host-bindings',bindings];
    direct(id,source,roots[name],{flags,reason:blocked});
    direct(id+'-external',source,roots[name],{flags:[...flags,'--wire-views','--external-views'],reason:external});
    bridge(id,source,bindings,authorityGap);
    bridge(id+'-self-authorized',source,bindings,'unapproved external host table',
      ['--canonical-output',...flags,'--wire-views','--external-views']);
  }
}
for (const [id,change,legacy,reason] of callbackErrors) {
  const copy = structuredClone(callbacks);
  change(copy);
  const bindings = config(id,copy);
  old(id,cb,bindings,legacy);
  direct(id,cb,roots.host_callbacks,{flags:['--host-bindings',bindings],reason});
}
const wrong = structuredClone(typed);
wrong.host_signatures.query_value[0]=['bool'];
const badType = config('wrong-type',wrong);
old('wrong-type',query,badType,'find: host signature disagrees with checked bindings for "query_value"');
direct('wrong-type',query,roots.typed_host,{flags:['--host-bindings',badType],
  reason:'host schema disagrees with authorized capability: query_value'});
old('closure',input('closure_callback'),combined,'mount: closures are outside the subset; pass a named fn as a host callback');
direct('closure',input('closure_callback'),['mount'],{reason:'closure requires a builtin tuple of scalars'});
bridge('closure',input('closure_callback'),combined,'explicit checked host authority required');
report.gaps.push('legacy named callback and typed Option host fixtures');

await checkInvalid({counter,host,combined,projected,policy,prod,reference,unit,config,old,direct,bridge,invoke,
  path,types,unknown,unused,report});
report.profiles = await checkProfiles({inputs,input,path,cli,config,old,direct,bridge,compare,command,
  prod,isolated,invoke,types,storage,unused,authorityGap});
report.todoPackages = await checkDom({inputs,bin,path,config,old,direct,bridge,compare,authorityGap,storage});

// Exercise the three-argument compiler independently of the explicit adapter.
// Default collection inference must reproduce the checked shared artifacts.
mkdirSync(path('compiler'));
function compile(id, source, reason) {
  const js = path('compiler/'+id+'.mjs');
  return invoke('compiler/'+id,prod,[source,js,path('manifests/'+id+'.json')],[js],reason);
}
matchPair(compile('unowned',todo),path('direct/todo.mjs'));
matchPair(compile('numeric',input('result_try')),path('direct/result_try.mjs'));
// A rename of a real, filtered declaration is inert. Unknown names still fail.
const filtered = direct('filtered',counter,['update_count']);
for (const id of ['excluded','unused-rename']) matchPair(compile(id,counter),filtered);
await types.surface(filtered,['update_count']);
const {update_count} = await moduleAt(filtered);
for (const line of success(run(join(inputs,'counter-native'),[]),'native counter').trim().split('\n')) {
  const [count,up,expected] = line.split(' ');
  assert.equal(update_count(+count,up==='true'),+expected);
}
compile('unknown',counter,unused);
compile('partial',counter,'missing public selection');
compile('render',host,'no reviewed host authority for these bindings');

types.check();
report.package = await checkPackage(dir);
// Reproduce #217's input layout and regenerate the complete source certificate.
// Kernel rechecking against CounterSpec stays in the pinned integration build.
const proof = path('certificate');
mkdirSync(join(proof,'proof/generated'),{recursive:true});
mkdirSync(join(proof,'dist'));
const entry = 'counter-shared-llbc.mjs';
const candidate = join(proof,'dist',entry);
copyFileSync(counterJs,candidate);
assert.equal(hash(candidate),reviewed.counter[0]);
const certificate = join(proof,'proof/generated/SharedLlbcCounterArtifact.lean');
const generated = run('lean',['-j1','-DwarningAsError=true','--run','proof/ValidateCounterJsMain.lean',
  'SharedLlbcCounterArtifact',certificate,entry,entry,candidate,'../../dist/'+entry],
  {LEAN_PATH:inputs});
assert.equal(success(generated,'#217 regeneration'),'Counter JavaScript parsed; generated certificate requires kernel checking.\n');
assert.equal(hash(certificate),'0b778f4f8c891b519e75c57bf4009086aa52d726696f4bb53f715a5a648b218c');
report.regeneratedCertificate = hash(certificate);
for (const [name,receipt] of Object.entries(report.inputs)) assert.equal(hash(join(inputs,name)),receipt.sha256);
report.bindings = Object.fromEntries(['bindings','core-counter-bindings','counter-host-bindings','scanner-bindings',
  'todo-bindings','shared-llbc-counter','scalar-counter-unit','scanner-scalar-unit','package-lock'].map(name=>[name,hash(cli(name))]));
report.manifests = Object.fromEntries(readdirSync(path('manifests')).map(f=>[f,hash(path('manifests/'+f))]));
report.binaries = {production:hash(prod),reference:hash(reference),unit:hash(unit),isolated:hash(isolated)};
report.contracts = hash(path('contracts.mts'));
report.controls = Object.fromEntries(readdirSync(dir).filter(f=>f.endsWith('.llbc')).map(f=>[f,hash(path(f))]));
report.runtime = Object.fromEntries(['scalar.mjs','scalar-add.mjs','counter-native','guard-order-native','scanner-native','todo-native']
  .map(f=>[f,hash(join(inputs,f))]));
const runs = Object.values(report.runs);
report.summary = {emitted:runs.filter(r=>r.outputs).length,refused:runs.filter(r=>r.refused).length};
save(path('report.json'),report);
console.log('CLI audit',report.summary,report.standalone,'isolated replays, remaining gaps',report.gaps);
