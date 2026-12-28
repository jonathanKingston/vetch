// Opt-in production requests with the shared backend's canonical spelling.
import assert from 'node:assert/strict';
import {spawnSync} from 'node:child_process';
import {createHash} from 'node:crypto';
import {copyFileSync, mkdirSync, readdirSync} from 'node:fs';
import {join} from 'node:path';
// TypeScript 7 has no compatible public JavaScript compiler API.
import ts from 'typescript-legacy-parser';
import {checkGuardOrder} from '../guard_order_cases.mjs';
import {scannerCases, observeScanner, checkScannerBoundary, checkScannerChangingLength} from '../scanner_unit_cases.mjs';
import {profiles, roots, reviewed, usage} from './cases.mjs';
import {absent, artifacts, hash, load, matchPair, moduleAt, pair, read, refusal, root, run, save, success} from './checks.mjs';

const canonical = ['--canonical-output'];
const views = policy => ['--host-bindings',policy,'--wire-views','--external-views'];
const owned = ['--owned-payloads'];
const special = 'expected a single owned module without add-only or hybrid options';
const notAdd = 'add-only profile refuses non-add operation';

function imports(file) {
  const tree = ts.createSourceFile(file,read(file),ts.ScriptTarget.ES2024);
  assert.deepEqual(tree.parseDiagnostics,[]);
  return tree.statements.filter(ts.isImportDeclaration).map(s=>s.moduleSpecifier.text);
}

function contents(dir,names) {
  assert.deepEqual(readdirSync(dir).sort(),[...names].sort());
  return Object.fromEntries(names.map(name=>[name,hash(join(dir,name))]));
}

// The legacy scanner may differ from the frozen bytes only at the private
// function declaration and the local side of its unchanged public export.
export function checkLegacyScanner(file) {
  const source = read(file);
  const tree = ts.createSourceFile(file,source,ts.ScriptTarget.ES2024,true);
  assert.deepEqual(tree.parseDiagnostics,[]);
  const uses = [];
  function visit(node) {
    if (ts.isIdentifier(node) && node.getText(tree) === '$f_scan') uses.push(node);
    ts.forEachChild(node,visit);
  }
  visit(tree);
  assert.equal(uses.length,2);
  const [decl,ref] = uses;
  assert(ts.isFunctionDeclaration(decl.parent) && decl.parent.name === decl);
  assert(ts.isExportSpecifier(ref.parent) && ref.parent.propertyName === ref && ref.parent.name.text === 'scan');
  const frozen = source.slice(0,decl.getStart(tree)) + '$rust_scan' +
    source.slice(decl.end,ref.getStart(tree)) + '$rust_scan' + source.slice(ref.end);
  assert.equal(createHash('sha256').update(frozen).digest('hex'),'6119d910169423da293418b9bb1601edc86a2a1df9b394a1f6cd31b038394c61');
  assert.equal(hash(file),'5f8ff256d36ed4e212f37d12bd1649477d70f88d95bb955b6c14d18bff37e706');
}

async function scanners({inputs,path,cli,input,old,bridge,compare}) {
  const cases = scannerCases();
  const stdin = cases.map(({phase,headings,chunks})=>
    [phase,headings,...chunks.map(c=>Buffer.from(c).toString('hex')||'-')].join(' ')).join('\n')+'\n';
  const oracle = spawnSync(join(inputs,'scanner-native'),[],{input:stdin,encoding:'utf8',timeout:60000});
  const expected = success(oracle,'native scanner').trimEnd().split('\n');
  assert.equal(expected.length,cases.length);
  const result = {histories:cases.length};
  for (const width of ['host','wasm32']) {
    const id = 'scanner-'+width;
    const legacy = path(id+'/legacy/dist');
    const shared = path(id+'/bridge/dist');
    for (const dir of [legacy,shared]) mkdirSync(dir,{recursive:true});
    copyFileSync(join(inputs,'scalar-add.mjs'),join(legacy,'scalar-add.mjs'));
    const source = input(id);
    const config = cli('scanner-bindings');
    const before = old(id+'-dist',source,config,null,join(legacy,'scanner.mjs'));
    const after = bridge(id+'-dist',source,config,null,canonical,join(shared,'scanner.mjs'));
    matchPair(before,path('legacy/'+id+'.mjs'));
    matchPair(after,path('direct/'+id+'.mjs'));
    checkLegacyScanner(before);
    assert.equal(hash(after),'54528cbcf1e94df40aa825f41005d5ded3db3cddca57c801de7df15275c74f66');
    assert.deepEqual(imports(before),['./scalar-add.mjs']);
    assert.deepEqual(imports(after),[]);
    await compare(before,after,['scan']);
    const {scan} = await moduleAt(after);
    const {scan:original} = await moduleAt(before);
    for (const fn of [scan,original]) {
      for (const [i,c] of cases.entries()) assert.equal(observeScanner(fn,c),expected[i],id+' history '+i);
      checkScannerBoundary(fn,assert);
    }
    const files = ['scanner.mjs','scanner.d.mts'];
    result[width] = {legacy:contents(legacy,[...files,'scalar-add.mjs']),canonical:contents(shared,files),
      bytes:artifacts(after)[0].bytes,changingLengths:checkScannerChangingLength(scan,original,assert)};
  }
  assert.deepEqual(result.host,result.wasm32);
  return result;
}

async function counter({path,cli,input,config,old,direct,bridge,compare,invoke,prod,types}) {
  const source = input('counter');
  const core = bridge('counter-core',source,cli('core-counter-bindings'),null,canonical);
  matchPair(core,path('dist/counter.mjs'));
  assert.deepEqual(artifacts(core).map(f=>f.sha256),reviewed.counter);
  assert.notEqual(hash(core),hash(path('legacy/core.mjs')));
  await compare(path('legacy/core.mjs'),core,['update','update_mut']);
  const host = input('host');
  const policy = ['--host-bindings',cli('counter-host-bindings')];
  const counter = path('bridge/counter-readable.mjs');
  const paired = path('bridge/host.mjs');
  const binding = config('paired',{...load(cli('bindings')),readable_locals:true,compact_locals:true});
  invoke('canonical-pair',prod,['--shared',source,counter,binding,...canonical,'--with',host,paired,...policy],[counter,paired]);
  matchPair(counter,core);
  matchPair(paired,path('dist/host.mjs'));
  assert(imports(paired).length>0);
  assert.deepEqual([...new Set(imports(paired))],['../browser/host.mjs']);
  await compare(path('legacy/host.mjs'),paired,roots.host);
  const keyword = bridge('reserved-host',host,config('reserved-host',{imports:load(binding).imports,
    readable_locals:true,export_only:['render'],exports:{render:'await'}}),null,[...canonical,...policy]);
  types.compare(await types.surface(paired,roots.host),await types.surface(keyword,['await']),{render:'await'});
  const aliases = bridge('reserved-core',source,config('reserved-core',{...load(cli('core-counter-bindings')),
    exports:{update_count:'default',update_mut:'class'}}),null,canonical);
  matchPair(aliases,path('bridge/keywords.mjs'));
  const fixture = input('scalar-fixture');
  const request = config('adjust',{scalar_core_root:'adjust'});
  const adjusted = bridge('adjust',fixture,request,null,canonical);
  matchPair(adjusted,direct('adjust',fixture,['adjust']));
  await compare(old('adjust',fixture,request),adjusted,['adjust']);
  const reference = config('reference-core',{scalar_core_root:'update_mut'});
  old('reference-core',source,reference,'update_mut: unknown LLBC record identity');
  bridge('reference-core',source,reference,'unknown LLBC record identity',canonical);
  const signed = config('signed-core',{scalar_core_root:'add_i32'});
  const reason = 'legacy scalar Core supports only u32/bool/unit';
  old('signed-core',input('signed_float'),signed,'add_i32: '+reason);
  bridge('signed-core',input('signed_float'),signed,reason,canonical);
  return {core:artifacts(core),host:artifacts(paired)};
}

async function variants({inputs,path,input,config,bridge,old,compare}) {
  const native = success(run(join(inputs,'guard-order-native'),[]),'guard traces').trim().split('\n');
  assert.equal(native.length,27);
  for (const [i,profile] of profiles.entries()) {
    const table = path('manifests/profile-'+i+'.json');
    assert.deepEqual(load(table),profile);
    for (const [name,id,direct] of [['checked_add','add','addition'],['guard_order','guard','guard']]) {
      const before = name==='guard_order' && profile.checked_add_only
        ? old(id+'-'+i,input(name),table) : path('legacy/'+id+'-'+i+'.mjs');
      assert.deepEqual(imports(before),[profile.checked_add_only?'./scalar-add.mjs':'./scalar.mjs']);
      const after = bridge(id+'-canonical-'+i,input(name),table,null,canonical);
      assert.deepEqual(imports(after),[]);
      matchPair(after,path('direct/'+direct+'.mjs'));
      await compare(before,after,roots[name]??['checked_add']);
      if (name==='guard_order') await checkGuardOrder(after,native);
    }
    if (profile.checked_add_only) {
      bridge('non-add-'+i,input('counter'),table,notAdd,canonical);
      bridge('non-add-fixture-'+i,input('scalar-fixture'),table,notAdd,canonical);
    }
  }
  const readable = config('readable',{readable_locals:true});
  const compact = config('compact',{compact_locals:true});
  for (const [label,binding] of [['readable',readable],['compact',compact]]) {
    const js = bridge('scanner-'+label,input('scanner-host'),binding,null,canonical);
    matchPair(js,path('direct/scanner-host.mjs'));
    const before = old('scanner-'+label,input('scanner-host'),binding);
    await compare(before,js,['scan']);
    assert.deepEqual(imports(before),['./scalar.mjs']);
  }
}

async function standalone({inputs,input,path,cli,config,direct,bridge,command,compare,storage}) {
  mkdirSync(path('bridge/standalone/dist'),{recursive:true});
  const policy = config('no-hosts',{imports:{},host_signatures:{}});
  const external = views(policy);
  const flags = [...canonical,...external];
  for (const name of ['todo','todo_json_fixture']) {
    const source = input(name);
    const directJs = direct(name+'-external',source,roots[name],{flags:external});
    await compare(path('legacy/'+name+'.mjs'),directJs,roots[name]);
    const nested = name!=='todo';
    const reason = nested?'expected crate-level public root':null;
    const bindings = cli('todo-bindings');
    bridge(name+'-canonical',source,bindings,reason??storage,canonical);
    const js = bridge(name+'-live',source,bindings,reason,flags,nested?undefined:path('bridge/standalone/dist/todo.mjs'));
    if (!nested) {
      matchPair(js,directJs);
      contents(path('bridge/standalone/dist'),['todo.mjs','todo.d.mts']);
      await compare(path('legacy/todo.mjs'),js,roots.todo);
      const native = join(inputs,'todo-native');
      for (const program of ['todo.mjs','todo_sequences.mjs']) command(program,native,js);
    } else command('todo_json.mjs',directJs);
    for (const [i,profile] of profiles.entries()) {
      const table = path('manifests/owned-'+i+'.json');
      const result = bridge(name+'-live-'+i,source,table,profile.checked_add_only?special:reason,flags);
      if (result) matchPair(result,directJs);
    }
  }
  const source = input('todo');
  const bindings = cli('todo-bindings');
  bridge('live-empty-policy',source,bindings,'unhosted external views require an empty host table',
    [...canonical,...views(config('blank',{}))]);
  bridge('live-extra-host',source,bindings,'unhosted external views require an empty host table',
    [...canonical,...views(config('extra-host',{imports:{f:['./f.mjs','f']},host_signatures:{f:[[],'unit']}}))]);
  bridge('live-constructor',source,config('live-constructor',{owned_collections:true,export_only:['new_model']}),
    'external ABI requires an exported witnessed mutable record root',flags);
  bridge('live-private',source,config('live-private',{owned_collections:true,export_only:['add','new_model']}),
    'missing public selection',flags);
  bridge('live-unowned',source,config('unowned',{}),special,flags);
  bridge('live-no-authority',source,bindings,usage,[...canonical,'--wire-views','--external-views']);
  bridge('live-no-wire',source,bindings,usage,[...canonical,'--host-bindings',policy,'--external-views']);
  bridge('live-no-external',source,bindings,usage,[...canonical,'--host-bindings',policy,'--wire-views']);
  bridge('live-mixed',source,bindings,usage,[...flags,...owned]);
}

// Reuse the independent #213 export inventory without modifying its cases.
// Read the old declaration order for the direct unit reference only. Surface
// checks still fail for a missing key, extra key, duplicate or invalid type.
async function integrated({path,cli,input,config,old,direct,bridge,compare,unused}) {
  const inventory = load(join(root,'tools/retirement.json'));
  const payloads = ['payload_enum','result_try','try_from_enum'];
  const ordinary = ['signed_float','bit_ops','wrapping_checked','generics','branching','numeric_enum'];
  const files = {};
  const plain = config('numeric',{readable_locals:true});
  const compact = config('payloads',{readable_locals:true,compact_locals:true,owned_collections:true});
  for (const name of [...ordinary,...payloads]) {
    const source = input(name);
    const payload = payloads.includes(name);
    const flags = payload?owned:[];
    const bindings = payload?compact:plain;
    const before = old(name,source,cli('bindings'));
    const names = [...read(pair(before)[1]).matchAll(/^export function (\w+)\(/gm)].map(x=>x[1]);
    assert.deepEqual([...names].sort(),Object.values(inventory[name]).flat().filter(n=>n!=='$module').sort());
    const raw = direct(name,source,names,{flags});
    const after = bridge(name,source,bindings,null,[...canonical,...flags]);
    matchPair(after,raw);
    await compare(before,after,names);
    files[name] = {exports:names.length,artifacts:artifacts(after)};
    if (name==='result_try') {
      // guarded copies (). Its built-in Copy parent must identify the
      // generated positive Clone implementation for the same tuple.
      const doc = load(source);
      const {trait_impls,trait_decls,fun_decls} = doc.translated;
      const clones = trait_impls.map(slot=>slot.Ok).filter(impl=>
        impl?.src==='Builtin' && trait_decls[impl.impl_trait.id].Ok.item_meta.lang_item==='Clone' &&
        impl.impl_trait.generics.types[0].Untagged.Adt?.builtin==='Tuple');
      assert.equal(clones.length,1);
      assert.equal(clones[0].is_negative,false);
      clones[0].is_negative=true;
      const guard = fun_decls.find(slot=>slot.Ok?.item_meta.name.Untagged.elem.Ident?.[0]==='guarded').Ok;
      const altered = save(path('manifests/negative-clone.llbc'),JSON.stringify(doc));
      direct('negative-clone',altered,names,{flags,
        reason:'payload function '+guard.def_id+': invalid generated Clone metadata'});
    }
  }
  const compactOld = old('try_from_enum_compact',input('try_from_enum'),compact);
  await compare(compactOld,path('bridge/try_from_enum.mjs'),['classify','remapped']);
  bridge('implicit-payload',input('result_try'),compact,'scalar Core refuses generic calls',canonical);
  bridge('owned-host',input('host'),compact,'owned payloads require an unhosted module',[...canonical,...owned]);
  bridge('owned-no-collections',input('result_try'),plain,special,[...canonical,...owned]);
  bridge('reserved-payload',input('payload_enum'),config('reserved-payload',{
    owned_collections:true,exports:{shape:'class'}}),'unsupported payload export binding',[...canonical,...owned]);
  bridge('unrelated-common',input('signed_float'),cli('bindings'),unused,canonical);
  return files;
}

function invalid({input,path,cli,config,bridge,unused,authorityGap}) {
  const source = input('counter');
  const missing = 'scalar Core root must be a selected public function';
  const invalidName = 'invalid or duplicate JS export';
  for (const [id,value,reason] of [
    ['missing-core',{scalar_core_root:'unknown'},missing],
    ['excluded-core',{scalar_core_root:'update_count',export_only:['update_mut']},missing],
    ['hybrid-add',{scalar_core_root:'update_count',checked_add_only:true},'add-only requires a complete unhosted module'],
    ['partial-add',{export_only:['update_count'],checked_add_only:true},'add-only requires a complete unhosted module'],
    ['partial-core',{export_only:['update_count','missing'],scalar_core_root:'update_count'},'missing public selection'],
    ['alias-clash',{exports:{update_count:'for',update_mut:'for'}},invalidName],
    ['dynamic-import',{exports:{update_count:'then'}},'unsafe then export for dynamic import'],
    ['private-spelling',{exports:{update_count:'$Export0'}},invalidName],
    ['unused-rename',{export_only:['update_count'],exports:{update_mut:'class'}},unused],
    ['empty-signatures',{host_signatures:{}},authorityGap],
    ['null-root','{"scalar_core_root":null}','shared bindings JSON: invalid type: null, expected a string at line 1 column 24'],
    ['null-state','{"callback_state":null}','shared bindings JSON: invalid type: null, expected a string at line 1 column 22'],
    ['null-signatures','{"host_signatures":null}',
      'shared bindings JSON: invalid type: null, expected a table of unique symbols at line 1 column 23'],
    ['duplicate-signatures','{"host_signatures":{"x":[[],"unit"],"x":[[],"unit"]}}',
      'shared bindings JSON: duplicate binding symbol at line 1 column 52'],
    ['duplicate-imports','{"imports":{"a":["./a.mjs","a"],"a":["./a.mjs","a"]}}',
      'shared bindings JSON: duplicate binding symbol at line 1 column 52'],
  ]) bridge(id,source,config(id,value),reason,canonical);
  bridge('hybrid-width',input('scanner-wasm32'),config('hybrid-width',{scalar_core_root:'scan'}),
    'scalar Core root requires a 64-bit target',canonical);
  bridge('hybrid-host',input('host'),cli('core-counter-bindings'),missing,canonical);
  const core = cli('core-counter-bindings');
  bridge('repeat-profile',source,core,usage,[...canonical,...canonical]);
  bridge('wrong-extension',source,core,'expected .mjs output',canonical,path('bridge/bad.js'));
  bridge('owned-repeated',source,core,usage,[...canonical,...owned,...owned]);
  bridge('owned-mixed',source,core,usage,[...canonical,...owned,'--host-bindings',cli('counter-host-bindings')]);
  const noAuthority = 'explicit checked host authority required';
  bridge('no-privilege',input('host'),config('host-plain',{imports:load(cli('bindings')).imports}),noAuthority,canonical);
  for (const width of ['host','wasm32']) {
    bridge('unsigned-canonical-'+width,input('unsigned-'+width),path('manifests/plain.json'),
      'unsupported shared public signature',canonical);
  }
}

// Ordinary filesystem failures have separate counts. A collision on the last
// output must leave the caller's original file and no earlier siblings.
function collisions({input,path,cli,prod,isolated}) {
  const controls = [];
  for (const [label,bin] of [['production',prod],['isolated',isolated]]) {
    for (const item of ['counter.mjs','counter.d.mts','host.mjs','host.d.mts','same-path']) {
      const dir = path('io/'+label+'/'+item);
      mkdirSync(dir,{recursive:true});
      const first = join(dir,'counter.mjs');
      const same = item==='same-path';
      const last = same?first:join(dir,'host.mjs');
      const collision = same?pair(first)[1]:save(join(dir,item),'preserve');
      const siblings = [...new Set([...pair(first),...pair(last)])].filter(f=>same||f!==collision);
      absent(siblings);
      const args = ['--shared',input('counter'),first,cli('bindings'),...canonical,'--with',input('host'),last,
        '--host-bindings',cli('counter-host-bindings')];
      const result = run(bin,args,bin===isolated?{PATH:''}:{});
      refusal(result,item,'LLBC emission failed: '+collision+': File exists (os error 17)',siblings);
      assert.deepEqual(readdirSync(dir),same?[]:[item]);
      if (!same) assert.equal(read(collision),'preserve');
      controls.push(label+'/'+item);
    }
  }
  return controls;
}

export async function checkProfiles(context) {
  const result = {counter:await counter(context),scanner:await scanners(context)};
  await variants(context);
  await standalone(context);
  result.integrated = await integrated(context);
  invalid(context);
  result.io = collisions(context);
  return result;
}
