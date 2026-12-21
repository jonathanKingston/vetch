// Audit shared LLBC admission on the exact source inputs of the full gate.
// "emit" is a floor on available interfaces. A known blocker is not a pass
// for the semantics. Promote a row with its own behavior/proof checks.
import assert from 'node:assert/strict';
import { spawnSync } from 'node:child_process';
import { createHash } from 'node:crypto';
import { copyFileSync, existsSync, mkdirSync, readFileSync, writeFileSync } from 'node:fs';
import { join, resolve } from 'node:path';
import { fileURLToPath, pathToFileURL } from 'node:url';
import { checkGuardOrder } from './guard_order_cases.mjs';
import { requireLeanRejection, requireProcessSuccess } from './lean_rejection.mjs';

const root = fileURLToPath(new URL('../', import.meta.url));
const inventory = JSON.parse(readFileSync(new URL('./retirement.json', import.meta.url)));
const sha = path => createHash('sha256').update(readFileSync(path)).digest('hex');
const write = (path, data) => writeFileSync(path, JSON.stringify(data, null, 2)+'\n', {flag:'wx'});
const run = (bin,args) => spawnSync(bin,args,{cwd:root,encoding:'utf8',timeout:120_000});
const negatives = [
  ['unsupported','rotate','scalar Core requires local normal callees'],
  ['closure_callback','mount','closure requires a builtin tuple of scalars'],
  ['unsupported_match','signed_match','record/scalar frontend refuses reference or unsupported type'],
  ['owned_drop','release','scalar Core refuses statement/effect'],
  ['result_unwrap','force','scalar Core refuses generic calls'],
];

function expectRejection(processResult, label, reason, js, types) {
  const diagnostic = 'scalar unit refused: '+reason;
  requireLeanRejection(processResult,label,diagnostic);
  assert.equal(processResult.stdout,'',label);
  assert.equal(processResult.stderr,diagnostic+'\n',label);
  assert(!existsSync(js) && !existsSync(types),label+' left output on rejection');
}

function expected(plan, names) {
  const entries = new Map();
  for (const [status,keys] of Object.entries(plan)) {
    assert(status && Array.isArray(keys) && keys.length);
    for (const key of keys) {
      assert(!entries.has(key),'repeated inventory item '+key);
      entries.set(key,status);
    }
  }
  assert.deepEqual([...entries.keys()].sort(),['$module',...names].sort(),'production exports changed');
  return entries;
}

function selfTest() {
  const reason = 'unsupported type';
  const result = {signal:null,status:1,stdout:'',stderr:'scalar unit refused: '+reason+'\n'};
  const here = fileURLToPath(import.meta.url);
  const absent = here+'.absent';
  const test = (changes,js=absent,types=absent) =>
    expectRejection({...result,...changes},'negative control',reason,js,types);
  test({});
  for (const change of [{status:0},{status:2},{signal:'SIGKILL'},{error:new Error('spawn')},
      {stderr:result.stderr+'out of memory\n'},{stderr:'scalar unit refused: another cause\n'},
      {stdout:'unexpected diagnostic'}]) assert.throws(()=>test(change));
  assert.throws(()=>test({},here));
  assert.throws(()=>test({},absent,here));
  const names = ['a','b'];
  const plan = {emit:['$module','a'],blocked:['b']};
  expected(plan,names);
  assert.throws(()=>expected(plan,['a']));
  assert.throws(()=>expected(plan,['a','b','c']));
  assert.throws(()=>expected({...plan,blocked:['b','a']},names));
}

async function verify(fixtures, inputs, bin, tsc) {
  const dir = join(inputs,'comparison');
  mkdirSync(dir);
  const file = name => join(dir,name);
  const legacy = join(bin,'llbc-emit-js-legacy-reference');
  const shared = join(bin,'scalar-unit-emit');
  const paths = name => [file(name+'.mjs'),file(name+'.d.mts')];
  const exportsOf = path => [...readFileSync(path,'utf8').matchAll(/^export function (\w+)\(/gm)].map(x=>x[1]);
  const report = {inventory:sha(new URL('./retirement.json',import.meta.url)),modules:{},controls:{}};
  const types = [];
  let count = 0, admitted = 0, complete = 0;
  for (const runtime of ['scalar.mjs','scalar-add.mjs']) {
    copyFileSync(join(fixtures,runtime),file(runtime));
  }
  // Both host modules resolve the very same production adapter from their
  // original relative import. The browser replay uses its own clean site.
  mkdirSync(join(inputs,'browser'));
  copyFileSync(join(root,'browser/host.mjs'),join(inputs,'browser/host.mjs'));
  const hostPolicy = join(root,'counter-host-bindings.json');
  const imports = path => JSON.parse(readFileSync(path)).imports;
  assert.deepEqual(imports(hostPolicy), imports(join(root,'bindings.json')));
  write(file('records.json'),{owned_collections:true,export_only:['snapshot','empty','rewrite']});
  const bindings = name => {
    if (name==='record_value_fixture') return file('records.json');
    if (['todo','todo_json_fixture'].includes(name)) return join(root,'todo-bindings.json');
    return join(root,name==='scanner'?'scanner-bindings.json':'bindings.json');
  };

  // This is a test plan, never compiler dispatch. Every ordinary refusal is
  // still required. A caller must independently select the appropriate ABI.
  const empty = file('no-hosts.json');
  write(empty,{imports:{},host_signatures:{}});
  const owned = ['--owned-payloads'];
  const live = ['--host-bindings',empty,'--wire-views','--external-views'];
  const profiles = new Map([
    ['payload_enum',owned],['result_try',owned],['try_from_enum',owned],
    ['todo',live],['todo_json_fixture',live],
  ]);
  async function check(name,source,selected,tag,status,policy=[]) {
    const label = name+'.'+tag;
    const [js,decl] = paths(label);
    const manifest = file(label+'.json');
    const roots = selected.map(s=>name==='counter' && s==='update'?'update_count':s);
    write(manifest,{roots,exports:selected.map((s,i)=>({name:s,function:i})),boundary:'checked_rust_scalars'});
    const callsHost = name==='host' && selected.includes('render');
    if (callsHost) {
      // The original bindings have no typed authority. Retain that
      // rejection even though the reviewed companion policy is now available.
      const [out,types] = paths(label+'.untyped');
      const untyped = run(shared,['llbc',source,manifest,out,'--host-bindings',bindings(name)]);
      expectRejection(untyped,label,'missing authorized host signatures',out,types);
    }
    const options = callsHost ? ['--host-bindings',hostPolicy] : policy;
    const result = run(shared,['llbc',source,manifest,js,...options]);
    if (status!=='emit') {
      expectRejection(result,label,status,js,decl);
      return {blocked:status};
    }
    requireProcessSuccess(result,label);
    const names = selected.slice().sort();
    assert.deepEqual(exportsOf(decl).sort(),names,label);
    assert.deepEqual(Object.keys(await import(pathToFileURL(js))).sort(),names,label);
    // Compare both directions even for individually selected roots.
    for (const key of selected) {
      const before = 'typeof import("./'+name+'.old.mjs").'+key;
      const after = 'typeof import("./'+label+'.mjs").'+key;
      types.push('type Compare'+types.length+' = Compatible<'+before+', '+after+'>;',
                 'type Reverse'+types.length+' = Compatible<'+after+', '+before+'>;');
    }
    return {js:sha(js),declarations:sha(decl),bytes:readFileSync(js).length};
  }

  for (const [name,plan] of Object.entries(inventory)) {
    const source = join(['counter','host'].includes(name)?inputs:fixtures,name+'.llbc');
    const [js,decl] = paths(name+'.old');
    requireProcessSuccess(run(legacy,[source,js,bindings(name)]),name+' baseline');
    const names = exportsOf(decl);
    assert(names.length && new Set(names).size===names.length,name+' missing or duplicate exports');
    // A declaration alone can mask a missing runtime import in the reference.
    const reference = await import(pathToFileURL(js));
    assert.deepEqual(Object.keys(reference).sort(),names.slice().sort(),name+' reference exports');
    const cases = expected(plan,names);
    const row = {source:sha(source),bindings:sha(bindings(name)),legacy:sha(js),roots:{}};
    if (name==='host') row.policy = sha(hostPolicy);
    row.whole = await check(name,source,names,'whole',cases.get('$module'));
    if (row.whole.js) complete++;
    if (name==='scanner') {
      const sharedScanner = await import(pathToFileURL(file('scanner.whole.mjs')));
      for (const text of ['', '# title\n## next\n', '# Hi\n', 'A\n#\n']) {
        const bytes = new TextEncoder().encode(text);
        for (const phase of [0,1,2]) for (const count of [0,3]) {
          assert.deepEqual(sharedScanner.scan(bytes,phase,count),reference.scan(bytes,phase,count));
        }
      }
    }
    for (const key of names) {
      const result = await check(name,source,[key],'root-'+key,cases.get(key));
      row.roots[key] = result;
      if (result.js) admitted++;
      count++;
    }
    const policy = profiles.get(name);
    if (policy) {
      const extra = {mode:policy===live?'external-views':'owned-payloads',roots:{}};
      extra.whole = await check(name,source,names,'explicit','emit',policy);
      for (const key of names) {
        // A pure constructor on its own has no live receiver to authorize.
        const expected = policy===live && key==='new_model'
          ? 'external ABI requires an exported witnessed mutable record root' : 'emit';
        extra.roots[key] = await check(name,source,[key],'explicit-'+key,expected,policy);
        // The flagless command selects the same standalone external route.
        if (policy===live && extra.roots[key].js) assert.equal(row.roots[key].js,extra.roots[key].js,key);
      }
      if (policy===live) assert.equal(row.whole.js,extra.whole.js,name);
      row.explicit = extra;
    }
    report.modules[name] = row;
  }
  // verify.py separately required the corresponding production refusals.
  for (const [name,key,reason] of negatives) {
    report.controls[name] = await check(name,join(fixtures,name+'.llbc'),[key],'negative',reason);
  }
  assert.equal(Object.keys(inventory).length,18,'review changes to the fixture inventory');
  assert.equal(count,148,'review changes to the export inventory');
  writeFileSync(file('compare.mts'),['type Compatible<A,B extends A> = B;',...types].join('\n')+'\n',{flag:'wx'});
  const command = (script,args) => {
    const result = run(process.execPath,[script,...args]);
    if (result.status!==0) console.error(result.stdout,result.stderr);
    requireProcessSuccess(result,script);
    if (result.stdout.trim()) console.log(result.stdout.trim());
  };
  command(tsc,['--strict','--noEmit','--target','es2024','--module','nodenext',file('compare.mts')]);
  command('tools/scalar_core_parity.mjs',[file('counter.old.mjs'),file('counter.whole.mjs'),join(fixtures,'counter-native')]);
  command('tools/checked_add.mjs',[file('checked_add.whole.mjs')]);
  command('tools/verify_counter_host.mjs',[dir]);
  const guard = run(join(fixtures,'guard-order-native'),[]);
  requireProcessSuccess(guard,'guard order reference');
  await checkGuardOrder(file('guard_order.whole.mjs'),guard.stdout.trim().split('\n'));
  report.summary = {complete,modules:Object.keys(inventory).length,admitted,count,negative:negatives.length};
  const rows = Object.values(report.modules);
  const extra = rows.filter(row=>row.explicit);
  assert.equal(extra.length,profiles.size);
  const allModules = rows.filter(row=>row.whole.js || row.explicit?.whole.js).length;
  const allRoots = rows.reduce((sum,row)=>sum+Object.entries(row.roots)
    .filter(([key,result])=>result.js || row.explicit?.roots[key]?.js).length,0);
  assert.equal(allModules,rows.length);
  assert.equal(allRoots,count);
  report.withExplicitProfiles = {complete:allModules,admitted:allRoots};
  write(join(inputs,'report.json'),report);
  console.log('Across separately selected unit profiles, modules '+allModules+'/'+rows.length+
    ', individual exports '+allRoots+'/'+count);
  console.log('Shared LLBC compatibility, emitted modules '+complete+'/'+report.summary.modules+
    ', individual exports '+admitted+'/'+count+', negative controls '+negatives.length);
}

selfTest();
const args = process.argv.slice(2);
if (args.length!==1 || args[0]!=='--self-test') {
  assert.equal(args.length,4,'expected FIXTURES BUILD_INPUTS EMITTER_BIN TSC');
  await verify(...args.map(a=>resolve(a)));
}
