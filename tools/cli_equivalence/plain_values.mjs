// Reuse the reference compiler, LLBC and native executables from verify.sh.
// Check module and single-root requests in fresh output pairs, with no flags.
import { llbcDecls } from '../llbc.mjs';
import assert from 'node:assert/strict';
import {copyFileSync, mkdirSync} from 'node:fs';
import {join, resolve} from 'node:path';
import {absent, artifacts, Contracts, hash, load, matchPair, moduleAt, pair, read,
  refusal, root, run, save, success} from '../cli_parity/checks.mjs';
import {escapingIdentity, livePayload} from '../observable_views/live_payload.mjs';

const [bundle, work, build, dir] = process.argv.slice(2).map(p => resolve(p));
const file = name => join(dir, name);
const input = name => join(work, 'inputs', name+'.llbc');
const fixture = name => join(work, 'fixtures', name);
const old = join(work, 'target-reference/debug/llbc-emit-js');
const fresh = join(build, 'package/llbc-emit-js-shared');
assert.equal(hash(fresh), load(join(build,'package/package.json')).sha256);
mkdirSync(dir);
copyFileSync(join(work,'inputs/scalar.mjs'), file('scalar.mjs'));
const tuple = file('tuple.llbc');
success(run(join(bundle,'charon'), ['rustc','--preset=aeneas','--sysroot=default',
  '--no-dedup-serialized-ast','--dest-file='+tuple,'--','--crate-type=lib','--edition=2024',
  '--out-dir='+dir,'-C','overflow-checks=on','tools/cli_equivalence/tuple.rs']), 'tuple extraction');
const report = {oracle:hash(old), candidate:hash(fresh), pairs:{}, refused:[], native:{}};
const contracts = new Contracts(dir);
const config = (id, data) => save(file(id+'.json'), data);
const bare = config('bare',{owned_collections:false});
const owned = config('owned',{owned_collections:true});
const sets = {
  payload_enum:['shape','event','perimeter','pair','score','tag','tagged_size','reshape'],
  result_try:['checked_sub','span','chain','guarded','recover','describe','nested','widen'],
  try_from_enum:['classify','remapped'],
  tuple:['tuple'],
};
function emit(binary, source, path, bindings, ...flags) {
  absent(pair(path));
  const result = run(binary,[source,path,bindings,...flags],{PATH:''});
  assert.equal(success(result,path),'');
  assert.equal(result.stderr,'');
  return artifacts(path);
}
for (const [name, roots] of Object.entries(sets)) {
  const source = name === 'tuple' ? tuple : input(name);
  const digest = hash(source);
  for (const key of ['module',...roots]) {
    const id = name+'-'+key;
    const module = key === 'module';
    const names = module ? roots : [key];
    const selection = module ? {} : {export_only:names};
    const bindings = module ? bare : config(id,{...selection,owned_collections:false});
    const explicit = module ? owned : config(id+'-explicit',{...selection,owned_collections:true});
    const path = side => file(id+'-'+side+'.mjs');
    const legacy = emit(old,source,path('old'),bindings);
    const shared = emit(fresh,source,path('shared'),bindings);
    emit(fresh,source,path('again'),bindings);
    emit(fresh,source,path('live'),explicit,'--live-payloads');
    matchPair(path('shared'),path('again'));
    matchPair(path('shared'),path('live'));
    contracts.compare(await contracts.surface(path('old'),names),
      await contracts.surface(path('shared'),names),Object.fromEntries(names.map(n=>[n,n])));
    report.pairs[id] = {input:digest,bindings:hash(bindings),legacy,shared};
    if (!module) continue;
    const before = await moduleAt(path('old')), after = await moduleAt(path('shared'));
    if (name === 'payload_enum') {
      emit(fresh,source,path('snapshot'),owned,'--owned-payloads');
      const observations = livePayload(before,await moduleAt(path('snapshot')),after);
      save(file('observations.json'),observations);
      report.observations = observations.summary;
    }
    if (name === 'tuple') {
      for (const x of [0,1,0x7fffffff,0x80000000,0xffffffff]) for (const b of [false,true]) {
        assert.equal(before.tuple(x,b),b ? x : 0);
        assert.equal(after.tuple(x,b),before.tuple(x,b));
      }
    } else if (name === 'try_from_enum') {
      success(run(process.execPath,['--input-type=module','-e',read(fixture(name+'.js')),
        path('old'),path('shared')]),name);
    } else {
      const check = side => success(run(process.execPath,[join(work,'reference/tools',name+'.mjs'),
        fixture(name),path(side)]),name).trim();
      report.native[name] = check('old');
      assert.equal(check('shared'),report.native[name]);
    }
  }
  assert.equal(hash(source),digest);
}
assert.equal(Object.keys(report.pairs).length,23);
contracts.check();

function reject(id, source, bindings, expected, ...flags) {
  const path = file(id+'.mjs');
  absent(pair(path));
  refusal(run(fresh,[source,path,bindings,...flags],{PATH:''}),id,
    'LLBC emission failed: '+expected,pair(path));
  report.refused.push(id);
}
const required = 'expected a single owned module without add-only or hybrid options';
for (const mode of ['owned','live']) {
  reject('mode-'+mode,input('payload_enum'),bare,required,'--'+mode+'-payloads');
}
reject('escape',save(file('escape.llbc'),escapingIdentity(load(input('payload_enum')))),bare,
  'live payload function 29: live payload identity cannot escape');
reject('common',input('result_try'),join(root,'bindings.json'),'scalar Core refuses generic calls');
reject('hosted',input('host'),bare,'explicit checked host authority required');
reject('owned-no-policy',input('result_try'),owned,'scalar Core refuses generic calls');
reject('multi',input('result_try'),bare,'scalar Core refuses generic calls',
  '--with',tuple,file('second.mjs'));
absent(pair(file('second.mjs')));
reject('renames',input('payload_enum'),config('unmatched',{exports:{absent:'unused'}}),
  'unused shared rename, import or host authority');
reject('external',input('result_try'),config('external',{imports:{foreign:['./host.mjs','foreign']}}),
  'scalar Core refuses generic calls');
reject('only-add',input('payload_enum'),config('add',{checked_add_only:true}),
  'add-only requires a complete unhosted module');
reject('invalid-try-from',fixture('try_from_error.llbc'),bare,
  'TryFrom requires u32, an explicit numeric enum and unit error');
reject('unproven-unwrap',join(work,'extra/result_unwrap.llbc'),bare,
  'payload function 21: unsupported opaque call in payload unit');
const forged = load(tuple);
const tupleType = llbcDecls(forged.translated.type_decls).find(t=>t?.src?.Builtin === 'Tuple');
assert(tupleType);
tupleType.src = 'Normal';
reject('tuple-identity',save(file('forged.llbc'),forged),bare,
  'payload function 20: invalid payload tuple identity');
assert.equal(report.refused.length,13);
save(file('report.json'),report);
console.log('Plain value requests verified',Object.keys(report.pairs).length,
  report.native,report.observations,report.refused.length,'exact refusals');
