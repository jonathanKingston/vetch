import assert from 'node:assert/strict';
import {copyFileSync} from 'node:fs';
import {join,resolve} from 'node:path';
import {absent,Contracts,hash,load,matchPair,matchReference,moduleAt,pair,read,root,run,save,success} from './cli_parity/checks.mjs';
import {groups,selection} from './aeneas_live_vector_cases.mjs';
import {recordOptionChecks,recordOffsetChecks} from './aeneas_record_option_checks.mjs';
import {mixedUpdateChecks} from './aeneas_mixed_update_checks.mjs';
import {mixedChecks} from './aeneas_mixed_projection_checks.mjs';
import {wrappingChecks} from './aeneas_wrapping_store_checks.mjs';
import {reloadChecks} from './aeneas_store_reload_checks.mjs';
import {rowAppendChecks} from './aeneas_row_append_checks.mjs';
import {nestedChecks} from './aeneas_nested_vector_checks.mjs';
import {rowReadChecks} from './aeneas_row_read_checks.mjs';
import {arrayChecks} from './aeneas_fixed_array_checks.mjs';
import {removalChecks} from './aeneas_front_removal_checks.mjs';
import {realChecks} from './aeneas_real_vector_checks.mjs';
import {signedChecks} from './aeneas_signed_vector_checks.mjs';
import {optionalChecks} from './aeneas_optional_vector_checks.mjs';
import {liveChecks} from './aeneas_live_index_checks.mjs';
import {updateChecks} from './aeneas_live_update_checks.mjs';

// These profiles share declarations. LLBC retains two copies around the
// scalar addition and uses a different branch layout for record construction.
// Pin each complete program and repeat both compilations independently.
const distinctBodies = {
  wrappingStore: {
    llbc: '6c0206adeeb24952a9a2bebe8e1caf41ce639ed799a83659c6e2b305ca22c538',
    aeneas: '6f5ed567b6ebb71bb6a244b3170c58ead6c62bf2f90efa74f3dbc0530e1968f8',
    types: 'e9eea2963d194f450d60296c2587e4c26bafc8e12c3d19e36aec75b4d785c130',
  },
  recordOptions: {
    llbc: 'da8dc48120b8adc529cbe214a058a49b9d0495fea2d6e0bee440979b95f79a4f',
    aeneas: '143b11ab86187a57aab0c76483911ff0f135a0b80f79ef7e72c5acdb95a19e9b',
  },
  recordOffsets: {
    llbc: 'eb00c2a822db87a43f71d7455549093b6fe1ce119cb4d49a221cdf07ff9eef9d',
    aeneas: '940b7ad055de1379a29761adaebf99b7c3ae5ed0dd37d680cee97d55c45f8498',
    types: '4725bd94eee0c06240ce03845e627e24aff44df0bef45686f7bd6ecd4dea0d5b',
  },
};

// LLBC places scalars first and retains two copies around the offset.
// Aeneas emits vectors first. Pin both complete programs and declarations.
const mixedPairs = {
  mixedProjections: {
    llbc: [
      '2c207a94ba017c34d743e4962eb38be44ba191d65e2abad0a7d668205e7997b7',
      '01753c8a164e6310c9ca9ea22032c42164a78ba9ce42156977d04501c0bbafe2'
    ],
    aeneas: [
      'a9df7ad431a2d0c93790972001539100eabdca9c529cca6910d1cb9644b38fdc',
      '4593f4cd0511d176f643683387df5342de1dd4eb5a2a12f96ee88702b8353057'
    ]
  },
  mixedTransfers: {
    llbc: [
      'af5a92038752b0502927877e0a3833698c7a5d3bdd2536b429809e2cb82f5d92',
      'd28fa46a6ec9628e1d3aa52a8b846de0a2804a622c7ddd494d69a522cecb12d5'
    ],
    aeneas: [
      '8554426ce5a5b5e3a85d3943c87978238ff80a1ff8cd8ebbc04167d77211db70',
      'dee583077090decadb60ebd9e80246d49f268abea06b6e1179ef6ce6ab90de57'
    ]
  },
  mixedAppends: {
    llbc: [
      'ab9f89f42133fb20a30f7a4a968c9501e474fb71053abfc8e17e59d4f7109b2f',
      '70b1e10d426bfe60764cac36d84d6f427d3ea7df20a949b6764fd314a8031ea0'
    ],
    aeneas: [
      '8f3d19ced447bc2c99ea90489e671d9e115c8c3298f2a37c731a8df2c423329b',
      'f3c111548456891392ca129276fee0375d03e77c9122306b6f49bcf87d204ba1'
    ]
  }
};

const [dir,pkg,reference,runtime]=process.argv.slice(2).map(x=>resolve(x));
const direct=join(pkg,'llbc-emit-js-standalone');
assert.equal(hash(direct),load(join(pkg,'package.json')).standalone);
const report=load(join(dir,'report.json'));
assert.equal(report.complete,true);
assert.equal(report.revision,success(run('git',['rev-parse','HEAD']),'revision').trim());
const checked={complete:false,reference:hash(reference),direct:hash(direct),runtime:hash(runtime),groups:{}};
const types=new Contracts(dir);
assert.deepEqual(Object.keys(report.groups).sort(),Object.keys(groups).sort());
for (const key of Object.keys(groups)){
  const {source,envelope,names,mixedUpdate,update,fixed,signed,optional,real,removal}=selection(key);
  const file=x=>join(dir,key,x);
  const row=report.groups[key];
  assert.equal(hash(join(root,'tools/cli_equivalence',source)),row.source);
  assert.equal(hash(file('unit.json')),row.document);
  assert.equal(hash(file('Artifact.lean')),row.certificate);
  const unit=load(file('unit.json')),doc=fixed||key==='wrappingStore'?unit:unit[envelope];
  assert.deepEqual(doc.functions.map(f=>f.name),names.map(name=>'Live.'+name));
  assert.equal(hash(file('IndexInput.llbc')),doc.source_target.llbc_sha256);
  assert.equal(hash(file('IndexInput.lean')),doc.source_target.lean_sha256);
  for (const label of ['legacy','aeneas','repeat'])
    assert.deepEqual(pair(file(label+'.mjs')).map(hash),row[label]);
  copyFileSync(runtime,file('scalar.mjs'));
  for(const [name,exe] of [['llbc',direct],['reference',reference]]) {
    const js=file(name+'.mjs');
    absent(pair(js));
    success(run(exe,[file('IndexInput.llbc'),js,file('bindings.json')],{PATH:''}),name);
    if(name==='llbc'&&Object.hasOwn(distinctBodies,key)){
      const expected=distinctBodies[key];
      assert.equal(hash(js),expected.llbc);
      assert.equal(hash(file('aeneas.mjs')),expected.aeneas);
      if(expected.types)assert.equal(hash(pair(js)[1]),expected.types);
      assert.equal(hash(pair(js)[1]),hash(file('aeneas.d.mts')));
      const repeat=file('repeat-llbc.mjs');
      absent(pair(repeat));
      success(run(exe,[file('IndexInput.llbc'),repeat,file('bindings.json')],{PATH:''}),'repeat LLBC');
      matchPair(js,repeat);
    }else if(Object.hasOwn(mixedPairs,key)&&name==='llbc'){
      assert.deepEqual(pair(js).map(hash),mixedPairs[key].llbc);
      assert.deepEqual(pair(file('aeneas.mjs')).map(hash),mixedPairs[key].aeneas);
      const declarations=key=>read(file(key+'.d.mts')).split('\n').sort();
      assert.deepEqual(declarations('llbc'),declarations('aeneas'));
      const repeat=file('repeat-llbc.mjs');
      absent(pair(repeat));
      success(run(exe,[file('IndexInput.llbc'),repeat,file('bindings.json')],{PATH:''}),'repeat LLBC');
      matchPair(js,repeat);
    }else if(fixed&&name==='llbc'){
      // Aeneas binds the cast separately. LLBC materializes the private
      // array before the cast. Pin both independently and compare the API.
      assert.equal(hash(js),'57502d5d451963524a9ac4006e11cc7703b53b5f0a0479256f401313ea55327d');
      assert.equal(hash(file('aeneas.mjs')),'9dbe4939796b0a9f35b0f04b683623ee47ca545f79ae69e13465b9a941e8be29');
      assert.equal(hash(pair(js)[1]),hash(file('aeneas.d.mts')));
    }else (name==='reference'?matchReference:matchPair)(js,file(name==='reference'?'legacy.mjs':'aeneas.mjs'));
  }
  const original=await types.surface(file('reference.mjs'),names);
  const surface=Object.fromEntries(names.map(name=>[name,name]));
  for(const route of ['llbc','aeneas']){
    types.compare(original,await types.surface(file(route+'.mjs'),names),surface);
  }
  const modules=await Promise.all(['reference','llbc','aeneas'].map(s=>moduleAt(file(s+'.mjs'))));
  const observe=mixedUpdate?mixedUpdateChecks:removal?removalChecks:real?realChecks:optional?optionalChecks:signed?signedChecks:update?updateChecks:liveChecks;
  const checks=key==='wrappingStore'?wrappingChecks(...modules):
    key==='wordReload'||key==='boolReload'?reloadChecks(key,...modules):
    key==='recordOffsets'?recordOffsetChecks(...modules):key==='recordOptions'?recordOptionChecks(...modules):
    key==='mixedProjections'?mixedChecks(...modules):fixed?arrayChecks(...modules):key==='rowWrites'?rowAppendChecks(...modules):key==='nestedRows'?nestedChecks(...modules):key==='rows'?rowReadChecks(...modules):observe(key,...modules);
  checked.groups[key]={checks,pairs:Object.fromEntries(['reference','llbc','aeneas']
    .map(s=>[s,pair(file(s+'.mjs')).map(hash)]))};
  console.log('Indexed collections',key,checks);
}
types.check();
checked.contracts=hash(join(dir,'contracts.mts'));
checked.complete=true;
save(join(dir,'comparison.json'),checked);
