// Package the real shared adapter three times with the locked Cargo libraries.
// All three are linked statically into one executable. There is no runtime
// search for a compiler, no shell dispatcher and no legacy binary dependency.
import assert from 'node:assert/strict';
import {dispatchPins} from './aeneas_features/checked_dispatch.mjs';
import {browserPins} from './aeneas_features/checked_browser.mjs';
import {cyclePins} from './aeneas_features/checked_cycle.mjs';
import {mkdirSync, realpathSync} from 'node:fs';
import {dirname, join, resolve} from 'node:path';
import {hash, read, root, run, save, success} from '../cli_parity/checks.mjs';

const paths = process.argv.slice(2);
const reviewedHosts = paths[0] === '--aeneas-reviewed';
const functional = reviewedHosts || paths[0] === '--aeneas';
const settings = {};
const pins = {};
if (functional) {
  const [bundle, stage, lean] = paths.splice(0,4).slice(1).map(name=>realpathSync(name));
  const driver = join(root,'tools/cli_equivalence/aeneas_features/checked_export.mjs');
  assert.equal(success(run(join(bundle,'aeneas'),['-version']), 'Aeneas version').trim(),
    'aeneas nightly-2026.12.21-6aaefc2');
  assert.match(success(run(lean,['--version']), 'Lean version'), /^Lean \(version 4\.36\.0,/);
  const source = reviewedHosts && paths[0] === '--dispatch-source' ? paths.splice(0,2)[1] : null;
  Object.assign(pins, {dispatch:dispatchPins(source), envelopes: hash(join(root,'tools/cli_equivalence/aeneas_features/assignment_envelopes.mjs')),
    browser: browserPins(), cycle: cyclePins(), codec: Object.fromEntries(['aeneas_text_specialization','aeneas_loop_exits','aeneas_borrowed_text_externals',
      'cli_equivalence/aeneas_features/checked_codec','cli_equivalence/aeneas_features/storage_witness']
      .map(name => [name, hash(join(root,'tools',name + '.mjs'))])),
    storageLaw:hash(join(root,'proof/AeneasStorageWitness.lean')),
    collectionWorker: hash(join(root,'tools/cli_equivalence/aeneas_features/checked_collection.mjs')),
    collection: Object.fromEntries(['source','writes','views','restore','format','ledger'].map(name =>
      [name, hash(join(root,'tools/aeneas_collection_' + name + '.mjs'))])),
    projection: hash(join(root,'tools/aeneas_callback_projection.mjs')),
    factories: hash(join(root,'tools/aeneas_named_factory_source.mjs')),
    factoryWorker: hash(join(root,'tools/cli_equivalence/aeneas_features/checked_factories.mjs')),
    negation: hash(join(root,'tools/aeneas_wrapping_neg_binding.mjs')),
    worker: hash(driver), driver: hash(join(root,'proof/RunAeneasScalar.lean')),
    exporter: hash(join(stage,'ExportAeneasScalar.olean')), translator: hash(join(bundle,'aeneas')),
    lean: hash(lean)});
  Object.assign(settings, {VETCH_BUNDLE:bundle, VETCH_STAGE:stage, VETCH_LEAN:lean,
    VETCH_CHECKED_EXPORT:driver,VETCH_NODE:process.execPath,VETCH_PINS:JSON.stringify(pins)});
}
const args = paths.map(name=>resolve(name));
assert.equal(args.length,4,'expected NEW_BIN ORDINARY.jsonl DISPATCH.jsonl CONTROL.jsonl');
const [dir,...messages] = args;
mkdirSync(dir);
const links = ['llbc_emit_js','core_ir','backend_js','serde','serde_json','sha2'];
const profiles = {ordinary:[],dispatch:['compact-dispatch'],control:['compact-control','compact-dispatch']};
const deps = new Set();
const modules = [];
const build = {};
const compile = (args,label)=>{
  const dep = join(dir,label+'.d');
  success(run('rustc',['--edition=2024','-Dwarnings','--emit=link,dep-info='+dep,
    ...[...deps].map(d=>'-Ldependency='+d),...args],settings),label+' package build');
  return read(dep);
};
for (const [i,[profile,features]] of Object.entries(profiles).entries()) {
  const rows = read(messages[i]).trim().split('\n').map(JSON.parse);
  assert.deepEqual(rows.at(-1),{reason:'build-finished',success:true});
  const artifacts = rows.filter(r=>r.reason==='compiler-artifact');
  const flags = [];
  const inputs = {};
  for (const artifact of artifacts) for (const file of artifact.filenames) deps.add(dirname(file));
  for (const name of links) {
    const candidates = artifacts.filter(a=>a.target.name===name && a.filenames.some(f=>f.endsWith('.rlib')));
    assert.equal(candidates.length,1,name);
    const [artifact] = candidates;
    if (name==='backend_js') {
      assert.deepEqual(artifact.features,features);
      assert.equal(realpathSync(artifact.target.src_path),realpathSync(join(root,'crates/backend-js/src/lib.rs')));
    }
    if (name==='llbc_emit_js') {
      assert.equal(realpathSync(artifact.target.src_path),realpathSync(join(root,'emitter/src/lib.rs')));
    }
    for (const file of artifact.filenames.filter(f=>/\.(rlib|rmeta)$/.test(f))) {
      flags.push('--extern',name+'='+file);
      if (file.endsWith('.rlib')) inputs[name] = hash(file);
    }
  }
  const library = join(dir,'lib'+profile+'.rlib');
  const files = compile(['--crate-type=rlib','--crate-name',profile,'emitter/src/shared_cli.rs',
    ...flags,'-o',library],profile);
  for (const file of ['shared_cli.rs','shared_profiles.rs','unit_output.rs']) assert(files.includes(file));
  assert.doesNotMatch(files,/\/(main|emitter)\.rs/);
  modules.push('--extern',profile+'='+library);
  build[profile] = {features,inputs,adapter:hash(library)};
}
if (functional) {
  const command = join(dir,'aeneas-emit-js');
  compile(['--crate-name','aeneas_entry',...(reviewedHosts ? ['--cfg','reviewed'] : []),'emitter/src/aeneas_entry.rs',...modules,'-o',command],'aeneas_entry');
  save(join(dir,'package.json'), {build,sha256:hash(command),...pins,...(reviewedHosts ? {optionalHost:hash(join(root,'emitter/src/optional-text-host.json')),
    callbackHost:hash(join(root,'emitter/NAMED-CALLBACK-HOSTS.json'))} : {})});
  process.exit(0);
}
const command = join(dir,'llbc-emit-js-shared');
compile(['--crate-name','shared_entry','emitter/src/shared_entry.rs',...modules,'-o',command],'entry');
const standalone = join(dir,'llbc-emit-js-standalone');
compile(['--crate-name','standalone_entry','--cfg','standalone','emitter/src/shared_entry.rs',
  ...modules,'-o',standalone],'standalone');
const reviewed = join(dir,'llbc-emit-js-reviewed');
compile(['--crate-name','reviewed_entry','--cfg','reviewed','emitter/src/shared_entry.rs',
  ...modules,'-o',reviewed],'reviewed');
save(join(dir,'package.json'),{build,sha256:hash(command),standalone:hash(standalone),reviewed:hash(reviewed)});
