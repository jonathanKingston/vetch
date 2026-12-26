import assert from 'node:assert/strict';
import {mkdirSync} from 'node:fs';
import {join, resolve} from 'node:path';
import {absent,Contracts,hash,load,matchPair,matchReference,moduleAt,pair,read,run,save,success} from './cli_parity/checks.mjs';
import * as optionInputs from './aeneas_option_input_cases.mjs';
import * as nestedOptions from './aeneas_nested_option_cases.mjs';
import * as optionArithmetic from './aeneas_option_arithmetic_cases.mjs';
import * as enumResults from './aeneas_enum_results_cases.mjs';
import * as wordOutputs from './aeneas_word_outputs_cases.mjs';
import * as copyProjections from './aeneas_copy_projections_cases.mjs';
import * as instances from './aeneas_instances_cases.mjs';
import * as genericModule from './aeneas_generic_module_cases.mjs';
import * as standaloneModel from './aeneas_standalone_model_cases.mjs';
import * as selectedLoops from './aeneas_selected_loops_cases.mjs';
import * as outerBreak from './aeneas_outer_break_cases.mjs';
import * as loopModule from './aeneas_loop_module_cases.mjs';
import * as enumHelpers from './aeneas_enum_helpers_cases.mjs';
import * as paired from './aeneas_payload_pairs_cases.mjs';
import * as tagged from './aeneas_tagged_reads_cases.mjs';
import {wordMethods} from './aeneas_word_bits_cases.mjs';
import * as optionSums from './aeneas_option_field_sums_cases.mjs';
import * as scalarResults from './aeneas_scalar_results_cases.mjs';
import * as taggedResults from './aeneas_tagged_results_cases.mjs';
import * as sections from './aeneas_sections_cases.mjs';
import * as mixed from './aeneas_mixed_reads_cases.mjs';
import * as receiversMixed from './aeneas_mixed_result_reads_cases.mjs';
import * as textReadsMixed from './aeneas_mixed_text_reads_cases.mjs';
import * as writesMixed from './aeneas_mixed_borrowed_writes_cases.mjs';
import * as payloadRecords from './aeneas_payload_records_cases.mjs';
import * as nestedOutputs from './aeneas_nested_outputs_cases.mjs';
import * as nestedReads from './aeneas_nested_reads_cases.mjs';
import * as payloadModule from './aeneas_payload_module_cases.mjs';
import * as collectionViews from './aeneas_collection_view_cases.mjs';
import * as collectionModel from './aeneas_collection_model_cases.mjs';
import * as storageText from './aeneas_collection_codec_cases.mjs';
import * as collectionWrites from './aeneas_collection_write_cases.mjs';
import * as collectionActions from './aeneas_collection_cases.mjs';
import * as recordModule from './aeneas_record_module_cases.mjs';
import * as scalarDispatch from './aeneas_scalar_dispatch_cases.mjs';
import * as booleanMap from './aeneas_boolean_map_cases.mjs';
import * as indexedEdits from './aeneas_indexed_edits_cases.mjs';
import * as liveCopy from './aeneas_live_copy_cases.mjs';
import * as liveSelection from './aeneas_live_selection_cases.mjs';
import * as payloadObservers from './aeneas_payload_observers_cases.mjs';
import * as signedCopyRecords from './aeneas_signed_copy_records_cases.mjs';
import {receivers} from './aeneas_effect_companion_cases.mjs';
import {companions} from './aeneas_companion_cases.mjs';
import * as promoted from './aeneas_promoted_choices_cases.mjs';
import * as owned from './aeneas_owned_literals_cases.mjs';
import * as finiteVector from './aeneas_finite_vector_cases.mjs';
import * as fields from './aeneas_field_arithmetic_cases.mjs';
import * as paths from './aeneas_field_paths_cases.mjs';
import * as ownedProjection from './aeneas_owned_projection_cases.mjs';
import * as vectorModule from './aeneas_vector_module_cases.mjs';
import * as consumed from './aeneas_consumed_cases.mjs';
import * as stores from './aeneas_field_stores_cases.mjs';

assert.equal(process.argv.length, 5);
const [base, pkg, reference] = process.argv.slice(2).map(p => resolve(p));
const llbc = join(pkg, 'llbc-emit-js-standalone');
assert.equal(hash(llbc), load(join(pkg, 'package.json')).standalone);

async function replay(directory, module, {check, names, lateInvalid}, lateCount = 3) {
  const out = join(base, directory);
  const file = p => join(out, p);
  const proof = load(file('report.json'));
  assert.equal(proof.complete, true);
  for (const [name, expected] of Object.entries(proof.hashes)) assert.equal(hash(file(name)), expected);
  const dir = file('comparison');
  mkdirSync(dir);
  const types = new Contracts(dir);
  const map = Object.fromEntries(names.map(name => [name, name]));
  const results = read(file('rows.stdout'));
  const artifacts = {};
  for (const [key, binary] of [['reference', reference], ['llbc', llbc]]) {
    const js = file(key + '.mjs');
    absent(pair(js));
    success(run(binary, [file(module + '.llbc'), js, file('bindings.json')], {PATH: ''}), key);
    if (key === 'reference') matchReference(js, file('legacy.mjs'));
  }
  const original = await types.surface(file('reference.mjs'), names);
  for (const key of ['reference', 'llbc', 'aeneas']) {
    const js = file(key + '.mjs');
    artifacts[key] = pair(js).map(hash);
    if (key !== 'reference') types.compare(original, await types.surface(js, names), map);
    assert.deepEqual(check(await moduleAt(js), results), proof.result);
    if (lateInvalid) {
      assert.equal(proof.stricterLateRefusals, lateCount);
      lateInvalid(await moduleAt(js), key === 'reference');
    }
  }
  if (check === loopModule.check) {
    const single = p => file('single/' + p);
    const receipt = load(single('report.json'));
    assert.equal(receipt.complete,true);
    assert.equal(hash(single('Full.llbc')),hash(file('Full.llbc')));
    for (const [key,digest] of Object.entries(receipt.hashes)) assert.equal(hash(single(key)),digest);
    for (const [key,binary] of [['reference',reference],['llbc',llbc]]) {
      const js = single(key+'.mjs');
      absent(pair(js));
      success(run(binary,[single('Full.llbc'),js,single('bindings.json')],{PATH:''}),key);
      if (key==='reference') matchReference(js,single('legacy.mjs'));
    }
    for (const key of ['reference','llbc','aeneas']) {
      const js = single(key+'.mjs');
      artifacts['single-'+key] = pair(js).map(hash);
      types.compare(original,await types.surface(js,['endless']),{endless:'endless'});
      assert.equal((await moduleAt(js)).endless.length,0);
    }
  }
  if (check === liveCopy.check || check === liveSelection.check) {
    matchPair(file('llbc.mjs'),file('aeneas.mjs'));
    for (const [key,binary] of [['reference',reference],['llbc',llbc]]) {
      const selected=file('selected-'+key+'.mjs');
      absent(pair(selected));
      success(run(binary,[file(module+'.llbc'),selected,file('selected.json')],{PATH:''}),key);
      // The single public selection and the whole module must stay identical.
      matchPair(selected,file(key+'.mjs'));
      artifacts['selected-'+key]=pair(selected).map(hash);
      assert.deepEqual(check(await moduleAt(selected),results),proof.result);
      lateInvalid(await moduleAt(selected),key==='reference');
    }
  }
  if (check === taggedResults.checkAll) {
    for(const [stem,expected] of Object.entries(taggedResults.individual)) {
      const selected=stem==='tagged'?taggedResults.names:[stem];
      const identity=Object.fromEntries(selected.map(n=>[n,n]));
      for(const [key,binary] of [['reference',reference],['llbc',llbc]]) {
        const js=file(stem+'-'+key+'.mjs');
        absent(pair(js));
        success(run(binary,[file(module+'.llbc'),js,file(stem+'-bindings.json')],{PATH:''}),key);
        if(key==='reference')matchReference(js,file(stem+'-legacy.mjs'));
      }
      const ref=await types.surface(file(stem+'-reference.mjs'),selected);
      for(const key of ['reference','llbc','aeneas']) {
        const js=file(stem+'-'+key+'.mjs');
        artifacts[stem+'-'+key]=pair(js).map(hash);
        if(key!=='reference')types.compare(ref,await types.surface(js,selected),identity);
        const api=await moduleAt(js);
        assert.deepEqual(stem==='tagged'?taggedResults.check(api,results):
          taggedResults.checkOne(api,results,stem),expected);
      }
    }
  }
  if (check === indexedEdits.check) {
    matchPair(file('aeneas.mjs'),file('llbc.mjs'));
    for (const name of names) {
      const bindings=file(name+'-bindings.json');
      for (const [route,binary] of [['reference',reference],['llbc',llbc]]) {
        const js=file(name+'-'+route+'.mjs');
        absent(pair(js));
        success(run(binary,[file(module+'.llbc'),js,bindings],{PATH:''}),route);
        if (route==='reference') matchReference(js,file(name+'-legacy.mjs'));
      }
      matchPair(file(name+'.mjs'),file(name+'-llbc.mjs'));
      const ref=await types.surface(file(name+'-reference.mjs'),[name]);
      for (const route of ['reference','llbc','aeneas']) {
        const js=file(name+(route==='aeneas'?'':'-'+route)+'.mjs');
        artifacts[name+'-'+route]=pair(js).map(hash);
        if (route!=='reference') types.compare(ref,await types.surface(js,[name]),{[name]:name});
        assert.deepEqual(check(await moduleAt(js),results,[name]),indexedEdits.individual[name]);
      }
    }
  }
  if (check === stores.check) {
    for (const name of ['fresh', 'ignore', 'identity']) {
      const bindings = file(name + '-bindings.json');
      for (const [route, binary] of [['reference', reference], ['llbc', llbc]]) {
        const js = file(name + '-' + route + '.mjs');
        absent(pair(js));
        success(run(binary, [file(module + '.llbc'), js, bindings], {PATH: ''}), route);
        if (route === 'reference') matchReference(js, file(name + '-legacy.mjs'));
      }
      const ref = await types.surface(file(name + '-reference.mjs'), [name]);
      for (const route of ['reference', 'llbc', 'aeneas']) {
        const js = file(name + '-' + route + '.mjs');
        artifacts[name + '-' + route] = pair(js).map(hash);
        if (route !== 'reference') types.compare(ref, await types.surface(js, [name]), {[name]: name});
        assert.equal(stores.byValue(await moduleAt(js), name), name === 'fresh' ? 10 : 8);
      }
    }
  }
  types.check();
  save(file('comparison.json'), {complete: true, reference: hash(reference), llbc: hash(llbc),
    proofReceipt: hash(file('report.json')), artifacts, result: proof.result});
  console.log(directory, 'against native Rust, reference, LLBC and Aeneas', proof.result);
}

await replay('aeneas-option-inputs', 'Optional', optionInputs);
await replay('aeneas-nested-options', 'Optional', nestedOptions);
await replay('aeneas-option-arithmetic', 'Optional', optionArithmetic);
await replay('aeneas-enum-results', 'Conversions', enumResults);
await replay('aeneas-direct-results', 'Difference', scalarResults.direct);
await replay('aeneas-scalar-results', 'Difference', scalarResults);
await replay('aeneas-tagged-results', 'Probe', taggedResults.whole);
await replay('aeneas-word-outputs', 'Payload', wordOutputs);
await replay('aeneas-pick-outputs', 'Payload', wordOutputs.either);
await replay('aeneas-tagged-reads', 'Payload', tagged.borrowed);
await replay('aeneas-direct-reads', 'Payload', tagged.direct);
await replay('aeneas-mapped-reads', 'Payload', tagged.mapped);
await replay('aeneas-paired-reads', 'Payload', paired);
await replay('aeneas-copy-projections', 'Generics', copyProjections);
await replay('aeneas-instances', 'Generics', instances);
await replay('aeneas-generic-module', 'Generics', genericModule);
await replay('aeneas-standalone-json', 'Full', standaloneModel);
await replay('aeneas-collection-actions', 'Action', collectionActions);
await replay('aeneas-collection-actions/writes', 'Action', collectionWrites);
await replay('aeneas-collection-actions/views', 'Action', collectionViews);
await replay('aeneas-collection-actions/model', 'Action', collectionModel);
await replay('aeneas-codec-actions', 'TodoMvcModel', collectionActions);
await replay('aeneas-codec-actions/writes', 'TodoMvcModel', collectionWrites);
await replay('aeneas-codec-actions/views', 'TodoMvcModel', collectionViews);
await replay('aeneas-codec-actions/model', 'TodoMvcModel', collectionModel);
await replay('aeneas-storage-text', 'TodoMvcModel', storageText);
await replay('aeneas-selected-loops', 'Full', selectedLoops);
await replay('aeneas-outer-break', 'Full', outerBreak);
await replay('aeneas-loop-module', 'Full', loopModule);
await replay('aeneas-enum-helpers', 'Numeric', enumHelpers);
await replay('aeneas-option-field-sums', 'SampleModule', optionSums);
await replay('aeneas-word-methods', 'WordBits', wordMethods);
await replay('aeneas-sections', 'Sections', sections);
await replay('aeneas-mixed-reads', 'Mixed', mixed);
await replay('aeneas-mixed-result-reads', 'MixedReceivers', receiversMixed);
await replay('aeneas-mixed-text-reads', 'MixedViews', textReadsMixed);
await replay('aeneas-mixed-borrowed-writes', 'Writes', writesMixed);
await replay('aeneas-payload-records', 'Payload', payloadRecords);
await replay('aeneas-nested-outputs', 'Payload', nestedOutputs);
await replay('aeneas-nested-reads', 'Payload', nestedReads);
await replay('aeneas-payload-module', 'Payload', payloadModule, 12);
await replay('aeneas-record-module', 'Probe', recordModule);
await replay('aeneas-scalar-dispatch', 'Dispatch', scalarDispatch);
await replay('aeneas-boolean-map', 'MapSource', booleanMap);
await replay('aeneas-indexed-edits', 'Linked', indexedEdits);
await replay('aeneas-live-copy', 'Linked', liveCopy);
await replay('aeneas-live-selection', 'Linked', liveSelection, 4);
await replay('aeneas-live-selection-second', 'Linked', liveSelection, 4);
await replay('aeneas-payload-observers', 'Payload', payloadObservers);
await replay('aeneas-signed-copy-records', 'Generics', signedCopyRecords);
for (const cases of [...companions,...receivers]) await replay(cases.directory, 'Companion', cases);
await replay('aeneas-promoted-choices', 'Promoted', promoted);
await replay('aeneas-owned-literals', 'Owned', owned);
await replay('aeneas-finite-vector', 'Bound', finiteVector);
await replay('aeneas-field-arithmetic', 'Fields', fields);
await replay('aeneas-field-paths', 'Paths', paths);
await replay('aeneas-owned-projection', 'Projection', ownedProjection);
await replay('aeneas-vector-module', 'Probe', vectorModule);
await replay('aeneas-consumed', 'Consumed', consumed);
await replay('aeneas-field-stores', 'Stores', stores);
