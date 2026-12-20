// Shared extraction and replay inventory. Keep the native column order
// explicit where only a subset of functions is selected.
export const groups = {
  mixedTransfers: ['mixed_transfers', ['put','plus','moved','pack']],
  mixedAppends: ['mixed_appends', ['add','plus','add_flag']],
  recordOffsets: ['record_options/offsets', ['opt','enabled','build','plus']],
  recordOptions: ['record_options/values', ['opt','enabled','build']],
  mixedProjections: ['mixed_projections', ['tags','inner','plus','active','nested','flag']],
  optionalWords: ['optional_vector', ['first','next']],
  optionalFlags: ['optional_bool_vector', ['first','next']],
  pushFront: ['push_remove', ['update']],
  rowFront: ['row_removal', ['front']],
  wordFront: ['word_removal', ['shift']],
  ownedFront: ['word_removal', ['take']],
  realReads: ['numeric_vectors', ['real_read','real_first']],
  signedReads: ['numeric_vectors', ['signed_read','signed_first']],
  signedWrites: ['numeric_vectors', ['signed_put','signed_pack','signed_pass']],
  fixed: ['../llbc_temp_arrays', ['pair','repeat','arithmetic','offset','sum']],
  offsets: ['vector_offsets', ['after','before','far','flag']],
  index: ['vector_index', ['lookup','at','shared']],
  paired: ['paired_reads', ['sum','difference']],
  field: ['vector_field', ['head','enabled']],
  rowWrites: ['record_vectors/values', ['add','add_flag']],
  wrappingStore: ['wrapping_store', ['inc','plus']],
  boolReload: ['store_reload', ['toggle']],
  wordReload: ['store_reload', ['add_one']],
  nestedRows: ['nested_vectors/values', ['nested','inner','flag']],
  rows: ['record_vectors/values', ['tags','active']],
  transfers: ['bool_vectors', ['moved','put','pack']],
  pushes: ['ordered_pushes', ['append','reorder','repeat','four']],
};
export function selection(key) {
  const [stem,names] = groups[key];
  if(key==='mixedTransfers'||key==='mixedAppends')return {
    names,source:stem+'.rs',mode:'--mixed-vector-updates',envelope:'mixed_aeneas_update',mixedUpdate:true
  };
  if(key==='wrappingStore')return {names,source:stem+'.rs',mode:'--live-record-updates',exportMode:'--wrapping-stores'};
  if(key==='boolReload'||key==='wordReload')return {names,source:stem+'.rs',mode:'--live-pair-updates',envelope:'live_aeneas_pair'};
  if(key==='recordOptions'||key==='recordOffsets')return {names,source:stem+'.rs',mode:'--record-options',envelope:'live_aeneas_record_options'};
  if(key==='mixedProjections')return {names,source:stem+'.rs',mode:'--mixed-vector-reads',envelope:'mixed_aeneas_index'};
  if(key==='fixed')return {names,source:stem+'.rs',fixed:true};
  const update = key === 'rowWrites' || key === 'transfers' || key === 'pushes' || key === 'signedWrites';
  const removal = key === 'pushFront' || key === 'rowFront' || key === 'wordFront' || key === 'ownedFront';
  const real = key === 'realReads';
  const signed = key === 'signedReads' || key === 'signedWrites';
  return {
    names, update, signed, real, removal, source:stem+'.rs',
    optional:key==='optionalWords'||key==='optionalFlags',
    mode:removal?'--live-front-removal':real?'--live-f64-reads':update?'--live-vector-updates':'--live-vector-reads',
    envelope:removal?'live_aeneas_remove_front':real?'live_aeneas_f64_index':update?'live_aeneas_update':'live_aeneas_index',
  };
}
