// Shared ordered section descriptions for the frozen vector and record
// fixtures. The per-section kernels and role-specific controls run separately.

export const vectorGroups = [
  ['read', [0, 1, 2, 6], 'live_aeneas_index', '--live-vector-reads'],
  ['nested', [7], 'live_aeneas_index', '--live-vector-reads'],
  ['update', [4, 5], 'live_aeneas_update', '--live-vector-updates'],
  ['take', [8], 'live_aeneas_remove_front', '--live-front-removal'],
  ['remove', [3], 'live_aeneas_remove_front', '--live-front-removal'],
  ['unit', [9], 'private_aeneas_result', '--borrowed-text', '--vector-append', '--private-product-results'],
];

export const recordGroups = [
  ['arithmetic', [0,2], 'fields', null],
  ['updates', [1,4], 'write', null],
  ['toggle', [3], 'pair', 'live_aeneas_pair', '--live-pair-updates'],
  ['increment', [5], 'write', null, '--wrapping-stores'],
  ['options', [6,7], 'record_options', 'live_aeneas_record_options', '--record-options'],
  ['rows', [8], 'read_vector', 'live_aeneas_index', '--live-vector-reads'],
  ['new', [9], 'write_vector', 'live_aeneas_update', '--live-vector-updates'],
  ['results', [10,11], 'result_input', 'live_aeneas_result_input', '--result-inputs'],
  ['nested', [12], 'option_input', 'live_aeneas_option_input', '--option-inputs'],
];
