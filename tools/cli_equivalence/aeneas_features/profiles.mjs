// Explicit test selections for the owned entries of inventory/features.jsonl.
// No profile discovery or fallback. Roots and modes belong to the test caller.
const live = (mode, field, flags = [mode]) => ({
  target: true, mode, field: 'live_aeneas_' + field, flags
});
const read = live('--live-vector-reads', 'index');
const transfer = live('--live-vector-updates', 'update');
const remove = {...live('--live-front-removal', 'remove_front'), external: 'front'};
const stores = {target: true, mode: '--live-record-updates'};
const pair = live('--live-pair-updates', 'pair');
const option = {flags: ['--option-values'], mode: '--option-values'};
const result = live('--result-inputs', 'result_input');
const split = {external: 'split', flags: ['--borrowed-text'], mode: '--text-values', boundary: 'text'};
const fresh = {flags: ['--vector-append'], mode: '--fresh-vectors'};

export const profiles = {
  signedread: {name: 'read', flags: ['--signed-fields'], mode: '--live-products'},
  signchange: {name: 'set', ...stores, flags: ['--signed-stores']},
  nestedwrite: {name: 'write', ...stores},
  pair_mut: {name: 'copy', ...pair},
  swap_args: {name: 'update', ...stores},
  double_return: {name: 'mark', ...pair},
  bool_and: {name: 'both', mode: '--live-products'},
  nested_is: {name: 'maybe', flags: ['--option-values']},
  option_err: {name: 'to_result', ...live('--option-results', 'option_result'), boundary: 'options'},
  opt_signed: {name: 'to_i', ...option, boundary: 'options'},
  option_text: {name: 'to_text', ...option, boundary: 'text'},
  option_word: {name: 'first', ...read},
  result_text: {
    name: 'to_text', external: 'text', boundary: 'text',
    ...live('--text-results', 'text_result', ['--borrowed-text', '--text-results'])
  },
  result_signed: {name: 'signed', ...result},
  result_flip: {name: 'flip', ...result},
  result_record: {name: 'point', ...result},
  vecsigned: {name: 'get', ...read},
  vecsignedpush: {name: 'put', ...transfer},
  vecfloat: {name: 'get', ...live('--live-f64-reads', 'f64_index')},
  vecwordadd: {name: 'sum', ...read},
  vecwordall: {name: 'update', ...remove},
  vecappend: {name: 'append', ...transfer},
  vecwordindex: {name: 'get', ...read},
  vecnewbool: {name: 'make', ...fresh},
  vecnewtext: {
    name: 'make', ...fresh, flags: ['--borrowed-text', '--vector-append'],
    external: 'split', boundary: 'text'
  },
  vecgroup: {name: 'read', ...read},
  vecpoprow: {name: 'take', ...remove},
  vecid: {name: 'change', ...transfer},
  func_text: {name: 'trimmed', ...split},
  func_empty: {name: 'trimmed_empty', ...split},
  multi_text: {
    name: 'choose', flags: ['--borrowed-text', '--string-choices'],
    mode: '--text-values', boundary: 'text'
  },
  text_mut: {name: 'set', ...stores, flags: ['--text-stores'], boundary: 'text', external: 'text'},
  scalarcast: {name: 'cast', flags: ['--signed-casts'], mode: '--signed-casts'},
  arraylit: {name: 'at', target: true},
  arrayconst: {name: 'table', target: true},
  singleimport: {name: 'see', helper: 'helper', ...split}
};

export const needsBinary64 = ['fptrunc', 'fptoint', 'mixedrecord', 'f64write'];
export const refusedByReference = [
  'option_in', 'concat_text', 'text_field', 'widthbyte', 'boolword', 'wordguard'
];
