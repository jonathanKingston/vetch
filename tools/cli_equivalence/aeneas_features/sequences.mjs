// Fixed cases from isolated.jsonl and extra.jsonl. All profiles are
// selected by the test before compilation.
import {selection} from '../../aeneas_live_vector_cases.mjs';

function live(group, name) {
  const {mode, envelope, removal} = selection(group);
  return {name, target: true, mode, flags: [mode], field: envelope, ...(removal ? {external: 'front'} : {})};
}
const fresh = {flags: ['--vector-append'], mode: '--fresh-vectors'};

export const profiles = {
  isolated: {
    arrays_0: {name: 'byte_at', target: true, mode: '--bounded-byte-slices64'},
    arrays_3: {name: 'fixed', target: true},
    arrays_5: {name: 'bucket', ...fresh},
    arrays_6: live('index', 'first'),
    arrays_7: live('transfers', 'push'),
    arrays_8: live('transfers', 'push_ref')
  },
  extra: {
    words_lookup: live('index', 'lookup'),
    words_at: live('index', 'at'),
    words_shared: live('index', 'shared'),
    words_drop_item: live('wordFront', 'drop_item'),
    words_transfer: live('transfers', 'transfer'),
    words_put: live('transfers', 'put'),
    words_bit: live('index', 'bit'),
    words_nested: live('nestedRows', 'nested'),
    words_take: live('ownedFront', 'take'),
    words_source: {name: 'source', ...fresh},
    complex_opt: live('recordOptions', 'opt'),
    complex_build: live('recordOptions', 'build'),
    complex_tags: live('rows', 'tags'),
    complex_add: live('rowWrites', 'add')
  }
};
