// The role descriptions are shared with the original full-module proof suites.
import {names as vectorNames} from '../../aeneas_vector_module_cases.mjs';
import {names as recordNames} from '../../aeneas_record_module_cases.mjs';
import {recordGroups, vectorGroups} from '../../aeneas_module_groups.mjs';
import {profiles as sequences} from './sequences.mjs';
import {profiles as records} from './records.mjs';
import {profiles as sums} from './sums.mjs';

const vectors = vectorGroups.map(([id, slots, field, ...flags]) => ({id, slots, field, flags}));
const products = recordGroups.map(([id, slots, role, field, ...flags]) => ({id, slots, role, field, flags}));

export const profiles = {
  modules: {
    all_words: {
      all: {names: vectorNames, mode: '--vector-module', target: true, external: 'front', sections: vectors,
        partition: 'expected a closed partition of named Aeneas vector roots'},
      first: {...sequences.extra.words_lookup, external: 'front'},
      last: {...sequences.extra.words_source, external: 'front'}
    },
    all_complex: {
      all: {names: recordNames, mode: '--record-module', target: true, boundary: 'options', sections: products,
        partition: 'expected a closed partition of named Aeneas record roots'},
      first: records.extra.complex_one,
      last: sums.extra.complex_either
    }
  }
};
