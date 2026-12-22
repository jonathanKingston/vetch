// Two different source operations in each module. Keep the public order
// from the frozen command and compile both single-root views independently.
import {profiles as records} from './records.mjs';
import {profiles as sequences} from './sequences.mjs';
import {profiles as sums} from './sums.mjs';
import {profiles as texts} from './texts.mjs';

const rec = records.extra, seq = sequences.extra;
const {complex_flag: flag, complex_check: check} = sums.extra;

function combined(first, last, options = first) {
  return {all: {...options, name: first.name, names: [first.name, last.name]}, first, last};
}

function mode(mode, field) {
  return {mode, field, target: true, flags: [mode]};
}

export const profiles = {
  modules: {
    mix_complex_flag_complex_check: combined(flag, check),
    mix_words_nested_complex_tags: combined(seq.words_nested, seq.complex_tags),
    mix_complex_opt_complex_build: combined(seq.complex_opt, seq.complex_build),
    mix_complex_build_complex_one: combined(seq.complex_build, rec.complex_one),
    mix_complex_flip_complex_one: combined(rec.complex_flip, rec.complex_one,
      {mode: '--mixed-products', target: true}),
    mix_words_put_complex_addr: combined(seq.words_put, rec.complex_addr,
      mode('--mixed-borrowed-writes', 'mixed_aeneas_borrowed_writes')),
    mix_text_norm_words_bit: combined(texts.extra.text_norm, {...seq.words_bit, external: 'text'}, {
      mode: '--mixed-text-reads', flags: ['--borrowed-text', '--mixed-text-reads'], target: true,
      boundary: 'text', external: 'text', field: 'mixed_aeneas_text_index'
    }),
    mix_complex_flag_words_at: combined(flag, seq.words_at,
      mode('--mixed-result-reads', 'mixed_aeneas_result_index'))
  }
};
