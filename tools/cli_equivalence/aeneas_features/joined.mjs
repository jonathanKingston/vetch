// A live operation and a checked scalar offset in the same Rust module.
// Select the mixed contract only for the complete list.
import {companion} from './companions.mjs';
import {profiles as sequences} from './sequences.mjs';
import {profiles as sums} from './sums.mjs';
import {profiles as words} from './words.mjs';
import {profiles as records} from './records.mjs';
import {profiles as texts} from './texts.mjs';

const mixed = (mode, field) => ({mode, flags: [mode], field});
const read = mixed('--mixed-vector-reads', 'mixed_aeneas_index');
const write = mixed('--mixed-vector-updates', 'mixed_aeneas_update');
const seq = sequences.extra;
const rec = records.extra;

export const profiles = {
  modules: {
    with_words_lookup: companion(seq.words_lookup, read),
    with_words_at: companion(seq.words_at, read),
    with_words_shared: companion(seq.words_shared, read),
    with_words_bit: companion(seq.words_bit, read),
    with_words_nested: companion(seq.words_nested, read),
    with_words_transfer: companion(seq.words_transfer, write),
    with_words_put: companion(seq.words_put, write),
    with_complex_tags: companion(seq.complex_tags, read),
    with_complex_add: companion(seq.complex_add, write),
    with_complex_opt: companion(seq.complex_opt),
    with_complex_build: companion(seq.complex_build),
    with_complex_either: companion(sums.extra.complex_either),
    with_signed_oi: companion(sums.extra.signed_oi),
    with_signed_x: companion(words.extra.signed_x),
    with_signed_div: companion(words.extra.signed_div),
    with_complex_one: companion(rec.complex_one),
    with_complex_by_ref: companion(rec.complex_by_ref),
    with_complex_flip: companion(rec.complex_flip),
    with_complex_addr: companion(rec.complex_addr),
    with_complex_inc: companion(rec.complex_inc),
    with_text_keep: companion(texts.extra.text_keep)
  }
};
