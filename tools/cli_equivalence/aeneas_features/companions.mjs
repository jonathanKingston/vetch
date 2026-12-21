// Each selected module contains two independent roots. Check the original
// all/first/last commands with separate ordered export documents.
import {profiles as records} from './records.mjs';
import {profiles as sequences} from './sequences.mjs';
import {profiles as sums} from './sums.mjs';
import {profiles as texts} from './texts.mjs';
import {profiles as words} from './words.mjs';

export function companion(first, contract = {}) {
  return {
    all: {...first, ...contract, names: [first.name, 'plus']},
    first,
    last: {name: 'plus', external: first.external}
  };
}

export const profiles = {
  modules: {
    with_signed_shift: companion(words.extra.signed_shift),
    with_signed_uns: companion(words.extra.signed_uns),
    with_signed_fun: companion(words.extra.signed_fun),
    with_signed_neg: companion(words.extra.signed_neg),
    with_text_is_empty: companion({...texts.extra.text_is_empty, external: 'text'}),
    with_words_source: companion(sequences.extra.words_source),
    with_complex_flag: companion(sums.extra.complex_flag),
    with_complex_check: companion(sums.extra.complex_check),
    with_words_take: companion(sequences.extra.words_take),
    with_words_drop_item: companion(sequences.extra.words_drop_item),
    with_complex_toggle: companion(records.extra.complex_toggle),
    with_text_pass: companion(texts.extra.text_pass),
    with_text_norm: companion(texts.extra.text_norm)
  }
};
