// Selection changes the list of exported roots, never the Rust input.
// All five text functions are translated from the same witnessed Pattern.
import {profiles as texts} from './texts.mjs';

const {text_pass: pass, text_norm: norm, text_change: change} = texts.extra;

export const profiles = {
  modules: {
    all_text: {
      all: {...change, names: ['pass', 'keep', 'is_empty', 'change', 'norm']},
      first: {...pass, external: change.external},
      last: {...norm, external: change.external}
    }
  }
};
