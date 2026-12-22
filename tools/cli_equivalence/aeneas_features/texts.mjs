// Unchanged owned and borrowed text. The original Charon declarations
// disambiguate returned views and moved Strings from mutable receivers.
const text = {mode: '--text-values', boundary: 'text'};
const borrowed = {...text, external: 'split', flags: ['--borrowed-text']};
const returned = {...text, target: true, flags: ['--borrowed-text', '--string-choices']};
export const profiles = {
  isolated: {
    strings_0: {name: 'empty', ...borrowed},
    strings_4: {name: 'own', ...text, target: true},
    strings_7: {name: 'copy', ...borrowed}
  },
  extra: {
    text_pass: {name: 'pass', ...returned},
    text_keep: {name: 'keep', ...text, target: true},
    text_is_empty: {name: 'is_empty', ...borrowed},
    text_norm: {name: 'norm', ...returned, external: 'text'},
    text_change: {name: 'change', ...text, target: true, external: 'replacement', flags: ['--literal-replacement']}
  }
};
