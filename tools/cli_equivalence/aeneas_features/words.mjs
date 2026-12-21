// Standalone signed and unsigned word commands. Remainder needs the
// original target witness. Negation links the pinned core::num identity.
const word = name => ({name, mode: '--word-bits', flags: ['--word-bits']});
const checked = name => ({name, mode: '--checked-words', flags: ['--checked-words'], boundary: 'options'});

export const profiles = {
  isolated: {
    numbers_5: word('shifted'),
    numbers_9: word('sneg'),
    numbers_10: {
      name: 'mod_signed', mode: '--signed-remainder', flags: ['--signed-remainder'],
      field: 'guarded_signed_rem', target: true
    }
  },
  extra: {
    signed_x: checked('x'),
    signed_shift: word('shift'),
    signed_uns: word('uns'),
    signed_div: checked('div'),
    signed_fun: {
      name: 'fun', mode: '--scalar-results', flags: ['--scalar-results'], field: 'aeneas_scalar_results'
    },
    signed_neg: {...word('neg'), external: 'wrappingNeg'}
  }
};
