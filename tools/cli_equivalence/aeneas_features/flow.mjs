// Integer boundaries and all branches of the retained single-root cases.
const signed = [-0x80000000, -50000, -32, -1, -0, 0, 1, 2, 3, 7, 8, 11, 31, 32, 50000, 0x7fffffff];
const unsigned = [-0, 0, 1, 2, 3, 7, 8, 11, 31, 32, 0x80000000, 0xffffffff];
const pair = (a, b) => a.flatMap(x => b.map(y => [x, y]));
const unary = a => a.map(x => [x]);
const word = name => ({name, mode: '--word-bits', flags: ['--word-bits']});

export const boundaries = {
  shift: pair(signed, signed),
  neg_shift: pair(signed, unsigned),
  checked_twice: pair(signed, signed),
  explicit_if: unary(signed),
  select_signed: unary(signed),
  tuple: pair(unsigned, [false, true]),
  grouped: unary(unsigned)
};
// The signed ABI rejects -0. The separate controls exercise every
// excluded argument pair on both implementations.
export const inputs = Object.fromEntries(Object.entries(boundaries).map(([name, rows]) => {
  const signed = ['tuple', 'grouped'].includes(name) ? 0 : ['shift', 'checked_twice'].includes(name) ? 2 : 1;
  return [name, rows.filter(args => args.slice(0, signed).every(x => !Object.is(x, -0)))];
}));
export const profiles = {
  audit: {
    shift: word('shift'),
    neg_shift: word('neg_shift'),
    checked_twice: {name: 'checked_twice', mode: '--checked-words', flags: ['--checked-words']},
    explicit_if: word('explicit_if'),
    select_signed: {...word('select_signed'), external: 'signedPatterns'},
    tuple: {name: 'tuple'},
    grouped: {name: 'grouped'}
  }
};
