// Owned and borrowed scalar payloads, plus byte-slice guards.
const some = value => ({value});
const u32 = [-0, 0, 1, 3, 0x80000000, 0xffffffff];
const i32 = [-0x80000000, -1, 0, 1, 0x7fffffff];
const slices = [[], [0], [255], [9, 17, 3], [127, 128, 254, 255]].map(b => Uint8Array.from(b));
const bytes = name => ({name, target: true, mode: '--bounded-byte-slices64'});

export const inputs = {
  optional_u32: u32.flatMap(x => [[x, false], [x, true]]),
  optional_bool: [[false], [true]],
  optional_i: i32.map(x => [x]),
  optional_in: [[null], ...u32.map(x => [some(x)])],
  read_if: slices.flatMap(b => u32.map(i => [b, i])),
  bytes_head: slices.map(b => [b]),
  byte_sum: slices.map(b => [b])
};
export const profiles = {
  audit: {
    optional_u32: {name: 'optional_u32'},
    optional_bool: {name: 'optional_bool'},
    optional_i: {name: 'optional_i', boundary: 'options', mode: '--option-values', flags: ['--option-values']},
    optional_in: {name: 'optional_in', target: true, boundary: 'options', mode: '--option-inputs',
      flags: ['--option-inputs'], field: 'live_aeneas_option_input'},
    bytes_head: {name: 'bytes_head', target: true},
    read_if: bytes('read_if'),
    byte_sum: {...bytes('byte_sum'), helper: 'byte_sum_loop'}
  }
};
