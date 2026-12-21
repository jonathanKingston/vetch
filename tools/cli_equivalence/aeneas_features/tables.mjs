// Fixed source inventory. Every one-root module is also selected by name.
// The four original bare/owned commands per program use the same scalar ABI.
const edge = [0, 1, 2, 3, 4, 255, 65536, 0x80000000, 0xfffffffe, 0xffffffff];
const index = edge.map(i => [i]);
const pairs = edge.flatMap(i => edge.map(j => [i, j]));
export const tables = {
  table: index,
  table_reordered: pairs,
  table_offset: index,
  table_plus: pairs,
  table_sum: pairs,
  table_choose: edge.flatMap(i => [[i, false], [i, true]]),
  table_rev: index,
  table_const: [[]],
  table_pair: index,
  table_4: edge.flatMap(i => [[11, 22, 33, i], [0xffffffff, 0, 1, i]])
};
export const profiles = {audit: Object.fromEntries(Object.keys(tables).map(name => [name, {name, target: true}]))};
