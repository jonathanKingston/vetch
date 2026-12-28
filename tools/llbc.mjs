// Views of Charon's indexed declaration slots. The returned objects are the
// original nodes so mutation checks still write and hash the native format.
export function llbcDecls(slots) {
  return slots.map(slot => slot.Ok ?? null);
}

export function llbcTables(crate) {
  const tables = {...crate};
  for (const key of ['fun_decls', 'type_decls', 'global_decls', 'trait_decls', 'trait_impls']) {
    if (tables[key]) tables[key] = llbcDecls(tables[key]);
  }
  return tables;
}

export function llbcPath(name) {
  const parts = [];
  while (name != null) {
    const {elem, parent} = name.Untagged;
    parts.push(elem);
    name = parent;
  }
  return parts.reverse();
}
