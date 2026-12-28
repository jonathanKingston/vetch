// The hand-written differential corpus can use arbitrary Rust formatting,
// aliases, comments and cfg attributes. Discover its free functions after
// extraction, before either the emitter or the test driver runs.
import { llbcDecls, llbcPath } from './llbc.mjs';

function scalar(type, name) {
  const value = type?.Untagged?.Scalar;
  if (value === 'Bool') return 'bool';
  if (value?.Float === 'F64') return 'f64';
  if (value?.Integer?.Signed === 'I32') return 'i32';
  const unsigned = value?.Integer?.Unsigned;
  if (['U8', 'U32', 'U64'].includes(unsigned)) return unsigned.toLowerCase();
  throw new Error(`unsupported differential signature for ${name}: expected u8, u32, i32, u64, f64 or bool`);
}

export function scalarExports(document) {
  if (document.has_errors) throw new Error('cannot compare an incomplete Charon extraction');
  const exports = new Map();
  for (const fn of llbcDecls(document.translated.fun_decls)) {
    if (fn?.src !== 'Normal' || !fn.item_meta.is_local || !fn.item_meta.attr_info.public) continue;
    const path = llbcPath(fn.item_meta.name);
    if (path.length !== 2) continue; // Only free functions at the crate root.
    const name = path[1].Ident?.[0];
    if (!name || exports.has(name)) throw new Error('missing or duplicate differential export name');
    const { inputs, output, is_unsafe, is_variadic } = fn.signature;
    if (fn.item_meta.has_errors || is_unsafe || is_variadic ||
        fn.generics.types.length || fn.generics.const_generics.length) {
      throw new Error(`expected a safe monomorphic function for differential export ${name}`);
    }
    exports.set(name, { name, params: inputs.map(type => scalar(type, name)), ret: scalar(output, name) });
  }
  if (!exports.size) throw new Error('no public scalar functions at the crate root');
  return exports;
}
