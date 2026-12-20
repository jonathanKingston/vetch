//! Fixed-size scalar arrays in the default emitter. Values copy on LLBC
//! Copy, shared borrows share storage, and mutable elements point at a slot.
use super::*;

#[derive(PartialEq, Clone, Copy)]
pub(super) struct Layout {
    pub len: u32,
    pub byte: bool,
}

impl Type {
    pub(super) fn fixed(&self) -> Option<Layout> {
        let Type::Array(item, size, None) = self else {
            return None;
        };
        let n: Untagged<Constant> = decode(size).ok()?;
        let ConstantKind::Integer(IntegerConstant::Unsigned(width, value)) = &n.get().kind else {
            return None;
        };
        let byte = item.get().unsigned("U8");
        if width != "Usize"
            || !n.get().ty.get().unsigned("Usize")
            || !(byte || item.get().unsigned("U32"))
        {
            return None;
        }
        Some(Layout {
            len: value.parse().ok()?,
            byte,
        })
    }

    pub(super) fn blocks(&self) -> Option<Layout> {
        let Type::Slice(item, None) = self else {
            return None;
        };
        item.get().fixed()
    }

    fn mutable_words(&self) -> bool {
        matches!(self, Type::Ref(_, t, Mutability::Mut)
            if matches!(t.get(), Type::Slice(i, None) if i.get().unsigned("U32")))
    }

    fn array_table(&self) -> bool {
        matches!(self, Type::Array(item, _, None) if item.get().fixed().is_some())
    }

    pub(super) fn array_value(&self) -> bool {
        self.fixed().is_some() || self.array_table()
    }
}

pub(super) const BOUNDARY: &str = r#"function $fixed(a, n, byte, mutable) {
  const typed = byte ? a instanceof Uint8Array : a instanceof Uint32Array;
  if ((!typed && !Array.isArray(a)) || a.length !== n) throw new TypeError("Invalid fixed array");
  if (!typed) {
    for (let i = 0; i < n; i++) {
      const slot = Object.getOwnPropertyDescriptor(a, i);
      if (!slot || !Number.isInteger(slot.value) || slot.value < 0 ||
          slot.value > (byte ? 255 : 0xffffffff) || (mutable && !slot.writable))
        throw new TypeError("Invalid fixed array element");
    }
  }
}
function $disjoint(a, b) {
  if (a === b || (ArrayBuffer.isView(a) && ArrayBuffer.isView(b) &&
      a.buffer === b.buffer && a.byteOffset < b.byteOffset + b.byteLength &&
      b.byteOffset < a.byteOffset + a.byteLength)) throw new TypeError("Aliased mutable array");
}"#;

// Keep a distinct location for each borrow. Share accessor functions on
// the prototype instead of creating two closures on every iteration.
pub(super) const SLOT: &str = r#"class $ArraySlot {
  constructor(array, i) {
    this.array = array;
    this.i = i;
  }
  get() { return this.array[this.i]; }
  set(x) { this.array[this.i] = x; }
}
function $slot(array, i) {
  if (i >= array.length) throw new Error("Rust panic");
  return new $ArraySlot(array, i);
}"#;

pub(super) const WRITE: &str = r#"function $overwrite(target, source) {
  for (let i = 0; i < target.length; i++) target[i] = source[i];
}"#;

impl FunctionEmitter<'_> {
    pub(super) fn array_parameter(
        &mut self,
        ty: &Type,
        arg: &str,
        lines: &mut Vec<String>,
        borrows: &mut Vec<(String, bool, bool)>,
    ) -> Option<String> {
        let Type::Ref(_, inner, kind) = ty else {
            return None;
        };
        let mutable = *kind == Mutability::Mut;
        let blocks = !mutable && inner.get().blocks().is_some();
        let layout = if blocks {
            inner.get().blocks()?
        } else {
            inner.get().fixed()?
        };
        let Layout { len, byte } = layout;
        self.emission.helpers.insert(Helper::Fixed);
        let typed = if byte { "Uint8Array" } else { "Uint32Array" };
        let mut shape = format!("Array<number> | {typed}");
        if blocks {
            lines.push(format!(
                "  if (!Array.isArray({arg})) throw new TypeError(\"Expected a slice of blocks\");"
            ));
            shape = format!("Array<{shape}>");
        }
        let item = if blocks { "$block" } else { arg };
        if blocks {
            lines.push(format!("  for (let $i = 0; $i < {arg}.length; $i++) {{"));
        }
        if blocks {
            lines.push(format!(
                "    const $block = Object.getOwnPropertyDescriptor({arg}, $i)?.value;"
            ));
        }
        let indent = if blocks { "    " } else { "  " };
        lines.push(format!("{indent}$fixed({item}, {len}, {byte}, {mutable});"));
        for (previous, other_mut, other_blocks) in borrows.iter() {
            if mutable || *other_mut {
                if *other_blocks {
                    lines.push(format!(
                        "{indent}for (const $b of {previous}) $disjoint({item}, $b);"
                    ));
                } else {
                    lines.push(format!("{indent}$disjoint({item}, {previous});"));
                }
            }
        }
        if blocks {
            lines.push("  }".into());
        }
        borrows.push((arg.into(), mutable, blocks));
        Some(format!("{arg}: {shape}"))
    }
}

impl FunctionEmitter<'_> {
    pub(super) fn array_call(
        &mut self,
        meta: &ItemMeta,
        name: &str,
        operands: &[Operand],
        args: &[String],
        dest: &Type,
    ) -> Option<String> {
        let path: Vec<_> = meta.name.iter().filter_map(PathPart::ident).collect();
        let joined = args.join(", ");
        match (path.as_slice(), operands) {
            (["core", "slice", "len"], [a])
                if matches!(a.ty(), Type::Ref(_, inner, Mutability::Shared) if inner.get().blocks().is_some())
                    && dest.unsigned("Usize") =>
            {
                Some(format!("{joined}.length"))
            }
            (["core", "array", "repeat"], [v]) => {
                let layout = dest.fixed()?;
                if !v.ty().unsigned(if layout.byte { "U8" } else { "U32" }) {
                    return None;
                }
                Some(format!("Array({}).fill({joined})", layout.len))
            }
            (["core", "array", "index_mut" | "index"], [a, i]) if i.ty().unsigned("Usize") => {
                let (Type::Ref(_, base, kind), Type::Ref(_, out, to)) = (a.ty(), dest) else {
                    return None;
                };
                let Type::Array(element, ..) = base.get() else {
                    return None;
                };
                if kind != to || (*kind == Mutability::Mut) != (name == "index_mut") {
                    return None;
                }
                if let Some(layout) = base.get().fixed() {
                    if !out.get().unsigned(if layout.byte { "U8" } else { "U32" }) {
                        return None;
                    }
                } else if *kind == Mutability::Mut
                    || !base.get().array_table()
                    || element.get().fixed() != out.get().fixed()
                {
                    return None;
                }
                if *kind == Mutability::Mut {
                    self.emission.helpers.insert(Helper::Slot);
                    Some(format!("$slot({joined})"))
                } else {
                    self.emission.helpers.insert(Helper::Index);
                    Some(format!("$index({joined})"))
                }
            }
            (["core", "array", "as_mut_slice"], [a])
                if matches!(a.ty(), Type::Ref(_,t,Mutability::Mut) if t.get().fixed().is_some_and(|l| !l.byte))
                    && dest.mutable_words() =>
            {
                Some(joined)
            }
            (["core", "slice", "iter_mut"], [a])
                if a.ty().mutable_words() && self.module.slice_iter(dest, "IterMut", "U32") =>
            {
                Some(format!("{{ array: {joined}, index: 0 }}"))
            }
            (["core", "slice", "chunks_exact"], [a, size])
                if a.ty().borrowed_bytes()
                    && size.ty().unsigned("Usize")
                    && self.module.slice_iter(dest, "ChunksExact", "U8") =>
            {
                self.emission.helpers.extend([Helper::Slot, Helper::Chunks]);
                Some(format!("$chunks({joined})"))
            }
            (["core", "iter", "traits", "iterator", "Iterator", "zip"], [a, b])
                if self.module.slice_iter(a.ty(), "IterMut", "U32")
                    && self.module.slice_iter(b.ty(), "ChunksExact", "U8")
                    && self.module.word_zip(dest) =>
            {
                Some(format!("{{ words: {}, bytes: {} }}", args[0], args[1]))
            }
            (["core", "iter", "traits", "collect", "into_iter"], [a])
                if self.module.word_zip(a.ty()) && self.module.word_zip(dest) =>
            {
                Some(joined)
            }
            (["core", "iter", "adapters", "zip", "next"], [a])
                if matches!(a.ty(),Type::Ref(_,t,Mutability::Mut) if self.module.word_zip(t.get()))
                    && matches!(self.module.iterator_item(dest), Some(Untagged::Untagged(Type::Adt(tuple))) if zip_item(&tuple)) =>
            {
                self.emission.helpers.extend([Helper::Slot, Helper::Chunks]);
                Some(format!("$zip_next({joined})"))
            }
            (["core", "convert", "try_into"], [a]) if a.ty().borrowed_bytes() => {
                let n = self.module.converted_len(dest)?;
                Some(format!(
                    "({joined}.length === {n} ? {{ ok: Array.from({joined}) }} : {{ err: null }})"
                ))
            }
            (["core", "result", "unwrap"], [a])
                if self
                    .module
                    .converted_len(a.ty())
                    .is_some_and(|n| dest.fixed() == Some(Layout { len: n, byte: true })) =>
            {
                self.emission.helpers.insert(Helper::UnwrapOk);
                Some(format!("$unwrap_ok({joined})"))
            }
            (["core", "num", "from_be_bytes"], [a])
                if dest.unsigned("U32")
                    && a.ty().fixed() == Some(Layout { len: 4, byte: true }) =>
            {
                Some(format!(
                    "((({joined}[0] << 24) | ({joined}[1] << 16) | ({joined}[2] << 8) | {joined}[3]) >>> 0)"
                ))
            }
            _ => None,
        }
    }
}

pub(super) const CHUNKS: &str = r#"function $chunks(array, size) {
  if (size === 0) throw new Error("Rust panic");
  return { array, size, offset: 0 };
}
function $zip_next(zip) {
  const { words, bytes } = zip;
  if (words.index >= words.array.length) return null;
  const slot = $slot(words.array, words.index++);
  const start = bytes.offset;
  if (start + bytes.size > bytes.array.length) return null;
  bytes.offset += bytes.size;
  return { value: [slot, bytes.array.slice(start, bytes.offset)] };
}"#;

fn pair(adt: &Adt) -> Option<(Untagged<Type>, Untagged<Type>)> {
    let [a, b] = adt.generics.get("types")?.as_slice() else {
        return None;
    };
    Some((decode(a).ok()?, decode(b).ok()?))
}

pub(super) fn zip_item(adt: &Adt) -> bool {
    adt.builtin.as_deref() == Some("Tuple")
        && pair(adt).is_some_and(|(word, bytes)| {
            matches!(word.get(), Type::Ref(_,inner,Mutability::Mut) if inner.get().unsigned("U32"))
                && bytes.get().borrowed_bytes()
        })
}

impl Module {
    fn core_type(&self, ty: &Type, path: &[&str]) -> bool {
        let Type::Adt(adt) = ty else { return false };
        self.records.get(&adt.id).is_some_and(|decl| {
            !decl.item_meta.is_local
                && decl
                    .item_meta
                    .name
                    .iter()
                    .map(PathPart::ident)
                    .eq(path.iter().copied().map(Some))
        })
    }

    fn slice_iter(&self, ty: &Type, name: &str, width: &str) -> bool {
        let Type::Adt(adt) = ty else { return false };
        self.core_type(ty, &["core", "slice", "iter", name])
            && matches!(adt.generics.get("types").map(Vec::as_slice),Some([t])
                if decode::<Untagged<Type>>(t).is_ok_and(|item| item.get().unsigned(width)))
    }

    pub(super) fn word_zip(&self, ty: &Type) -> bool {
        let Type::Adt(adt) = ty else { return false };
        self.core_type(ty, &["core", "iter", "adapters", "zip", "Zip"])
            && pair(adt).is_some_and(|(a, b)| {
                self.slice_iter(a.get(), "IterMut", "U32")
                    && self.slice_iter(b.get(), "ChunksExact", "U8")
            })
    }

    pub(super) fn iterator_item(&self, ty: &Type) -> Option<Untagged<Type>> {
        let Type::Adt(adt) = ty else { return None };
        if !self.is_option(adt) {
            return None;
        }
        let [item] = adt.generics.get("types")?.as_slice() else {
            return None;
        };
        decode(item).ok()
    }

    pub(super) fn fixed_iter_option(&self, ty: &Type) -> bool {
        matches!(self.iterator_item(ty), Some(Untagged::Untagged(Type::Ref(_,inner,Mutability::Shared))) if inner.get().fixed().is_some())
    }

    fn converted_len(&self, ty: &Type) -> Option<u32> {
        let Type::Adt(adt) = ty else { return None };
        if !self.is_result(adt) {
            return None;
        }
        let (a, e) = pair(adt)?;
        let layout = a.get().fixed()?;
        (layout.byte && self.core_type(e.get(), &["core", "array", "TryFromSliceError"]))
            .then_some(layout.len)
    }
}
