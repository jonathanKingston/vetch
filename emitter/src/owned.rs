//! Value representations for the opt-in owned collection subset.
use super::*;

#[derive(PartialEq, Eq)]
pub(super) enum OwnedType {
    Number,
    Byte,
    I32,
    F64,
    Bool,
    Text,
    TextMap,
    NumericEnum(Vec<u32>),
    List(Box<Self>),
    Option(Box<Self>),
    Record(Id, Vec<(String, Self)>),
    /// The `()` success of a `Result`.
    Unit,
    /// `Result<T, E>` as `{ ok: T }` or `{ err: E }`.
    Result(Box<Self>, Box<Self>),
}

pub(super) const OK_KEY: &str = "ok";
pub(super) const ERR_KEY: &str = "err";

impl OwnedType {
    pub(super) fn typescript(&self) -> String {
        match self {
            Self::Byte | Self::Number | Self::I32 | Self::F64 => "number".into(),
            Self::Bool => "boolean".into(),
            Self::Text => "string".into(),
            Self::TextMap => "{ readonly [$mapKind]: \"u32\" }".into(),
            Self::NumericEnum(tags) => tags
                .iter()
                .map(u32::to_string)
                .collect::<Vec<_>>()
                .join(" | "),
            Self::List(item) => format!("Array<{}>", item.typescript()),
            Self::Option(item) => format!("{NONE_VALUE} | {{ {PAYLOAD}: {} }}", item.typescript()),
            Self::Unit => "undefined".into(),
            Self::Result(ok, err) => format!(
                "{{ {OK_KEY}: {} }} | {{ {ERR_KEY}: {} }}",
                ok.typescript(),
                err.typescript()
            ),
            Self::Record(_, fields) => {
                let fields = fields
                    .iter()
                    .map(|(name, ty)| format!("{name}: {}", ty.typescript()))
                    .collect::<Vec<_>>()
                    .join("; ");
                format!("{{ {fields} }}")
            }
        }
    }

    pub(super) fn contract(&self) -> Result<String> {
        Ok(match self {
            Self::Number => "u32".into(),
            Self::Byte => return Err("byte elements cannot cross the checked host boundary".into()),
            Self::I32 => "i32".into(),
            Self::F64 => "f64".into(),
            Self::Bool => "bool".into(),
            Self::Text => "text".into(),
            Self::TextMap => {
                return Err("opaque maps cannot cross the checked host boundary".into());
            }
            Self::NumericEnum(_) => {
                return Err("numeric enums cannot cross the checked host boundary".into());
            }
            Self::List(item) => format!("[{}]", item.contract()?),
            Self::Option(item) => format!("?{}", item.contract()?),
            Self::Unit => "unit".into(),
            Self::Result(ok, err) => format!("result({},{})", ok.contract()?, err.contract()?),
            Self::Record(_, fields) => {
                let fields = fields
                    .iter()
                    .map(|(name, ty)| Ok(format!("{name}:{}", ty.contract()?)))
                    .collect::<Result<Vec<_>>>()?
                    .join(",");
                format!("{{{fields}}}")
            }
        })
    }

    pub(super) fn uses_validation_helpers(&self) -> bool {
        match self {
            Self::Text | Self::List(_) => true,
            Self::Option(item) => item.uses_validation_helpers(),
            Self::Result(ok, err) => ok.uses_validation_helpers() || err.uses_validation_helpers(),
            Self::Record(_, fields) => fields
                .iter()
                .any(|(_, field)| field.uses_validation_helpers()),
            _ => false,
        }
    }

    pub(super) fn uses_list_helper(&self) -> bool {
        match self {
            Self::List(_) => true,
            Self::Option(item) => item.uses_list_helper(),
            Self::Result(ok, err) => ok.uses_list_helper() || err.uses_list_helper(),
            Self::Record(_, fields) => fields.iter().any(|(_, field)| field.uses_list_helper()),
            _ => false,
        }
    }

    pub(super) fn predicate(&self, value: &str, depth: usize) -> String {
        match self {
            Self::Byte => {
                format!("Number.isInteger({value}) && {value} >= 0 && {value} <= 255")
            }
            Self::Number => {
                format!("Number.isInteger({value}) && {value} >= 0 && {value} <= 0xffffffff")
            }
            Self::I32 => format!(
                "Number.isInteger({value}) && {value} >= -0x80000000 && {value} <= 0x7fffffff && !Object.is({value}, -0)"
            ),
            Self::F64 => format!("typeof {value} === \"number\""),
            Self::Bool => format!("typeof {value} === \"boolean\""),
            Self::Text => format!("$text({value})"),
            Self::TextMap => format!("$maps.u32.has({value})"),
            Self::NumericEnum(tags) => {
                let matches = tags
                    .iter()
                    .map(|tag| format!("{value} === {tag}"))
                    .collect::<Vec<_>>()
                    .join(" || ");
                format!("({matches})")
            }
            Self::List(item) => {
                let name = format!("$item{depth}");
                format!(
                    "$list({value}, {name} => {})",
                    item.predicate(&name, depth + 1)
                )
            }
            Self::Option(item) => {
                let inner = item.predicate(&format!("{value}.{PAYLOAD}"), depth);
                format!(
                    "({value} === {NONE_VALUE} || (typeof {value} === \"object\" && !Array.isArray({value}) && Object.hasOwn({value}, \"{PAYLOAD}\") && {inner}))"
                )
            }
            Self::Unit => format!("{value} === undefined"),
            Self::Result(ok, err) => {
                let ok = ok.predicate(&format!("{value}.{OK_KEY}"), depth);
                let err = err.predicate(&format!("{value}.{ERR_KEY}"), depth);
                format!(
                    "({value} !== null && typeof {value} === \"object\" && !Array.isArray({value}) && Object.keys({value}).length === 1 && (Object.hasOwn({value}, \"{OK_KEY}\") ? {ok} : Object.hasOwn({value}, \"{ERR_KEY}\") && {err}))"
                )
            }
            Self::Record(_, fields) => {
                let mut guard = format!(
                    "{value} !== null && typeof {value} === \"object\" && !Array.isArray({value})"
                );
                for (name, field) in fields {
                    let property = format!("{value}.{name}");
                    guard.push_str(&format!(
                        " && Object.hasOwn({value}, {}) && {}",
                        js_string(name),
                        field.predicate(&property, depth)
                    ));
                }
                guard
            }
        }
    }
}

impl Module {
    fn single_type(adt: &Adt) -> Option<Type> {
        let [item] = adt.generics.get("types")?.as_slice() else {
            return None;
        };
        let Untagged::Untagged(inner) = decode(item).ok()?;
        Some(inner)
    }

    fn boxed_item(&self, ty: &Type) -> Option<Type> {
        let Type::Adt(adt) = ty else { return None };
        if adt.builtin.as_deref() != Some("Box") || !self.std_type(adt, "alloc", "boxed", "Box") {
            return None;
        }
        Self::single_type(adt)
    }

    // Charon retains a conditional unwind drop of the macro's uninitialised
    // allocation, even after rewriting its construction to Box::new.
    pub(super) fn vec_scratch(&self, ty: &Type) -> bool {
        let Some(Type::Adt(inner)) = self.boxed_item(ty) else {
            return false;
        };
        let Some(decl) = self.records.get(&inner.id) else {
            return false;
        };
        !decl.item_meta.is_local
            && matches!(decl.item_meta.name.as_slice(), [krate, mem, owner, name]
                if krate.ident() == Some("core") && mem.ident() == Some("mem")
                    && owner.ident() == Some("maybe_uninit") && name.ident() == Some("MaybeUninit"))
            && matches!(Self::single_type(&inner), Some(Type::Array(word, ..)) if word.get().unsigned("U32"))
    }

    pub(super) fn boxed_word_array(&self, ty: &Type) -> bool {
        matches!(self.boxed_item(ty), Some(Type::Array(word, ..)) if word.get().unsigned("U32"))
    }

    pub(super) fn boxed_word_slice(&self, ty: &Type) -> bool {
        matches!(self.boxed_item(ty), Some(Type::Slice(word, _)) if word.get().unsigned("U32"))
    }

    fn word_vector(&self, ty: &Type) -> bool {
        matches!(ty, Type::Adt(adt) if self.std_type(adt, "alloc", "vec", "Vec")
            && Self::single_type(adt).is_some_and(|item| item.unsigned("U32")))
    }

    pub(super) fn std_type(&self, adt: &Adt, krate: &str, owner: &str, name: &str) -> bool {
        self.records.get(&adt.id).is_some_and(|decl| {
            !decl.item_meta.is_local
                && matches!(decl.item_meta.name.as_slice(), [root, module, item]
                    if root.ident() == Some(krate) && module.ident() == Some(owner)
                        && item.ident() == Some(name))
        })
    }

    pub(super) fn is_option(&self, adt: &Adt) -> bool {
        self.std_type(adt, "core", "option", "Option")
    }

    /// `Option<T>` of a scalar `T` (see `copy_scalar`), such as the result of
    /// `checked_*` arithmetic or of `next` on a range.
    /// Default modules can build and match these privately; they still cannot
    /// cross the public boundary outside the owned collection subset.
    pub(super) fn scalar_option(&self, ty: &Type) -> bool {
        let Type::Adt(adt) = ty else { return false };
        if !self.is_option(adt) {
            return false;
        }
        let Some([element]) = adt.generics.get("types").map(Vec::as_slice) else {
            return false;
        };
        decode::<Untagged<Type>>(element).is_ok_and(|element| {
            Self::copy_scalar(element.get()) || Self::scalar_tuple(element.get())
        })
    }

    /// A tuple of scalars (see `copy_scalar`), such as `enumerate`'s
    /// `(usize, &T)`. Private tuples are JS arrays.
    pub(super) fn scalar_tuple(ty: &Type) -> bool {
        matches!(ty, Type::Adt(tuple) if tuple.builtin.as_deref() == Some("Tuple")
            && tuple.generics.get("types").is_some_and(|items| !items.is_empty()
                && items.iter().all(|item| decode::<Untagged<Type>>(item)
                    .is_ok_and(|item| Self::copy_scalar(item.get())))))
    }

    /// A `Copy` scalar, or a shared borrow of one. A shared borrow freezes its
    /// place, so the JS value stands in for the reference.
    pub(super) fn copy_scalar(ty: &Type) -> bool {
        let ty = match ty {
            Type::Ref(_, inner, Mutability::Shared) => inner.get(),
            ty => ty,
        };
        ty.unsigned("U8") || ty.word() || ty.i32() || ty.f64() || ty.boolean() || ty.char_()
    }

    /// `Option<&str>`.
    fn optional_str(&self, ty: &Type) -> bool {
        matches!(ty, Type::Adt(adt) if self.is_option(adt)
            && self.option_item(adt).is_some_and(|item| item.get().borrowed_str()))
    }

    /// `Option<(&str, &str)>`, the result of `str::split_once`.
    fn optional_str_pair(&self, ty: &Type) -> bool {
        let Type::Adt(adt) = ty else { return false };
        let Some(item) = self.option_item(adt) else {
            return false;
        };
        let Type::Adt(pair) = item.get() else {
            return false;
        };
        self.is_option(adt)
            && pair.builtin.as_deref() == Some("Tuple")
            && matches!(pair.generics.get("types").map(Vec::as_slice), Some([first, second])
            if [first, second].into_iter().all(|item| {
                decode::<Untagged<Type>>(item).is_ok_and(|item| item.get().borrowed_str())
            }))
    }

    pub(super) fn option_item(&self, adt: &Adt) -> Option<Untagged<Type>> {
        let [item] = adt.generics.get("types")?.as_slice() else {
            return None;
        };
        decode(item).ok()
    }

    pub(super) fn is_string(&self, ty: &Type) -> bool {
        matches!(ty, Type::Adt(adt) if self.std_type(adt, "alloc", "string", "String"))
    }

    pub(super) fn owned_type(&self, ty: &Type) -> Result<OwnedType> {
        // Only top-level tokens. No nested map aliases in public records or lists.
        if let Type::Adt(adt) = ty
            && self.text_map(adt).is_some()
        {
            return Ok(OwnedType::TextMap);
        }
        self.owned_type_at(ty, 8)
    }

    // Collection elements may be bytes without exposing standalone u8
    // parameters or changing the Uint8Array contract for borrowed slices.
    fn collection_item(&self, ty: &Type, depth: usize) -> Result<OwnedType> {
        if ty.unsigned("U8") {
            Ok(OwnedType::Byte)
        } else {
            self.owned_type_at(ty, depth)
        }
    }

    fn owned_type_at(&self, ty: &Type, depth: usize) -> Result<OwnedType> {
        if depth == 0 {
            return Err("recursive or deeply nested owned values are unsupported".into());
        }
        if ty.unsigned("U32") {
            return Ok(OwnedType::Number);
        }
        if ty.i32() {
            return Ok(OwnedType::I32);
        }
        if ty.f64() {
            return Ok(OwnedType::F64);
        }
        if ty.boolean() {
            return Ok(OwnedType::Bool);
        }
        if self.is_string(ty)
            || matches!(ty, Type::Ref(_, base, Mutability::Shared) if base.get().builtin("Str"))
        {
            return Ok(OwnedType::Text);
        }
        let Type::Adt(adt) = ty else {
            return Err("unsupported owned value".into());
        };
        if self.is_option(adt) || self.std_type(adt, "alloc", "vec", "Vec") {
            let Some([element]) = adt.generics.get("types").map(Vec::as_slice) else {
                return Err("expected one element type".into());
            };
            let element: Untagged<Type> = decode(element)?;
            let item = Box::new(self.collection_item(element.get(), depth - 1)?);
            return Ok(if self.is_option(adt) {
                OwnedType::Option(item)
            } else {
                OwnedType::List(item)
            });
        }
        if self.is_result(adt) && self.result_enum(adt).is_err() {
            return self.owned_result_type(adt, depth);
        }
        if adt.builtin.is_some() || adt.generics.values().any(|args| !args.is_empty()) {
            return Err("unsupported owned record".into());
        }
        let decl = lookup(&self.records, adt.id, "record")?;
        if !decl.item_meta.is_local {
            return Err("owned records must be local".into());
        }
        if decl.kind.get("Enum").is_some() {
            let tags = self.u32_variants(adt)?;
            if tags.is_empty() {
                return Err("expected an inhabited numeric enum".into());
            }
            return Ok(OwnedType::NumericEnum(tags.into_values().collect()));
        }
        let RecordKind::Struct(fields) = decode(&decl.kind)?;
        let fields = fields
            .iter()
            .map(|field| {
                if field.name == "__proto__" {
                    return Err("unsupported record field __proto__".into());
                }
                Ok((
                    identifier(&field.name)?.to_owned(),
                    self.owned_type_at(field.ty.get(), depth - 1)?,
                ))
            })
            .collect::<Result<_>>()?;
        Ok(OwnedType::Record(adt.id, fields))
    }

    pub(super) fn owned_result_type(&self, adt: &Adt, depth: usize) -> Result<OwnedType> {
        let Some([ok, err]) = adt.generics.get("types").map(Vec::as_slice) else {
            return Err("expected Result<T, E>".into());
        };
        let ok: Untagged<Type> = decode(ok)?;
        let err: Untagged<Type> = decode(err)?;
        let ok = if ok.get().unit() {
            OwnedType::Unit
        } else {
            self.owned_type_at(ok.get(), depth - 1)?
        };
        let err = self.owned_type_at(err.get(), depth - 1)?;
        Ok(OwnedType::Result(Box::new(ok), Box::new(err)))
    }

    pub(super) fn owned_reference(&self, ty: &Type) -> bool {
        matches!(
            self.owned_type(ty),
            Ok(OwnedType::List(_) | OwnedType::Record(..) | OwnedType::TextMap)
        )
    }

    pub(super) fn owned_public_arg(&self, ty: &Type) -> Result<OwnedType> {
        if let Type::Ref(_, base, _) = ty
            && self.owned_reference(base.get())
        {
            return self.owned_type(base.get());
        }
        if matches!(ty, Type::Adt(adt) if self.text_map(adt).is_some()) {
            return Err("public map parameters must be borrowed".into());
        }
        // A shared `&[T]` of scalars reads the caller's array like `&Vec<T>`.
        if let Type::Ref(_, base, Mutability::Shared) = ty
            && let Type::Slice(item, _) = base.get()
            && !matches!(item.get(), Type::Ref(..))
            && Self::copy_scalar(item.get())
        {
            return Ok(OwnedType::List(Box::new(self.owned_type(item.get())?)));
        }
        self.owned_type(ty)
    }

    // Only plain numeric slices: their JS representation preserves Rust Ord.
    pub(super) fn sortable_slice(ty: &Type) -> Option<OwnedType> {
        let Type::Ref(_, base, Mutability::Mut) = ty else {
            return None;
        };
        let Type::Slice(item, _) = base.get() else {
            return None;
        };
        if item.get().unsigned("U32") {
            Some(OwnedType::Number)
        } else if item.get().i32() {
            Some(OwnedType::I32)
        } else {
            None
        }
    }

    fn vector_element(&self, ty: &Type, mutable: bool) -> Option<OwnedType> {
        let Type::Ref(_, base, kind) = ty else {
            return None;
        };
        if mutable && *kind != Mutability::Mut {
            return None;
        }
        let Ok(OwnedType::List(item)) = self.owned_type(base.get()) else {
            return None;
        };
        Some(*item)
    }
}

// This lowering invokes push from inside a helper, after the argument
// values have been evaluated in LLBC order.
pub(super) fn vec_push(meta: &ItemMeta) -> bool {
    matches!(meta.name.as_slice(), [root, owner, PathPart::Other(_), method]
        if root.ident() == Some("alloc") && owner.ident() == Some("vec")
            && method.ident() == Some("push"))
}

impl FunctionEmitter<'_> {
    /// Guards for `Vec<u32>` and `Vec<i32>` arguments. A function that sorts
    /// prints closure-free helpers the Lean checker reads, and its module
    /// prints the text helpers split; others keep the pinned `$list` guard.
    pub(super) fn settle_list_guards(
        &mut self,
        guards: &[(usize, String, bool)],
        lines: &mut [String],
    ) {
        for (line, arg, signed) in guards {
            if self.sorts {
                let (helper, name) = if *signed {
                    (Helper::I32List, "$i32_list")
                } else {
                    (Helper::U32List, "$u32_list")
                };
                self.emission.helpers.insert(helper);
                self.emission.split_text = true;
                lines[*line] =
                    format!("  if (!{name}({arg})) throw new TypeError(\"Invalid Rust value\");");
            } else {
                self.emission.helpers.insert(Helper::TextList);
            }
        }
    }

    pub(super) fn owned_call(
        &mut self,
        meta: &ItemMeta,
        name: &str,
        operands: &[Operand],
        args: &[String],
        dest: &Type,
    ) -> Result<Option<String>> {
        if let Some(code) = self.map_call(meta, name, operands, args, dest) {
            return Ok(Some(code));
        }
        let module = self.module;
        // vec![word; n] evaluates word once, even for zero elements. Only
        // scalar words are safe to repeat without implementing Clone.
        if meta.diagnostic_item == "vec_from_elem"
            && !meta.is_local
            && let [word, count] = operands
            && word.ty().unsigned("U32")
            && count.ty().unsigned("Usize")
            && module.word_vector(dest)
        {
            return Ok(Some(format!(
                "((v, n) => Array(n).fill(v))({}, {})",
                args[0], args[1]
            )));
        }
        let [root, owner, PathPart::Other(_), _] = meta.name.as_slice() else {
            return Ok(None);
        };
        let borrowed_str = |ty: &Type| matches!(ty, Type::Ref(_, base, Mutability::Shared) if base.get().builtin("Str"));
        let code = match (root.ident(), owner.ident(), name, operands) {
            // vec![a, b] moves a fresh array into a Box, unsizes it,
            // then consumes the box. The allocation is already a JS array.
            (Some("alloc"), Some("boxed"), "new", [value @ Operand::Move(_)])
                if !meta.is_local
                    && meta.diagnostic_item == "box_new"
                    && matches!(value.ty(),Type::Array(word,..) if word.get().unsigned("U32"))
                    && module.boxed_word_array(dest) =>
            {
                args[0].clone()
            }
            (Some("alloc"), Some("slice"), "into_vec", [value @ Operand::Move(_)])
                if !meta.is_local
                    && module.boxed_word_slice(value.ty())
                    && module.word_vector(dest) =>
            {
                args[0].clone()
            }
            (Some("alloc"), Some("vec"), "new", [])
                if matches!(module.owned_type(dest), Ok(OwnedType::List(_))) =>
            {
                "[]".into()
            }
            (Some("alloc"), Some("vec"), "len", [receiver])
                if module.vector_element(receiver.ty(), false).is_some()
                    && dest.unsigned("Usize") =>
            {
                format!("{}.length", args[0])
            }
            (Some("alloc"), Some("vec"), "deref_mut", [receiver])
                if Module::sortable_slice(dest).is_some_and(|item| {
                    module.vector_element(receiver.ty(), true) == Some(item)
                }) =>
            {
                args[0].clone()
            }
            (Some("alloc"), Some("vec"), "deref_mut", [_]) => {
                return Err("mutable Vec dereference requires Vec<u32> or Vec<i32>".into());
            }
            (Some("alloc"), Some("slice"), "sort", [receiver])
                if Module::sortable_slice(receiver.ty()).is_some() && dest.unit() =>
            {
                // ES2019 stable sort; subtraction is exact over either 32-bit range.
                // `void` discards the returned array: Rust mutates the slice and returns ().
                self.sorts = true;
                format!(
                    "void Array.prototype.sort.call({}, (a, b) => a - b)",
                    args[0]
                )
            }
            (Some("alloc"), Some("vec"), "push", [receiver, value])
                if module
                    .vector_element(receiver.ty(), true)
                    .is_some_and(|item| {
                        module
                            .collection_item(value.ty(), 8)
                            .is_ok_and(|ty| ty == item)
                    })
                    && dest.unit() =>
            {
                if module.bindings.compact_locals {
                    self.emission.helpers.insert(Helper::Push);
                    format!("$push({}, {})", args[0], args[1])
                } else {
                    format!("({}.push({}), undefined)", args[0], args[1])
                }
            }
            (Some("alloc"), Some("vec"), "index" | "index_mut", [receiver, offset])
                if offset.ty().unsigned("Usize")
                    && matches!(dest, Type::Ref(_, item, kind)
                        if (*kind == Mutability::Mut) == (name == "index_mut")
                            && module.vector_element(receiver.ty(), name == "index_mut")
                                .is_some_and(|element| module.collection_item(item.get(), 8).is_ok_and(|ty| ty == element))) =>
            {
                if module.bindings.fixed_arrays
                    && name == "index_mut"
                    && matches!(dest, Type::Ref(_, item, Mutability::Mut)
                        if item.get().unsigned("U8") || item.get().unsigned("U32"))
                {
                    self.emission.helpers.insert(Helper::Slot);
                    format!("$slot({}, {})", args[0], args[1])
                } else {
                    self.emission.helpers.insert(Helper::Index);
                    format!("$index({}, {})", args[0], args[1])
                }
            }
            (Some("alloc"), Some("vec"), "remove", [receiver, offset])
                if offset.ty().unsigned("Usize")
                    && module
                        .vector_element(receiver.ty(), true)
                        .is_some_and(|item| {
                            module.collection_item(dest, 8).is_ok_and(|ty| ty == item)
                        }) =>
            {
                self.emission.helpers.insert(Helper::Remove);
                format!("$remove({}, {})", args[0], args[1])
            }
            (Some("alloc"), Some("string"), "from", [text])
                if borrowed_str(text.ty()) && module.is_string(dest) =>
            {
                args[0].clone()
            }
            (Some("alloc"), Some("string"), "new", []) if module.is_string(dest) => "\"\"".into(),
            // Both 32-bit ranges are exact JS numbers, below the threshold
            // where decimal conversion can use exponential notation.
            (Some("alloc"), Some("string"), "to_string", [value])
                if matches!(value.ty(), Type::Ref(_, base, Mutability::Shared)
                    if base.get().i32() || base.get().unsigned("U32"))
                    && module.is_string(dest) =>
            {
                format!("(\"\" + {})", args[0])
            }
            // JS strings are immutable values, so copying text is the identity.
            (Some("alloc"), Some("string"), "to_string", [text])
                if borrowed_str(text.ty()) && module.is_string(dest) =>
            {
                args[0].clone()
            }
            (Some("alloc"), Some("str"), "to_owned", [text])
                if borrowed_str(text.ty()) && module.is_string(dest) =>
            {
                args[0].clone()
            }
            (Some("alloc"), Some("string"), "deref", [text])
                if matches!(text.ty(), Type::Ref(_, base, Mutability::Shared) if module.is_string(base.get()))
                    && borrowed_str(dest) =>
            {
                args[0].clone()
            }
            (Some("alloc"), Some("string"), "clone", [text])
                if matches!(text.ty(), Type::Ref(_, base, Mutability::Shared) if module.is_string(base.get()))
                    && module.is_string(dest) =>
            {
                args[0].clone()
            }
            (Some("alloc"), Some("vec"), "pop", [receiver])
                if matches!(module.owned_type(dest), Ok(OwnedType::Option(item))
                    if module.vector_element(receiver.ty(), true).is_some_and(|element| *item == element)) =>
            {
                format!(
                    "({0}.length === 0 ? {NONE_VALUE} : {SOME_PREFIX}{0}.pop(){SOME_SUFFIX})",
                    args[0]
                )
            }
            // `String + &str` consumes the left string, so concatenation is exact.
            (Some("alloc"), Some("string"), "add", [left, right])
                if module.is_string(left.ty())
                    && borrowed_str(right.ty())
                    && module.is_string(dest) =>
            {
                format!("({} + {})", args[0], args[1])
            }
            (Some("alloc"), Some("str"), "replace", [text, from, to])
                if borrowed_str(text.ty())
                    && borrowed_str(from.ty())
                    && borrowed_str(to.ty())
                    && module.is_string(dest) =>
            {
                self.emission.helpers.insert(Helper::Patterns);
                format!("$replace({}, {}, {})", args[0], args[1], args[2])
            }
            // Matching a well-formed pattern in a well-formed string finds the
            // same text in UTF-16 as in UTF-8, so these never split a character.
            (Some("core"), Some("str"), "strip_prefix" | "strip_suffix", [text, pattern])
                if borrowed_str(text.ty())
                    && borrowed_str(pattern.ty())
                    && module.optional_str(dest) =>
            {
                let (test, rest) = if name == "strip_prefix" {
                    (
                        "startsWith",
                        format!("{}.slice({}.length)", args[0], args[1]),
                    )
                } else {
                    (
                        "endsWith",
                        format!("{0}.slice(0, {0}.length - {1}.length)", args[0], args[1]),
                    )
                };
                format!(
                    "({}.{test}({}) ? {SOME_PREFIX}{rest}{SOME_SUFFIX} : {NONE_VALUE})",
                    args[0], args[1]
                )
            }
            (Some("core"), Some("str"), "split_once", [text, pattern])
                if borrowed_str(text.ty())
                    && borrowed_str(pattern.ty())
                    && module.optional_str_pair(dest) =>
            {
                self.emission.helpers.insert(Helper::Patterns);
                format!("$splitOnce({}, {})", args[0], args[1])
            }
            (Some("alloc"), Some("string"), "as_str", [text])
                if matches!(text.ty(), Type::Ref(_, base, Mutability::Shared) if module.is_string(base.get()))
                    && borrowed_str(dest) =>
            {
                args[0].clone()
            }
            (Some("core"), Some("str"), "len", [text])
                if borrowed_str(text.ty()) && dest.unsigned("Usize") =>
            {
                self.emission.helpers.insert(Helper::Utf8);
                format!("$utf8.encode({}).length", args[0])
            }
            // A `&str` pattern: both strings are well formed, so the UTF-16
            // search finds a match exactly when the UTF-8 one does.
            (
                Some("core"),
                Some("str"),
                "contains" | "starts_with" | "ends_with",
                [text, pattern],
            ) if borrowed_str(text.ty()) && borrowed_str(pattern.ty()) && dest.boolean() => {
                let method = match name {
                    "contains" => "includes",
                    "starts_with" => "startsWith",
                    _ => "endsWith",
                };
                format!("{}.{method}({})", args[0], args[1])
            }
            (Some("core"), Some("str"), "is_empty", [text])
                if borrowed_str(text.ty()) && dest.boolean() =>
            {
                format!("({} === \"\")", args[0])
            }
            (Some("core"), Some("str"), "trim", [text])
                if borrowed_str(text.ty()) && borrowed_str(dest) =>
            {
                format!(
                    "{}.replace(/^\\p{{White_Space}}+|\\p{{White_Space}}+$/gu, \"\")",
                    args[0]
                )
            }
            _ => return Ok(None),
        };
        Ok(Some(code))
    }
}
