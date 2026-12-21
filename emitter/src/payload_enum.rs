//! Local enums with payloads, lowered to `{ $tag: "Variant", field: value }`.
//!
//! The layout is checked in `proof/LlbcEnum.lean`. `$` cannot start a Rust
//! identifier, so the tag key never collides with a variant field.
use super::*;
use crate::enum_bindings::TAG_KEY;

#[derive(Deserialize)]
struct VariantDecl {
    id: Id,
    name: String,
    fields: Vec<Field>,
}

pub(super) struct Variant {
    pub id: Id,
    pub name: String,
    /// Field keys in declaration order. Positional fields are `_0`, `_1`, ...
    pub fields: Vec<(String, Payload)>,
}

/// A value that may sit in a variant field.
#[derive(PartialEq, Eq)]
pub(super) enum Payload {
    Number,
    Bool,
    Record(Id),
    Enum(Id),
    /// `Result<T, E>` as `{ ok: T } | { err: E }`.
    Result(Box<result::Side>, Box<result::Side>),
}

const UNSUPPORTED: &str = "only local non-generic enums are supported";

fn explicit_repr(decl: &TypeDeclaration) -> bool {
    let Ok(layouts) = decode::<Vec<TargetLayout>>(&decl.layout) else {
        return true;
    };
    layouts.iter().any(|entry| {
        let repr = &entry.value.repr;
        repr.repr_algo != "Rust"
            || repr.align_modif.is_some()
            || repr.transparent
            || repr.explicit_discr_type.is_some()
    })
}

impl Module {
    /// The variants of a local enum outside the fieldless `#[repr(u32)]`
    /// subset, which keeps its numeric lowering.
    pub(super) fn payload_enum(&self, adt: &Adt) -> Result<Vec<Variant>> {
        self.payload_enum_at(adt, 8)
    }

    pub(super) fn is_payload_enum(&self, adt: &Adt) -> bool {
        self.payload_enum(adt).is_ok()
    }

    fn payload_enum_at(&self, adt: &Adt, depth: usize) -> Result<Vec<Variant>> {
        if depth == 0 {
            return Err("recursive or deeply nested enums are unsupported".into());
        }
        if adt.builtin.is_some() || adt.generics.values().any(|args| !args.is_empty()) {
            return Err(UNSUPPORTED.into());
        }
        let decl = lookup(&self.records, adt.id, "enum")?;
        let Some(variants) = decl.kind.get("Enum") else {
            return Err("expected an enum".into());
        };
        if !decl.item_meta.is_local || decl.generics.values().any(|args| !args.is_empty()) {
            return Err(UNSUPPORTED.into());
        }
        match self.u32_variants(adt) {
            Ok(_) => return Err("fieldless #[repr(u32)] enums lower to numbers".into()),
            // An explicit representation asks for numeric codes, which only
            // the fieldless #[repr(u32)] lowering provides.
            Err(error) if explicit_repr(decl) => return Err(error),
            Err(_) => {}
        }
        let variants: Vec<VariantDecl> = decode(variants)?;
        if variants.is_empty() {
            return Err("expected an inhabited enum".into());
        }
        let mut names = BTreeSet::new();
        variants
            .into_iter()
            .map(|variant| {
                if !names.insert(variant.name.clone()) {
                    return Err("duplicate enum variant".into());
                }
                identifier(&variant.name)?;
                let mut keys = BTreeSet::new();
                let fields = variant
                    .fields
                    .iter()
                    .map(|field| {
                        let key = identifier(&field.name)?;
                        if key == "__proto__" || !keys.insert(key) {
                            return Err(format!("unsupported variant field {key:?}"));
                        }
                        Ok((key.to_owned(), self.payload(field.ty.get(), depth)?))
                    })
                    .collect::<Result<_>>()?;
                Ok(Variant {
                    id: variant.id,
                    name: variant.name,
                    fields,
                })
            })
            .collect()
    }

    pub(super) fn payload(&self, ty: &Type, depth: usize) -> Result<Payload> {
        if depth == 0 {
            return Err("recursive or deeply nested enums are unsupported".into());
        }
        if ty.unsigned("U32") {
            return Ok(Payload::Number);
        }
        if ty.boolean() {
            return Ok(Payload::Bool);
        }
        let Type::Adt(adt) = ty else {
            return Err("enum fields must be u32, bool, records or enums".into());
        };
        if self.is_result(adt) && self.result_enum(adt).is_err() {
            let (ok, err) = self.result_sides_at(adt, depth - 1)?;
            if matches!(ok, result::Side::Never) {
                return Err("a residual is not a value".into());
            }
            return Ok(Payload::Result(Box::new(ok), Box::new(err)));
        }
        let decl = lookup(&self.records, adt.id, "type")?;
        if decl.kind.get("Enum").is_some() {
            self.payload_enum_at(adt, depth - 1)?;
            return Ok(Payload::Enum(adt.id));
        }
        self.fields(adt)?;
        Ok(Payload::Record(adt.id))
    }

    fn enum_variant(&self, adt: &Adt, id: Id) -> Result<Variant> {
        self.payload_enum(adt)?
            .into_iter()
            .find(|variant| variant.id == id)
            .ok_or_else(|| format!("unknown enum variant {id}"))
    }

    pub(super) fn enum_typescript(&self, adt: &Adt) -> Result<String> {
        let variants = self.payload_enum(adt)?;
        let mut members = Vec::new();
        for variant in variants {
            let mut entries = vec![format!("{TAG_KEY}: {}", js_string(&variant.name))];
            for (key, payload) in &variant.fields {
                entries.push(format!("{key}: {}", self.payload_typescript(payload)?));
            }
            members.push(format!("{{ {} }}", entries.join("; ")));
        }
        Ok(members.join(" | "))
    }

    pub(super) fn payload_typescript(&self, payload: &Payload) -> Result<String> {
        Ok(match payload {
            Payload::Number => "number".into(),
            Payload::Bool => "boolean".into(),
            Payload::Result(ok, err) => format!(
                "({{ {}: {} }} | {{ {}: {} }})",
                owned::OK_KEY,
                self.side_typescript(ok)?,
                owned::ERR_KEY,
                self.side_typescript(err)?
            ),
            Payload::Record(id) | Payload::Enum(id) => {
                let adt = self.adt(*id);
                if matches!(payload, Payload::Enum(_)) {
                    format!("({})", self.enum_typescript(&adt)?)
                } else {
                    self.record_typescript(&adt)?
                }
            }
        })
    }

    pub(super) fn record_typescript(&self, adt: &Adt) -> Result<String> {
        let fields = self.fields(adt)?;
        let record = lookup(&self.records, adt.id, "record")?;
        let RecordKind::Struct(shape) = decode(&record.kind)?;
        let entries = fields
            .iter()
            .zip(&shape)
            .map(|(name, field)| {
                let ty = field.ty.get();
                Ok(format!(
                    "{name}: {}",
                    match ty {
                        Type::Adt(adt) => format!("({})", self.enum_typescript(adt)?),
                        _ if ty.boolean() => "boolean".into(),
                        _ => "number".into(),
                    }
                ))
            })
            .collect::<Result<Vec<_>>>()?;
        Ok(format!("{{ {} }}", entries.join("; ")))
    }

    /// A plain non-generic reference to a local type declaration.
    fn adt(&self, id: Id) -> Adt {
        Adt {
            id,
            generics: Generics::default(),
            builtin: None,
        }
    }

    /// The body of `$is_Name$id(value)`, which accepts exactly the values the
    /// lowering produces for this enum. Nested enums call their own guard.
    fn enum_guard_body(&self, adt: &Adt, guards: &mut BTreeSet<Id>) -> Result<String> {
        let mut cases = Vec::new();
        for variant in self.payload_enum(adt)? {
            let mut checks = Vec::new();
            for (key, payload) in &variant.fields {
                let property = format!("value.{key}");
                checks.push(format!("Object.hasOwn(value, {})", js_string(key)));
                checks.push(self.payload_predicate(payload, &property, guards)?);
            }
            // Exactly the tag and the variant's fields, so values round-trip.
            checks.push(format!(
                "Object.keys(value).length === {}",
                variant.fields.len() + 1
            ));
            cases.push(format!(
                "    case {}: return {};",
                js_string(&variant.name),
                checks.join(" && ")
            ));
        }
        Ok(format!(
            "  if (value === null || typeof value !== \"object\" || Array.isArray(value) || !Object.hasOwn(value, \"{TAG_KEY}\")) return false;\n  switch (value.{TAG_KEY}) {{\n{}\n    default: return false;\n  }}",
            cases.join("\n")
        ))
    }

    fn payload_predicate(
        &self,
        payload: &Payload,
        value: &str,
        guards: &mut BTreeSet<Id>,
    ) -> Result<String> {
        Ok(match payload {
            Payload::Number => {
                format!("Number.isInteger({value}) && {value} >= 0 && {value} <= 0xffffffff")
            }
            Payload::Bool => format!("typeof {value} === \"boolean\""),
            Payload::Result(ok, err) => {
                let side = |side: &result::Side, value: &str, guards: &mut BTreeSet<Id>| match side
                {
                    result::Side::Unit => Ok(format!("{value} === undefined")),
                    result::Side::Never => Err("a residual is not a value".to_owned()),
                    result::Side::Value(payload) => self.payload_predicate(payload, value, guards),
                };
                let ok = side(ok, &format!("{value}.{}", owned::OK_KEY), guards)?;
                let err = side(err, &format!("{value}.{}", owned::ERR_KEY), guards)?;
                format!(
                    "({value} !== null && typeof {value} === \"object\" && !Array.isArray({value}) && Object.keys({value}).length === 1 && (Object.hasOwn({value}, \"{}\") ? {ok} : Object.hasOwn({value}, \"{}\") && {err}))",
                    owned::OK_KEY,
                    owned::ERR_KEY
                )
            }
            Payload::Enum(id) => {
                guards.insert(*id);
                format!("{}({value})", self.enum_guard_name(*id)?)
            }
            Payload::Record(id) => {
                let adt = self.adt(*id);
                let record = lookup(&self.records, *id, "record")?;
                let RecordKind::Struct(shape) = decode(&record.kind)?;
                let mut checks = vec![format!(
                    "{value} !== null && typeof {value} === \"object\" && !Array.isArray({value})"
                )];
                for (name, field) in self.fields(&adt)?.iter().zip(&shape) {
                    let property = format!("{value}.{name}");
                    let payload = self.payload(field.ty.get(), 8)?;
                    checks.push(format!("Object.hasOwn({value}, {})", js_string(name)));
                    checks.push(self.payload_predicate(&payload, &property, guards)?);
                }
                checks.join(" && ")
            }
        })
    }

    fn enum_guard_name(&self, id: Id) -> Result<String> {
        let decl = lookup(&self.records, id, "enum")?;
        Ok(format!("$is_{}${id}", short_name(&decl.item_meta)?))
    }
}

impl FunctionEmitter<'_> {
    /// Emits the guard for a public enum input, and the guards it calls.
    pub(super) fn enum_guard(&mut self, adt: &Adt) -> Result<String> {
        let mut pending = BTreeSet::from([adt.id]);
        while let Some(id) = pending.pop_first() {
            if self.emission.owned_guards.contains_key(&id) {
                continue;
            }
            let body = self
                .module
                .enum_guard_body(&self.module.adt(id), &mut pending)?;
            let name = self.module.enum_guard_name(id)?;
            self.emission
                .owned_guards
                .insert(id, format!("function {name}(value) {{\n{body}\n}}"));
        }
        self.module.enum_guard_name(adt.id)
    }

    pub(super) fn enum_value(
        &self,
        adt: &Adt,
        variant: Id,
        target: &Type,
        operands: &[Operand],
        values: &[String],
    ) -> Result<String> {
        if !matches!(target, Type::Adt(target) if target.id == adt.id) {
            return Err("enum constructor disagrees with its destination".into());
        }
        let variant = self.module.enum_variant(adt, variant)?;
        if variant.fields.len() != values.len() {
            return Err("enum variant field count mismatch".into());
        }
        let mut entries = vec![format!("{TAG_KEY}: {}", js_string(&variant.name))];
        for ((key, payload), (operand, value)) in
            variant.fields.iter().zip(operands.iter().zip(values))
        {
            if self.module.payload(operand.ty(), 8)? != *payload {
                return Err("enum field type mismatch".into());
            }
            entries.push(format!("{key}: {value}"));
        }
        Ok(format!("{{ {} }}", entries.join(", ")))
    }

    pub(super) fn enum_field(&self, base: &Place, variant: Id, index: usize) -> Result<String> {
        let Type::Adt(adt) = base.ty.get() else {
            return Err("expected an enum place".into());
        };
        let variant = self.module.enum_variant(adt, variant)?;
        let (key, _) = variant
            .fields
            .get(index)
            .ok_or_else(|| format!("unknown variant field {index}"))?;
        Ok(format!("{}.{key}", self.place(base, false)?))
    }

    /// `match` on a payload enum, with or without a fallback arm.
    pub(super) fn payload_enum_switch(
        &mut self,
        switch: &Switch,
        place: &Place,
        adt: &Adt,
        depth: usize,
        lines: &mut Vec<String>,
    ) -> Result<()> {
        let mut names: BTreeMap<Id, String> = self
            .module
            .payload_enum(adt)?
            .into_iter()
            .map(|variant| (variant.id, variant.name))
            .collect();
        let mut labels = vec![Vec::new(); switch.branches.len()];
        for (label, branch) in &switch.data.branches {
            let ConstantKind::Discriminant(kind, variant) = &label.get().kind else {
                return Err("expected an enum variant label".into());
            };
            if kind.id != adt.id {
                return Err("invalid enum variant label".into());
            }
            let name = names
                .remove(variant)
                .ok_or("unknown or repeated enum variant")?;
            labels
                .get_mut(*branch)
                .ok_or("missing enum arm")?
                .push(format!("case {}:", js_string(&name)));
        }
        match switch.data.fallback {
            Some(fallback) if !names.is_empty() => labels
                .get_mut(fallback)
                .ok_or("missing enum fallback arm")?
                .push("default:".into()),
            Some(_) => return Err("unreachable enum fallback arm".into()),
            None if !names.is_empty() => return Err("non-exhaustive enum match".into()),
            None => {}
        }
        if labels.iter().any(Vec::is_empty) {
            return Err("unreferenced enum arm".into());
        }
        let selector = format!("{}.{TAG_KEY}", self.place(place, false)?);
        self.switch_arms(
            &selector,
            labels.into_iter().zip(&switch.branches),
            depth,
            lines,
        )
    }
}

impl Module {
    /// Non-empty tuples of payload values, as `match (a, b)` builds. They
    /// lower to arrays and stay private to the module.
    pub(super) fn tuple_arity(&self, adt: &Adt) -> Result<usize> {
        let Some(items) = adt.generics.get("types") else {
            return Err("expected a tuple".into());
        };
        if adt.builtin.as_deref() != Some("Tuple")
            || items.is_empty()
            || adt
                .generics
                .iter()
                .any(|(key, args)| key != "types" && !args.is_empty())
        {
            return Err("expected a non-empty tuple".into());
        }
        for item in items {
            let item: Untagged<Type> = decode(item)?;
            // Derived `PartialEq` on an enum matches on `(&self, &other)`.
            if let Type::Ref(_, base, Mutability::Shared) = item.get()
                && let Type::Adt(inner) = base.get()
                && (self.is_payload_enum(inner) || self.u32_variants(inner).is_ok())
            {
                continue;
            }
            self.payload(item.get(), 8)?;
        }
        Ok(items.len())
    }
}
