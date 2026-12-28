//! Checked LLBC value admission for nominal fieldless repr(u32) enums.
#![allow(dead_code)] // Shared-unit admission, not used by the legacy executable.
use super::{Result, c, l};
use serde_json::{Value, json};
use std::collections::{BTreeMap, BTreeSet};

type Tags = BTreeMap<l::Id, u32>;

struct Schema {
    tags: Tags,
    copy: Option<CopyImplementation>,
    owner_crate: Option<String>,
}

struct CopyImplementation {
    id: u64,
    trait_id: l::Id,
}

#[derive(Default)]
pub(crate) struct Enums {
    schemas: BTreeMap<l::Id, Result<Schema>>,
    selected: BTreeMap<l::Id, c::EnumId>,
    pub layouts: Vec<c::EnumLayout>,
}

fn no_generics() -> Value {
    json!({"regions":[],"types":[],"const_generics":[],"trait_clauses":[],
        "outlives":[],"trait_type_constraints":[]})
}
fn type_args(types: Value) -> Value {
    json!({"regions":[],"types":types,"const_generics":[],"trait_refs":[]})
}
fn adt(id: l::Id) -> Value {
    json!({"Untagged":{"Adt":{"id":id,"generics":type_args(json!([])),"builtin":null}}})
}

impl Enums {
    pub(crate) fn identify(source: &l::Source) -> Self {
        let mut table = Self::default();
        for declaration in source.translated.type_decls.iter().flatten() {
            // Route explicit integer layouts through the same schema check.
            // A selected narrow enum then reports the unsupported repr at its
            // declaration, before its discriminant looks like a generic effect.
            if declaration.kind.get("Enum").is_some()
                && declaration.layout.as_array().is_some_and(|entries| {
                    entries.iter().any(|entry| {
                        entry
                            .pointer("/value/repr/explicit_discr_type/Unsigned")
                            .is_some_and(Value::is_string)
                    })
                })
            {
                table
                    .schemas
                    .insert(declaration.def_id, check(source, declaration));
            }
        }
        table
    }

    pub(crate) fn is_candidate(&self, adt: &l::Adt) -> bool {
        self.schemas.contains_key(&adt.id)
    }

    fn schema(&self, adt: &l::Adt) -> Result<Option<&Schema>> {
        let Some(result) = self.schemas.get(&adt.id) else {
            return Ok(None);
        };
        if adt.builtin.is_some()
            || serde_json::to_value(&adt.generics).ok() != Some(type_args(json!([])))
        {
            return Err("fieldless enum use has unsupported arguments".into());
        }
        match result {
            Ok(schema) => Ok(Some(schema)),
            Err(reason) => Err(reason.clone()),
        }
    }

    /// Read the tags without enrolling the enum in a Core compilation unit.
    pub(super) fn checked_variants(&self, adt: &l::Adt) -> Result<Option<&BTreeMap<l::Id, u32>>> {
        Ok(self.schema(adt)?.map(|schema| &schema.tags))
    }

    pub(crate) fn checked_copy_layout(&self, adt: &l::Adt) -> Result<bool> {
        Ok(self
            .schema(adt)?
            .is_some_and(|schema| schema.copy.is_some()))
    }

    pub(crate) fn require_copy_operand(&self, ty: &l::Type, witness: &Value) -> Result<l::Id> {
        let wrong = || "storage requires the checked nominal enum Copy operand".to_owned();
        let l::Type::Adt(adt_type) = ty else {
            return Err(wrong());
        };
        let implementation = self
            .schema(adt_type)?
            .and_then(|schema| schema.copy.as_ref())
            .ok_or_else(wrong)?;
        if *witness
            != json!({"Untagged":{
                "kind":{"TraitImpl":{"id":implementation.id,"generics":type_args(json!([]))}},
                "trait_decl_ref":{
                    "id":implementation.trait_id,
                    "generics":type_args(json!([adt(adt_type.id)]))
                }
            }})
        {
            return Err(wrong());
        }
        Ok(adt_type.id)
    }

    /// Admit an inherent method through the ordinary closed value-call path.
    /// Both Charon owner identities must agree with the checked nominal layout.
    pub(crate) fn value_method(&self, declaration: &l::Declaration) -> Result<Option<l::Id>> {
        let path = declaration.item_meta.name.as_slice();
        let owner_from_path = match path {
            [.., l::PathPart::Other(implementation), _] => {
                implementation.pointer("/Impl/Ty/skip_binder")
            }
            _ => None,
        };
        let candidate = |ty: &Value| {
            let id = l::Id::try_from(ty.pointer("/Untagged/Adt/id")?.as_u64()?).ok()?;
            self.schemas.get(&id).map(|schema| (id, schema))
        };
        let Some((id, schema)) = declaration
            .src
            .pointer("/InherentImpl/self_ty")
            .and_then(candidate)
            .or_else(|| owner_from_path.and_then(candidate))
        else {
            return Ok(None);
        };
        let schema = schema.as_ref().map_err(String::clone)?;
        let owner = adt(id);
        let expected_path = json!({"Impl":{"Ty":{
            "params":no_generics(),"skip_binder":owner,"kind":"InherentImplBlock"
        }}});
        let named = matches!(path, [prefix @ .., l::PathPart::Other(implementation), method]
            if implementation == &expected_path
                && !prefix.is_empty()
                && schema.owner_crate.is_some()
                && prefix[0].ident() == schema.owner_crate.as_deref()
                && prefix.iter().all(|part| part.ident().is_some_and(|name| !name.is_empty()))
                && method.ident().is_some_and(|name| !name.is_empty()));
        if !named
            || declaration.src != json!({"InherentImpl":{"self_ty":owner}})
            || !declaration.item_meta.is_local
            || declaration.item_meta.is_extern
            || declaration.item_meta.opacity != "Transparent"
            || declaration.item_meta.lang_item.is_some()
            || !declaration.item_meta.diagnostic_item.is_null()
        {
            return Err("fieldless inherent method owner metadata mismatch".into());
        }
        if serde_json::to_value(&declaration.generics).ok() != Some(no_generics())
            || declaration.signature
                != json!({"is_unsafe":false,"abi":"Rust","is_variadic":false,"inputs":[owner],
                    "output":{"Untagged":{"Scalar":{"Integer":{"Unsigned":"U32"}}}}})
        {
            return Err(
                "fieldless inherent method requires a closed by-value receiver and u32 result"
                    .into(),
            );
        }
        Ok(Some(id))
    }

    pub(crate) fn select(&mut self, adt: &l::Adt) -> Result<bool> {
        let Some(schema) = self.schema(adt)? else {
            return Ok(false);
        };
        if !self.selected.contains_key(&adt.id) {
            let discriminants = schema.tags.values().copied().collect();
            self.selected.insert(adt.id, c::EnumId(self.layouts.len()));
            self.layouts.push(c::EnumLayout { discriminants });
        }
        Ok(true)
    }

    /// Join an independently admitted layout by its original declaration and tags.
    pub(crate) fn bind_existing(&mut self, nominal: l::Id, target: c::EnumId) -> Result<()> {
        let schema = self
            .schemas
            .get(&nominal)
            .ok_or("missing source enum identity")?;
        let layout = self
            .layouts
            .get(target.0)
            .ok_or("missing target enum layout")?;
        if !layout.discriminants.iter().copied().eq(schema
            .as_ref()
            .map_err(Clone::clone)?
            .tags
            .values()
            .copied())
            || self.selected.contains_key(&nominal)
            || self.selected.values().any(|id| *id == target)
        {
            return Err("target enum differs from its original checked discriminants".into());
        }
        self.selected.insert(nominal, target);
        Ok(())
    }

    pub(crate) fn layout(&self, adt: &l::Adt) -> Result<Option<c::EnumId>> {
        let Some(_) = self.schema(adt)? else {
            return Ok(None);
        };
        self.selected
            .get(&adt.id)
            .copied()
            .map(Some)
            .ok_or_else(|| "enum identity was not selected in the LLBC unit".into())
    }

    pub(crate) fn selected_layout(&self, nominal: l::Id) -> Option<c::EnumId> {
        self.selected.get(&nominal).copied()
    }

    pub(crate) fn constructor_tag(&self, adt: &l::Adt, variant: l::Id) -> Result<u32> {
        self.schema(adt)?
            .and_then(|schema| schema.tags.get(&variant))
            .copied()
            .ok_or_else(|| "unknown fieldless enum variant".into())
    }
}

pub(crate) fn check_value_method_call(call: &l::CallStatement, receiver: l::Id) -> Result<()> {
    let l::Function::Regular(reference) = &call.call.func;
    let [l::Operand::Move(place)] = call.call.args.as_slice() else {
        return Err(
            "fieldless inherent method call requires one checked local receiver move".into(),
        );
    };
    if !matches!(place.kind, l::PlaceKind::Local(_))
        || !matches!(place.ty.get(), l::Type::Adt(adt)
            if adt.id == receiver && adt.builtin.is_none()
                && serde_json::to_value(&adt.generics).ok() == Some(type_args(json!([]))))
        || call.call.safety != "Inherit"
        || serde_json::to_value(&reference.generics).ok() != Some(type_args(json!([])))
    {
        return Err(
            "fieldless inherent method call requires one checked local receiver move".into(),
        );
    }
    Ok(())
}

impl l::Source {
    /// Check the original target layout before matching the functional
    /// decoder. Its constructor numbers are positions in declaration order.
    pub fn checked_fieldless_tags(&self, slot: l::Id) -> Result<Vec<u32>> {
        let d = self
            .translated
            .type_decls
            .get(slot)
            .and_then(Option::as_ref)
            .filter(|d| d.def_id == slot)
            .ok_or("invalid fieldless enum declaration identity")?;
        let schema = check(self, d)?;
        let variants = d.kind["Enum"]
            .as_array()
            .ok_or("missing fieldless enum variants")?;
        if variants.iter().enumerate().any(|(i, v)| v["id"] != i) {
            return Err("fieldless enum variant order mismatch".into());
        }
        Ok(schema.tags.into_values().collect())
    }
}

fn check(source: &l::Source, declaration: &l::TypeDeclaration) -> Result<Schema> {
    let tags = l::u32_enum_variants(
        declaration,
        &l::Adt {
            id: declaration.def_id,
            builtin: None,
            generics: BTreeMap::new(),
        },
    )?;
    if tags.is_empty()
        || declaration.item_meta.is_extern
        || declaration.item_meta.opacity != "Transparent"
        || declaration.src != "Normal"
        || declaration.ptr_metadata != "None"
        || serde_json::to_value(&declaration.generics).ok() != Some(no_generics())
    {
        return Err("fieldless enum requires a local nongeneric inhabited declaration".into());
    }
    let copy = check_traits(source, declaration.def_id)?;
    let [target] = source.translated.target_information.as_slice() else {
        return Err("fieldless enum requires single target layout".into());
    };
    let [entry] = declaration
        .layout
        .as_array()
        .map(Vec::as_slice)
        .unwrap_or(&[])
    else {
        return Err("fieldless enum requires single target layout".into());
    };
    if entry["key"] != target.key {
        return Err("fieldless enum target layout mismatch".into());
    }
    let layout = &entry["value"];
    let four = json!({"Untagged":{"Constant":{"Untagged":{
        "kind":{"Integer":{"Unsigned":["Usize","4"]}},
        "ty":{"Untagged":{"Scalar":{"Integer":{"Unsigned":"Usize"}}}}
    }}}});
    let discriminator = &layout["discriminator"]["Branch"];
    let children = discriminator["children"]
        .as_array()
        .ok_or("missing enum discriminator cases")?;
    if layout["size"]["chosen"] != four
        || layout["align"]["chosen"] != four
        || layout["inhabited"] != json!({"Untagged":"True"})
        || !layout["union_chunks"].is_null()
        || discriminator["offset"]["chosen"] != 0
        || discriminator["int_ty"] != json!({"Unsigned":"U32"})
        || discriminator["fallback"] != "Invalid"
        || children.len() != tags.len()
    {
        return Err("fieldless enum layout is not a direct u32 tag".into());
    }
    let mut seen = BTreeSet::new();
    for arm in children {
        let id = arm[1]["Known"]
            .as_u64()
            .and_then(|raw| l::Id::try_from(raw).ok())
            .ok_or("malformed enum discriminator case")?;
        let tag = tags.get(&id).ok_or("unknown enum discriminator variant")?;
        let bound = json!({"Unsigned":["U32", tag.to_string()]});
        if !seen.insert(id) || *arm != json!([{"start":bound,"end":bound},{"Known":id}]) {
            return Err("fieldless enum discriminator does not match its declared tag".into());
        }
    }
    let variants = layout["variant_layouts"]
        .as_array()
        .ok_or("missing enum variant layouts")?;
    if variants.len() != tags.len()
        || variants.iter().zip(tags.values()).any(|(layout, tag)| {
            layout["field_offsets"] != json!([])
                || layout["inhabited"] != json!({"Untagged":"True"})
                || layout["tagger"] != json!([[0,{"Unsigned":["U32",tag.to_string()]}]])
        })
    {
        return Err("fieldless enum variant layout mismatch".into());
    }
    let owner_crate = declaration
        .item_meta
        .name
        .first()
        .and_then(l::PathPart::ident)
        .map(str::to_owned);
    Ok(Schema {
        tags,
        copy,
        owner_crate,
    })
}

fn standard_trait(source: &l::Source, marker: &str, path: &[&str]) -> Result<Option<l::Id>> {
    let exact_path = |declaration: &l::TraitDeclaration| {
        declaration.item_meta.name.len() == path.len()
            && declaration
                .item_meta
                .name
                .iter()
                .zip(path)
                .all(|(part, name)| part.ident() == Some(name))
    };
    let mut candidates = source
        .translated
        .trait_decls
        .iter()
        .flatten()
        .filter(|declaration| {
            exact_path(declaration) || declaration.item_meta.lang_item.as_deref() == Some(marker)
        });
    let Some(declaration) = candidates.next() else {
        return Ok(None);
    };
    if candidates.next().is_some() {
        return Err(format!("ambiguous core {marker} trait"));
    }
    let mut generics = no_generics();
    generics["types"] = json!([{"index":0,"name":"Self","variance":"Unknown"}]);
    let metadata = &declaration.details;
    if !exact_path(declaration)
        || declaration.item_meta.is_local
        || declaration.item_meta.is_extern
        || declaration.item_meta.lang_item.as_deref() != Some(marker)
        || metadata.get("generics") != Some(&generics)
        || metadata.get("src") != Some(&json!("Normal"))
        || metadata.get("is_unsafe") != Some(&json!(false))
        || metadata.get("is_auto") != Some(&json!(false))
        || (marker == "Copy" && metadata.get("methods") != Some(&json!([])))
    {
        return Err(format!("fieldless enum requires the core {marker} trait"));
    }
    Ok(Some(declaration.def_id))
}

fn nominal_self(arguments: &[Value], id: l::Id) -> bool {
    arguments
        .first()
        .and_then(|value| value.pointer("/Untagged/Adt/id"))
        .and_then(Value::as_u64)
        .and_then(|raw| l::Id::try_from(raw).ok())
        == Some(id)
}

fn check_traits(source: &l::Source, id: l::Id) -> Result<Option<CopyImplementation>> {
    let copy_trait = standard_trait(source, "Copy", &["core", "marker", "Copy"])?;
    let drop_trait = standard_trait(source, "Drop", &["core", "ops", "drop", "Drop"])?;
    let entries = source
        .translated
        .trait_impls
        .as_deref()
        .ok_or("fieldless enum requires explicit trait implementation metadata")?;
    let known: BTreeSet<_> = source
        .translated
        .trait_decls
        .iter()
        .flatten()
        .map(|d| d.def_id)
        .collect();
    let mut implementation_ids = BTreeSet::new();
    let self_type = adt(id);
    let mut copy = None;
    for entry in entries.iter().filter(|entry| !entry.is_null()) {
        let own_id = entry["def_id"]
            .as_u64()
            .ok_or("malformed fieldless enum trait implementation identity")?;
        if !implementation_ids.insert(own_id) {
            return Err("duplicate fieldless enum trait implementation identity".into());
        }
        let reference: l::TraitReference = serde_json::from_value(entry["impl_trait"].clone())
            .map_err(|_| "malformed fieldless enum implemented trait")?;
        if !known.contains(&reference.id) {
            return Err("unknown fieldless enum implemented trait".into());
        }
        let arguments = reference
            .generics
            .get("types")
            .filter(|args| !args.is_empty())
            .ok_or("missing fieldless enum trait Self argument")?;
        let implemented_self: l::Untagged<l::Type> =
            serde_json::from_value(arguments[0].clone())
                .map_err(|_| "malformed fieldless enum trait Self type")?;
        if (Some(reference.id) == copy_trait || Some(reference.id) == drop_trait)
            && matches!(
                implemented_self.get(),
                l::Type::TypeVar(_) | l::Type::Unsupported
            )
        {
            return Err("opaque Copy or Drop Self type may cover a fieldless enum".into());
        }
        if !nominal_self(arguments, id) {
            continue;
        }
        if Some(reference.id) == drop_trait {
            return Err("fieldless enum with an explicit Drop implementation is refused".into());
        }
        let exact_copy = Some(reference.id) == copy_trait;
        let methods = entry["methods"].as_array();
        if arguments[0] != self_type
            || entry["impl_trait"]["generics"] != type_args(json!(arguments))
            || entry["item_meta"]["is_local"] != true
            || entry["item_meta"]["is_extern"] != false
            || entry["src"] != "Normal"
            || entry["is_negative"] != false
            || entry["is_unsafe"] != false
            || entry["generics"] != no_generics()
            || methods.is_none()
            || (exact_copy
                && (arguments.len() != 1
                    || methods.is_none_or(|methods| !methods.is_empty())
                    || copy.is_some()))
        {
            return Err(if exact_copy {
                "fieldless enum requires one exact local Copy implementation"
            } else {
                "malformed trait implementation for fieldless enum"
            }
            .into());
        }
        if exact_copy {
            copy = Some(CopyImplementation {
                id: own_id,
                trait_id: reference.id,
            });
        }
    }
    // A retained Drop method must also be refused if its implementation entry was omitted.
    if let Some(trait_id) = drop_trait {
        for declaration in source.translated.fun_decls.iter().flatten() {
            let Some(method) = declaration.src.get("TraitImpl") else {
                continue;
            };
            let Ok(method) = serde_json::from_value::<l::TraitMethodSource>(method.clone()) else {
                return Err("malformed fieldless enum trait method metadata".into());
            };
            if method.trait_ref.id == trait_id
                && method
                    .trait_ref
                    .generics
                    .get("types")
                    .is_some_and(|args| nominal_self(args, id))
            {
                return Err(
                    "fieldless enum with an explicit Drop implementation is refused".into(),
                );
            }
        }
    }
    Ok(copy)
}
