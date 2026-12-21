//! Selected immutable-record trait admission only. Adapted from the later
//! LLBC storage-source metadata validator; admits no references or storage.
use crate::{llbc as l, scalar_core::RecordContext};
use serde_json::json;

type Result<T> = std::result::Result<T, String>;

fn is_opaque_str_searcher(decl: &l::TypeDeclaration, adt: &l::Adt) -> bool {
    let path = &decl.item_meta.name;
    if path.len() != 4
        || !path.iter().zip(["core", "str", "pattern", "StrSearcher"]).all(|(part, expected)| {
            matches!(part, l::PathPart::Ident { ident: (name, disambiguator) } if name == expected && *disambiguator == 0)
        })
    {
        return false;
    }
    let params = |index, name: &str| {
        json!({
            "index":index,"name":name,"variance":"Covariant","mutability":"Shared","late_bound":false
        })
    };
    !decl.item_meta.is_local
        && !decl.item_meta.is_extern
        && decl.item_meta.opacity == "Foreign"
        && decl.item_meta.lang_item.is_none()
        && decl.item_meta.diagnostic_item.is_null()
        && decl.src == "Normal"
        && decl.kind == "Opaque"
        && decl.ptr_metadata == "None"
        && serde_json::to_value(&decl.generics).ok()
            == Some(json!({
                "regions":[params(0, "'a"), params(1, "'b")], "types":[], "const_generics":[],
                "trait_clauses":[], "outlives":[], "trait_type_constraints":[]
            }))
        && adt.builtin.is_none()
        && serde_json::to_value(&adt.generics).ok()
            == Some(json!({
                "regions":[{"Var":{"Free":0}}, {"Var":{"Free":1}}],
                "types":[], "const_generics":[], "trait_refs":[]
            }))
}
pub(crate) fn validate_trait_table(source: &l::Source, records: &RecordContext) -> Result<()> {
    let entries = source
        .translated
        .trait_impls
        .as_deref()
        .ok_or("record source requires explicit trait implementation metadata")?;
    #[derive(PartialEq)]
    enum Applicability {
        Selected,
        Distinct,
        Variable,
    }
    fn classify(
        ty: &l::Type,
        records: &RecordContext,
        known_types: &std::collections::BTreeMap<l::Id, &l::TypeDeclaration>,
    ) -> Result<Applicability> {
        let children = |values: &[serde_json::Value]| -> Result<bool> {
            let mut selected = false;
            for value in values {
                let ty: l::Untagged<l::Type> = serde_json::from_value(value.clone())
                    .map_err(|_| "malformed trait type argument")?;
                selected |= classify(ty.get(), records, known_types)? == Applicability::Selected;
            }
            Ok(selected)
        };
        Ok(match ty {
            l::Type::TypeVar(value) => {
                let valid = value.as_object().is_some_and(|o| o.len() == 1)
                    && (value
                        .get("Free")
                        .and_then(serde_json::Value::as_u64)
                        .is_some_and(|n| usize::try_from(n).is_ok())
                        || value
                            .get("Bound")
                            .and_then(serde_json::Value::as_array)
                            .is_some_and(|a| {
                                a.len() == 2
                                    && a.iter().all(|n| {
                                        n.as_u64().is_some_and(|n| usize::try_from(n).is_ok())
                                    })
                            }));
                if !valid {
                    return Err("unknown trait type-variable identity".into());
                }
                Applicability::Variable
            }
            l::Type::Scalar(l::Scalar::Bool) => Applicability::Distinct,
            // Checked host geometry and scrolling signatures can contribute
            // these closed primitive implementations to an otherwise unrelated
            // unit. Classifying their Self type does not lower the operations.
            l::Type::Scalar(l::Scalar::Integer(l::IntegerType::Signed(width)))
                if width == "I32" =>
            {
                Applicability::Distinct
            }
            l::Type::Scalar(l::Scalar::Float(width)) if width == "F64" => Applicability::Distinct,
            l::Type::Scalar(l::Scalar::Integer(l::IntegerType::Unsigned(width)))
                if ["U8", "U16", "U32", "U64", "U128", "Usize"].contains(&width.as_str()) =>
            {
                Applicability::Distinct
            }
            l::Type::Adt(adt) => {
                let vector = records.vectors.element(ty)?.is_some();
                let string = records.owned_text.is_string(ty);
                let text = crate::scalar_core::promoted_str::is_str(ty);
                if text {
                    let decl = known_types
                        .get(&adt.id)
                        .ok_or("unknown borrowed Str trait type")?;
                    if decl.item_meta.is_local || decl.item_meta.is_extern
                        || !matches!(decl.item_meta.name.as_slice(),[l::PathPart::Builtin {builtin:(name,_)}] if name == "Str")
                        || decl.src != serde_json::json!({"Builtin":"Str"})
                        || decl.ptr_metadata != "Length"
                        || decl.generics.values().any(|v|!v.is_empty())
                        || decl.kind.as_object().is_none_or(|o|o.len()!=1)
                        || decl.kind["Struct"].as_array().is_none_or(|a| a.len()!=1 || a[0]["ty"] != serde_json::json!({"Untagged":{"Slice":[{"Untagged":{"Scalar":{"Integer":{"Unsigned":"U8"}}}},null]}}))
                    { return Err("invalid borrowed Str trait declaration".into()); }
                }
                if adt.builtin.is_none() && !vector && !string {
                    let declaration = known_types
                        .get(&adt.id)
                        .ok_or("unknown nominal trait type argument")?;
                    // A known alias is not a distinct nominal Self: it may erase
                    // to a selected record. The one checked foreign nominal
                    // has only lifetime binders and cannot hide type arguments.
                    // Its body and search operations stay outside this check.
                    let kind = &declaration.kind;
                    if !is_opaque_str_searcher(declaration, adt)
                        && !kind.as_object().is_some_and(|kind| {
                            kind.len() == 1
                                && (kind.get("Struct").is_some_and(serde_json::Value::is_array)
                                    || kind.get("Enum").is_some_and(serde_json::Value::is_array))
                        })
                    {
                        return Err(
                            "alias or opaque nominal trait argument requires separate admission"
                                .into(),
                        );
                    }
                }
                if adt
                    .builtin
                    .as_deref()
                    .is_some_and(|b| b != "Tuple" && !text)
                    || adt.generics.keys().any(|k| {
                        !["types", "regions", "const_generics", "trait_refs"].contains(&k.as_str())
                    })
                {
                    return Err("unknown trait ADT argument shape".into());
                }
                let nested = children(adt.generics.get("types").map_or(&[], Vec::as_slice))?;
                if records.ids.contains_key(&adt.id) && adt.builtin.is_none() || nested {
                    Applicability::Selected
                } else {
                    Applicability::Distinct
                }
            }
            l::Type::Ref(_, inner, _) | l::Type::Array(inner, ..) | l::Type::Slice(inner, _) => {
                if classify(inner.get(), records, known_types)? == Applicability::Selected {
                    Applicability::Selected
                } else {
                    Applicability::Distinct
                }
            }
            _ => return Err("unknown or opaque trait type argument".into()),
        })
    }
    let known_types: std::collections::BTreeMap<_, _> = source
        .translated
        .type_decls
        .iter()
        .flatten()
        .map(|t| (t.def_id, t))
        .collect();
    let mut identities = std::collections::BTreeSet::new();
    for entry in entries.iter().filter(|e| !e.is_null()) {
        let id = entry
            .get("def_id")
            .and_then(serde_json::Value::as_u64)
            .ok_or("malformed trait implementation identity")?;
        if !identities.insert(id) {
            return Err("duplicate trait implementation identity".into());
        }
        let meta: l::ItemMeta = serde_json::from_value(
            entry
                .get("item_meta")
                .cloned()
                .ok_or("missing trait implementation metadata")?,
        )
        .map_err(|_| "malformed trait implementation metadata")?;
        let generated = entry.get("src") == Some(&serde_json::Value::String("Builtin".into()));
        if generated {
            // Charon also emits generic Clone implementations for callback
            // pointers. Their Self is disjoint from every record.
            if entry
                .pointer("/impl_trait/generics/types/0/Untagged/FnPtr")
                .is_some()
            {
                crate::llbc_callback_targets::copy::pointer_clone(source, entry)?;
                continue;
            }
            l::generated_destruct::check(source, entry)?;
        }
        if (!generated && entry.get("src") != Some(&serde_json::Value::String("Normal".into())))
            || !entry
                .get("methods")
                .is_some_and(serde_json::Value::is_array)
        {
            return Err(
                "record source refuses unknown trait implementation source/method metadata".into(),
            );
        }
        let trait_ref: l::TraitReference = serde_json::from_value(
            entry
                .get("impl_trait")
                .cloned()
                .ok_or("missing implemented trait")?,
        )
        .map_err(|_| "malformed implemented trait")?;
        if !trait_ref.generics.contains_key("types")
            || trait_ref.generics.keys().any(|k| {
                !["types", "regions", "const_generics", "trait_refs"].contains(&k.as_str())
            })
        {
            return Err("record source refuses unknown trait argument metadata".into());
        }
        let arguments = trait_ref
            .generics
            .get("types")
            .ok_or("missing trait Self argument")?;
        if arguments.is_empty() {
            return Err("missing trait Self argument".into());
        }
        for (position, argument) in arguments.iter().enumerate() {
            let ty: l::Untagged<l::Type> = serde_json::from_value(argument.clone())
                .map_err(|_| "malformed trait type argument")?;
            let applicability = classify(ty.get(), records, &known_types)?;
            if applicability == Applicability::Selected && !generated {
                return Err(
                    "trait/destructor implementations on admitted records require separate lowering"
                        .into(),
                );
            }
            if position == 0 && applicability == Applicability::Variable {
                return Err("opaque trait Self may apply to admitted record".into());
            }
        }
        if meta.is_local && !generated {
            let generics: l::Generics = serde_json::from_value(
                entry
                    .get("generics")
                    .cloned()
                    .ok_or("missing local trait generics")?,
            )
            .map_err(|_| "malformed local trait generics")?;
            if generics.values().any(|v| !v.is_empty()) {
                return Err("generic local trait implementation may cover admitted records".into());
            }
        }
    }
    Ok(())
}
