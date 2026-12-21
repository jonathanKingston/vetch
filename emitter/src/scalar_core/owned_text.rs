//! Recognize Charon's exact content-only String intrinsics.
#![allow(dead_code)] // Shared-unit admission, not used by the legacy executable.
use super::{Result, l};
use serde_json::{Value, json};
use std::collections::BTreeMap;
pub(crate) mod bytes;
pub(crate) mod host_window;
pub(crate) mod prefix;
pub(crate) mod projected_mut;
pub(crate) mod view;

#[derive(Default)]
pub(crate) struct Intrinsics {
    string: Option<l::Id>,
    string_glue: Option<l::Id>,
    from_str: BTreeMap<l::Id, Result<()>>,
    as_str: BTreeMap<l::Id, Result<()>>,
    as_bytes: BTreeMap<l::Id, Result<()>>,
    str_methods: BTreeMap<l::Id, (view::method::Method, Result<()>)>,
    pub(crate) patterns: BTreeMap<l::Id, Result<prefix::Target>>,
    str_view: Option<l::Id>,
    view_unit: Option<l::Id>,
}

fn named(meta: &l::ItemMeta, parts: &[&str]) -> bool {
    !meta.is_local
        && !meta.is_extern
        && meta.name.len() == parts.len()
        && meta
            .name
            .iter()
            .zip(parts)
            .all(|(part, name)| part.ident() == Some(name))
}
fn tag(value: Value) -> Value {
    json!({"Untagged": value})
}
fn arguments(regions: Value, types: Value) -> Value {
    json!({"regions":regions,"types":types,"const_generics":[],"trait_refs":[]})
}
fn parameters(regions: Value) -> Value {
    json!({"regions":regions,"types":[],"const_generics":[],"trait_clauses":[],
        "outlives":[],"trait_type_constraints":[]})
}
fn adt(id: l::Id, builtin: Option<&str>) -> Value {
    tag(json!({"Adt":{"id":id,"generics":arguments(json!([]),json!([])),"builtin":builtin}}))
}
fn signature(input: Value, output: Value) -> Value {
    json!({"is_unsafe":false,"abi":"Rust","is_variadic":false,"inputs":[input],"output":output})
}

impl Intrinsics {
    // The full call instantiation and ownership chain are checked by
    // the normal text plan. The functional join also needs the operation.
    pub(crate) fn is_strip_prefix(&self, id: l::Id) -> bool {
        matches!(self.patterns.get(&id),Some(Ok(target)) if target.method==prefix::Method::Prefix)
    }
    pub(crate) fn is_string_add(&self, id: l::Id) -> bool {
        matches!(self.patterns.get(&id),Some(Ok(target)) if target.method==prefix::Method::Add)
    }
    pub(crate) fn is_string(&self, ty: &l::Type) -> bool {
        matches!(ty, l::Type::Adt(adt) if Some(adt.id) == self.string
            && adt.builtin.is_none()
            && adt.generics.len() == 4
            && ["regions", "types", "const_generics", "trait_refs"]
                .iter().all(|key| adt.generics.get(*key).is_some_and(Vec::is_empty)))
    }

    pub(crate) fn canonical_str(&self, ty: &l::Type) -> bool {
        super::promoted_str::is_str(ty)
            && matches!(ty, l::Type::Adt(adt) if Some(adt.id)==self.str_view)
    }

    pub(crate) fn standard_destructor(&self, source: &l::Source) -> Result<l::Id> {
        let string = self.string.ok_or("missing standard String declaration")?;
        let raw = adt(string, None);
        let mut entries = source
            .translated
            .trait_impls
            .iter()
            .flatten()
            .filter(|entry| {
                entry["src"] == "Builtin"
                    && entry["impl_trait"]["generics"]["types"] == json!([raw])
            });
        let entry = entries.next().ok_or("missing standard String drop glue")?;
        if entries.next().is_some() {
            return Err("ambiguous standard String drop glue".into());
        }
        let id = l::generated_destruct::check(source, entry)?;
        let mut definitions = source
            .translated
            .fun_decls
            .iter()
            .flatten()
            .filter(|decl| decl.def_id == id);
        if !matches!(definitions.next(), Some(decl) if decl.body == "Opaque")
            || definitions.next().is_some()
        {
            return Err("wire release requires opaque standard String drop glue".into());
        }
        Ok(id)
    }

    pub(crate) fn identify(source: &l::Source) -> Result<Self> {
        let mut owned = Self::default();
        let declarations = &source.translated.type_decls;
        for declaration in declarations.iter().flatten() {
            if named(&declaration.item_meta, &["alloc", "string", "String"])
                && declaration.kind == "Opaque"
                && serde_json::to_value(&declaration.generics).ok() == Some(parameters(json!([])))
                && owned.string.replace(declaration.def_id).is_some()
            {
                return Err("duplicate owned String declaration".into());
            }
        }
        let Some(string) = owned.string else {
            return Ok(owned);
        };
        let mut string_views = declarations.iter().flatten().filter(|decl| {
            !decl.item_meta.is_local
                && !decl.item_meta.is_extern
                && matches!(decl.item_meta.name.as_slice(),
                [l::PathPart::Builtin { builtin: (name, _) }] if name == "Str")
        });
        let Some(view) = string_views.next() else {
            return Ok(owned);
        };
        if string_views.next().is_some() {
            return Err("duplicate borrowed Str declaration".into());
        }
        owned.str_view = Some(view.def_id);
        let result = adt(string, None);
        let string_view = adt(view.def_id, Some("Str"));
        for decl in source.translated.fun_decls.iter().flatten() {
            if let Some(method) = view::method::Method::classify(decl) {
                owned.str_methods.insert(
                    decl.def_id,
                    (method, method.check_declaration(decl, &string_view)),
                );
            }
            if decl.item_meta.diagnostic_item == "string_as_str"
                || matches!(decl.item_meta.name.as_slice(), [package, module, _, method]
                    if package.ident()==Some("alloc") && module.ident()==Some("string")
                        && method.ident()==Some("as_str"))
            {
                owned.as_str.insert(
                    decl.def_id,
                    view::check_declaration(decl, &result, &string_view),
                );
            }
            let [package, module, _, method] = decl.item_meta.name.as_slice() else {
                continue;
            };
            use super::byte_slices::ident;
            if ident(package, "alloc") && ident(module, "str") && ident(method, "to_owned") {
                let checked = bytes::check_to_owned(source, decl, &string_view, &result);
                owned.from_str.insert(decl.def_id, checked);
            }
            if ident(package, "alloc") && super::byte_slices::text_view_candidate(decl) {
                owned
                    .as_bytes
                    .insert(decl.def_id, bytes::check_view(decl, &result));
            }
            if package.ident() == Some("alloc")
                && module.ident() == Some("string")
                && method.ident() == Some("from")
                && decl.signature["output"] == result
            {
                let checked = check_from(source, decl, &result, view.def_id);
                owned.from_str.insert(decl.def_id, checked);
            }
        }
        if !owned.as_str.is_empty() || !owned.as_bytes.is_empty() || !owned.str_methods.is_empty() {
            let unit = json!({"Builtin":[{"Tuple":0},0]});
            for declaration in declarations.iter().flatten() {
                if !declaration.item_meta.is_local
                    && !declaration.item_meta.is_extern
                    && declaration.src == json!({"Builtin":"Tuple"})
                    && declaration.kind == "Opaque"
                    && matches!(declaration.item_meta.name.as_slice(),
                        [l::PathPart::Other(name)] if name == &unit)
                    && serde_json::to_value(&declaration.generics).ok()
                        == Some(parameters(json!([])))
                    && owned.view_unit.replace(declaration.def_id).is_some()
                {
                    return Err("duplicate String view unit declaration".into());
                }
            }
            Self::check_builtin_view(view)?;
        }
        owned.patterns = prefix::identify(source, view.def_id, string, owned.view_unit);
        if !owned.patterns.is_empty() || !owned.as_bytes.is_empty() {
            owned.string_glue = owned.standard_destructor(source).ok();
        }
        Ok(owned)
    }

    pub(super) fn check_builtin_view(view: &l::TypeDeclaration) -> Result<()> {
        if view.src != json!({"Builtin":"Str"})
            || serde_json::to_value(&view.generics).ok() != Some(parameters(json!([])))
            || !matches!(view.kind["Struct"].as_array().map(Vec::as_slice), Some([field])
                    if field["name"] == "_0" && field["is_positional"] == true
                        && field["ty"] == tag(json!({"Slice":[tag(json!({"Scalar":{"Integer":{"Unsigned":"U8"}}})),null]})))
        {
            return Err("String::as_str requires the builtin Str byte-slice declaration".into());
        }
        Ok(())
    }

    /// A borrowed-only crate need not mention alloc::String. Reuse the same
    /// Str declaration and method checks without enrolling it in other modes.
    pub(crate) fn standalone_text(&mut self, source: &l::Source, id: l::Id) -> Result<()> {
        let view = source
            .translated
            .type_decls
            .get(id)
            .and_then(Option::as_ref)
            .ok_or("missing standalone Str declaration")?;
        if view.def_id != id
            || view.item_meta.is_local
            || view.item_meta.is_extern
            || !matches!(view.item_meta.name.as_slice(), [l::PathPart::Builtin { builtin: (name, _) }] if name=="Str")
            || source
                .translated
                .type_decls
                .iter()
                .flatten()
                .filter(|d| d.def_id == id || d.src == json!({"Builtin":"Str"}))
                .count()
                != 1
            || self.str_view.is_some_and(|other| other != id)
        {
            return Err("ambiguous standalone Str declaration".into());
        }
        Self::check_builtin_view(view)?;
        if self.str_view.is_none() {
            self.str_view = Some(id);
            let ty = adt(id, Some("Str"));
            for d in source.translated.fun_decls.iter().flatten() {
                if let Some(method) = view::method::Method::classify(d) {
                    self.str_methods
                        .insert(d.def_id, (method, method.check_declaration(d, &ty)));
                }
            }
        }
        Ok(())
    }

    pub(crate) fn validate_from_str_call(
        &self,
        call: &l::CallStatement,
        checked_cleanup: bool,
    ) -> Result<bool> {
        let l::Function::Regular(target) = &call.call.func;
        let l::FunctionKind::Fun(id) = target.kind;
        let Some(check) = self.from_str.get(&id) else {
            return Ok(false);
        };
        check.clone()?;
        let regions = target.generics.get("regions").map(Vec::as_slice);
        if !matches!(regions, Some([region])
            if region["Body"].as_u64().is_some() && region.as_object().is_some_and(|e| e.len() == 1))
            || target.generics.len() != 4
            || !["types", "const_generics", "trait_refs"]
                .iter()
                .all(|key| target.generics.get(*key).is_some_and(Vec::is_empty))
            || call.call.safety != "Inherit"
        {
            return Err("String::from call metadata mismatch".into());
        }
        if !checked_cleanup {
            super::cleanup_free_call(call)?;
        }
        Ok(true)
    }
}

fn check_from(
    source: &l::Source,
    declaration: &l::Declaration,
    string: &Value,
    str_id: l::Id,
) -> Result<()> {
    let region = json!({"Var":{"Free":0}});
    let input = tag(json!({"Ref":[region,adt(str_id,Some("Str")),"Shared"]}));
    let parms = parameters(json!([{"index":0,"name":null,"variance":"Unknown",
        "mutability":"Unknown","late_bound":false}]));
    if declaration.item_meta.is_local
        || declaration.item_meta.is_extern
        || declaration.body != "Opaque"
        || declaration.signature != signature(input.clone(), string.clone())
        || serde_json::to_value(&declaration.generics).ok().as_ref() != Some(&parms)
    {
        return Err("String::from declaration signature mismatch".into());
    }
    let source_impl = &declaration.src["TraitImpl"];
    let trait_id = source_impl
        .pointer("/trait_ref/id")
        .and_then(Value::as_u64)
        .ok_or("missing String::from trait identity")?;
    let impl_id = source_impl
        .pointer("/impl_ref/id")
        .and_then(Value::as_u64)
        .ok_or("missing String::from implementation identity")?;
    let trait_ref = json!({"id":trait_id,"generics":arguments(json!([]),json!([string,input]))});
    let implementation = json!({"id":impl_id,"generics":arguments(json!([region]),json!([]))});
    let trait_method = json!({"TraitMethod":[trait_id,0]});
    if declaration.src
        != json!({"TraitImpl":{
            "impl_ref":implementation,"trait_ref":trait_ref,"item_id":0,"reuses_default":false
        }})
    {
        return Err("String::from implementation metadata mismatch".into());
    }
    let mut traits = source
        .translated
        .trait_decls
        .iter()
        .flatten()
        .filter(|candidate| candidate.def_id as u64 == trait_id);
    let from = traits.next().ok_or("missing core From trait declaration")?;
    let methods = &from.details["methods"];
    if traits.next().is_some()
        || !named(&from.item_meta, &["core", "convert", "From"])
        || from.details["src"] != "Normal"
        || from.details["is_unsafe"] != false
        || methods.as_array().is_none_or(|values| values.len() != 1)
        || methods[0]["kind"] != trait_method
        || methods[0]["skip_binder"]["name"] != "from"
        || methods[0]["skip_binder"]["signature"]
            != signature(
                tag(json!({"TypeVar":{"Free":1}})),
                tag(json!({"TypeVar":{"Free":0}})),
            )
        || methods[0]["skip_binder"]["item_meta"]["lang_item"] != "FromFn"
    {
        return Err("String::from requires the unique core From method".into());
    }
    let mut implementations = source
        .translated
        .trait_impls
        .iter()
        .flatten()
        .filter(|candidate| candidate["def_id"].as_u64() == Some(impl_id));
    let found = implementations
        .next()
        .ok_or("missing String::from implementation")?;
    let func_ref =
        json!({"id": declaration.def_id,"generics":arguments(json!([region]),json!([]))});
    if implementations.next().is_some()
        || found["item_meta"]["is_local"] != false
        || found["item_meta"]["is_extern"] != false
        || found["src"] != "Normal"
        || found["is_negative"] != false
        || found["is_unsafe"] != false
        || found["impl_trait"] != trait_ref
        || found["generics"] != parms
        || found["implied_trait_refs"] != json!([])
        || found["consts"] != json!([])
        || found["types"] != json!([])
        || found["methods"]
            != json!([{
                "params":parameters(json!([])),"skip_binder":func_ref,"kind":trait_method
            }])
    {
        return Err("String::from impl does not bind the selected method and types".into());
    }
    Ok(())
}
