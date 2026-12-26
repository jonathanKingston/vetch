//! Metadata-only foreign capability resolution against an authorized generated
//! boundary table. This module emits no Core/JavaScript and admits no host call.
pub(crate) mod apply;
mod callback;
pub(crate) mod fresh_record;
mod static_text;

#[cfg(test)]
mod tests;

use crate::{llbc as l, scalar_core};
use serde::Serialize;
use serde_json::Value;
use std::collections::{BTreeMap, BTreeSet};
type Result<T> = std::result::Result<T, String>;

#[derive(Debug, Serialize, PartialEq, Eq)]
pub struct SchemaWitness {
    pub contract: String,
    pub nominal_types: BTreeSet<l::Id>,
    pub borrowed: bool,
}
#[derive(Debug, Serialize, PartialEq, Eq)]
pub struct ResolvedCapability {
    pub declaration: l::Id,
    pub symbol: String,
    pub target_module: String,
    pub target_export: String,
    pub parameters: Vec<SchemaWitness>,
    pub result: SchemaWitness,
    pub readonly_regions: usize,
}
struct Schemas<'a> {
    types: BTreeMap<l::Id, &'a l::TypeDeclaration>,
    strings: scalar_core::owned_text::Intrinsics,
    vectors: scalar_core::vectors::Intrinsics,
}
fn empty_arguments(adt: &l::Adt) -> bool {
    adt.generics.len() == 4 && adt.generics.values().all(Vec::is_empty)
}
impl Schemas<'_> {
    fn contract(
        &self,
        ty: &l::Type,
        active: &mut BTreeSet<l::Id>,
        ids: &mut BTreeSet<l::Id>,
        depth: usize,
    ) -> Result<String> {
        if depth == 0 {
            return Err("host schema depth exceeded".into());
        }
        match ty {
            l::Type::Scalar(l::Scalar::Bool) => return Ok("bool".into()),
            l::Type::Scalar(l::Scalar::Integer(l::IntegerType::Unsigned(width)))
                if width == "U32" =>
            {
                return Ok("u32".into());
            }
            l::Type::Scalar(l::Scalar::Integer(l::IntegerType::Signed(width)))
                if width == "I32" =>
            {
                return Ok("i32".into());
            }
            l::Type::Scalar(l::Scalar::Float(width)) if width == "F64" => {
                return Ok("f64".into());
            }
            _ => {}
        }
        let l::Type::Adt(adt) = ty else {
            return Err("unsupported host payload type".into());
        };
        let decl = self.types.get(&adt.id).ok_or("unknown host nominal type")?;
        ids.insert(adt.id);
        if adt.builtin.as_deref() == Some("Tuple")
            && empty_arguments(adt)
            && decl.src == serde_json::json!({"Builtin":"Tuple"})
        {
            return Ok("unit".into());
        }
        if scalar_core::promoted_str::is_str(ty) {
            if decl.item_meta.is_local
                || decl.item_meta.is_extern
                || decl.src != serde_json::json!({"Builtin":"Str"})
                || decl.ptr_metadata != "Length"
                || decl.generics.len() != 6 || decl.generics.values().any(|v| !v.is_empty())
                || !matches!(decl.item_meta.name.as_slice(), [l::PathPart::Builtin {builtin:(name,_)}] if name=="Str")
                || decl.kind.as_object().is_none_or(|o|o.len()!=1)
                || decl.kind["Struct"].as_array().is_none_or(|fields|fields.len()!=1 || fields[0]["ty"]!=serde_json::json!({"Untagged":{"Slice":[{"Untagged":{"Scalar":{"Integer":{"Unsigned":"U8"}}}},null]}}))
            {
                return Err("invalid host Str declaration".into());
            }
            return Ok("text".into());
        }
        if self.strings.is_string(ty) {
            return Ok("text".into());
        }
        if let Some(element) = self.vectors.element(ty)? {
            return Ok(format!(
                "[{}]",
                self.contract(element.get(), active, ids, depth - 1)?
            ));
        }
        if let Some(payload) = l::option_schema::payload(decl, adt)? {
            return Ok(format!(
                "?{}",
                self.contract(payload.get(), active, ids, depth - 1)?
            ));
        }

        if adt.builtin.is_some()
            || !empty_arguments(adt)
            || !decl.item_meta.is_local
            || decl.item_meta.is_extern
            || decl.src != "Normal"
            || decl.generics.values().any(|v| !v.is_empty())
            || decl.kind.as_object().is_none_or(|o| o.len() != 1)
        {
            return Err("host payload requires a closed local record".into());
        }
        let fields = decl
            .kind
            .get("Struct")
            .and_then(Value::as_array)
            .ok_or("host payload requires a plain record")?;
        if !active.insert(adt.id) {
            return Err("recursive host record schema".into());
        }
        let mut names = BTreeSet::new();
        let mut result = Vec::new();
        for field in fields {
            let name = field["name"]
                .as_str()
                .ok_or("host record requires named fields")?;
            if name.is_empty()
                || !name.chars().all(|c| c.is_ascii_alphanumeric() || c == '_')
                || !names.insert(name)
            {
                return Err("invalid or duplicate host record field".into());
            }
            let ty: l::Untagged<l::Type> = serde_json::from_value(field["ty"].clone())
                .map_err(|_| "invalid host record field type")?;
            result.push(format!(
                "{name}:{}",
                self.contract(ty.get(), active, ids, depth - 1)?
            ));
        }
        active.remove(&adt.id);
        Ok(format!("{{{}}}", result.join(",")))
    }
    fn witness(
        &self,
        ty: &l::Type,
        raw: &Value,
        regions: usize,
        parameter: bool,
    ) -> Result<SchemaWitness> {
        let mut ids = BTreeSet::new();
        let mut borrowed = false;
        let value = if let l::Type::Ref(_, inner, l::Mutability::Shared) = ty {
            // The legacy typed decoder discards regions. Inspect the original
            // signature JSON here; do not infer a lifetime witness from it.
            let region = &raw["Untagged"]["Ref"][0];
            if !parameter
                || region.as_object().is_none_or(|o| o.len() != 1)
                || region
                    .get("Var")
                    .and_then(|v| v.get("Free"))
                    .and_then(Value::as_u64)
                    .is_none_or(|i| i as usize >= regions)
                || region["Var"].as_object().is_none_or(|o| o.len() != 1)
            {
                return Err("invalid host readonly reference region".into());
            }
            if !matches!(inner.get(), l::Type::Adt(_)) {
                return Err("host readonly reference requires text or record".into());
            }
            borrowed = true;
            inner.get()
        } else {
            ty
        };
        let mut active = BTreeSet::new();
        let result = if let l::Type::Adt(adt) = value
            && !parameter
        {
            let decl = self.types.get(&adt.id).ok_or("unknown host nominal type")?;
            l::result_schema::payloads(decl, adt)?.map(|sides| (adt.id, sides))
        } else {
            None
        };
        let contract = if let Some((id, [ok, err])) = result {
            ids.insert(id);
            format!(
                "result({},{})",
                self.contract(ok.get(), &mut active, &mut ids, 7)?,
                self.contract(err.get(), &mut active, &mut ids, 7)?
            )
        } else {
            self.contract(value, &mut active, &mut ids, 8)?
        };
        if borrowed && contract != "text" && !contract.starts_with('{') {
            return Err("host readonly reference requires text or record".into());
        }
        Ok(SchemaWitness {
            contract,
            nominal_types: ids,
            borrowed,
        })
    }
}
/// Resolve declarations only. Core effects, result decoding/alias policy and
/// source call/cleanup admission are separate, mandatory integration steps.
pub fn resolve(source: &l::Source, authorized: &[u8]) -> Result<Vec<ResolvedCapability>> {
    resolve_table(source, authorized, false)
}

/// Only this lane checks the immutable text result before exposing it to Core.
pub(crate) fn resolve_primitive(
    source: &l::Source,
    authorized: &[u8],
) -> Result<Vec<ResolvedCapability>> {
    resolve_table(source, authorized, true)
}

fn resolve_table(
    source: &l::Source,
    authorized: &[u8],
    primitive: bool,
) -> Result<Vec<ResolvedCapability>> {
    if source.charon_version != "0.1.343"
        || source.translated.preset != "Aeneas"
        || source.has_errors
    {
        return Err("host capability witness requires pinned error-free Aeneas LLBC".into());
    }
    source.translated.pointer_width()?;
    let table: Value =
        serde_json::from_slice(authorized).map_err(|_| "invalid authorized host table")?;
    let static_text = static_text::Authority::select(source, authorized, &table)?;
    if static_text.is_some() && !primitive {
        return Err("static-text imports require primitive LLBC lowering".into());
    }
    let imports = table["imports"]
        .as_object()
        .ok_or("missing authorized host imports")?;
    let signatures = table["host_signatures"]
        .as_object()
        .ok_or("missing authorized host signatures")?;
    if imports.keys().collect::<Vec<_>>() != signatures.keys().collect::<Vec<_>>() {
        return Err("host import/signature inventory differs".into());
    }
    let mut types = BTreeMap::new();
    for ty in source.translated.type_decls.iter().flatten() {
        if types.insert(ty.def_id, ty).is_some() {
            return Err("duplicate host nominal identity".into());
        }
    }
    // Reject duplicate/forged standard identities even if another declaration
    // would otherwise supply the selected schema.
    l::option_schema::identify(source)?;
    l::result_schema::identify(source)?;
    let schemas = Schemas {
        types,
        strings: scalar_core::owned_text::Intrinsics::identify(source)?,
        vectors: scalar_core::vectors::Intrinsics::identify(source)?,
    };
    let mut ids = BTreeSet::new();
    let mut symbols = BTreeSet::new();
    let mut resolved = Vec::new();
    for declaration in source.translated.fun_decls.iter().flatten() {
        if !ids.insert(declaration.def_id) {
            return Err("duplicate host function identity".into());
        }
        if !declaration.item_meta.is_extern {
            continue;
        }
        let body = &declaration.body["Extern"];
        let symbol = body["symbol"]
            .as_str()
            .ok_or("missing foreign host symbol")?;
        if !declaration.item_meta.is_local
            || declaration.src != "Normal"
            || body["definition"] != "Unlinked"
            || declaration.body.as_object().is_none_or(|o| o.len() != 1)
            || body.as_object().is_none_or(|o| o.len() != 2)
            || !symbols.insert(symbol)
        {
            return Err("invalid or duplicate foreign host declaration".into());
        }
        if let Some(policy) = &static_text {
            policy.declaration(source, declaration, symbol)?;
        }
        let import = imports
            .get(symbol)
            .and_then(Value::as_array)
            .ok_or("unauthorized host symbol")?;
        let [module, export] = import.as_slice() else {
            return Err("invalid authorized host import".into());
        };
        let module = module
            .as_str()
            .filter(|s| !s.is_empty())
            .ok_or("invalid host import module")?;
        let export = export
            .as_str()
            .filter(|s| *s == symbol || static_text.is_some())
            .ok_or("host import must preserve authorized symbol")?;
        let regions = declaration
            .generics
            .get("regions")
            .ok_or("missing host region binders")?;
        if declaration.generics.len() != 6
            || ![
                "types",
                "const_generics",
                "trait_clauses",
                "outlives",
                "trait_type_constraints",
            ]
            .iter()
            .all(|k| declaration.generics.get(*k).is_some_and(Vec::is_empty))
        {
            return Err("host declarations admit readonly regions only".into());
        }
        for (index, region) in regions.iter().enumerate() {
            if *region
                != serde_json::json!({"index":index,"name":null,"variance":"Covariant","mutability":"Unknown","late_bound":true})
            {
                return Err("invalid host region binder".into());
            }
        }
        let signature = &declaration.signature;
        if signature["is_unsafe"] != false
            || signature["abi"] != "Rust"
            || signature["is_variadic"] != false
            || signature.as_object().is_none_or(|o| o.len() != 5)
        {
            return Err("host requires safe nonvariadic Rust signature".into());
        }
        let inputs = signature["inputs"]
            .as_array()
            .ok_or("missing host parameters")?;
        let parameters = inputs
            .iter()
            .map(|input| {
                let ty: l::Untagged<l::Type> = serde_json::from_value(input.clone())
                    .map_err(|_| "invalid host parameter type")?;
                let witness = match ty.get() {
                    l::Type::FnPtr(binder) => callback::witness(
                        &schemas,
                        source,
                        table["callback_state"].as_str(),
                        binder,
                        &input["Untagged"]["FnPtr"],
                    ),
                    _ => schemas.witness(ty.get(), input, regions.len(), true),
                };
                witness.map_err(|error| format!("host parameter of {symbol}: {error}"))
            })
            .collect::<Result<Vec<_>>>()?;
        let output: l::Untagged<l::Type> = serde_json::from_value(signature["output"].clone())
            .map_err(|_| "invalid host result type")?;
        let (contracts, result) = if let Some(policy) = &static_text {
            (
                policy.parameter_contracts(inputs, &parameters, regions.len())?,
                policy.result(&schemas, output.get(), &signature["output"])?,
            )
        } else {
            (
                parameters.iter().map(|p| p.contract.clone()).collect(),
                schemas
                    .witness(output.get(), &signature["output"], regions.len(), false)
                    .map_err(|error| format!("host result of {symbol}: {error}"))?,
            )
        };
        let actual = serde_json::json!([contracts, result.contract]);
        if signatures.get(symbol) != Some(&actual) {
            return Err(format!(
                "host schema disagrees with authorized capability: {symbol}"
            ));
        }
        resolved.push(ResolvedCapability {
            declaration: declaration.def_id,
            symbol: symbol.into(),
            target_module: module.into(),
            target_export: export.into(),
            parameters,
            result,
            readonly_regions: regions.len(),
        });
    }
    if static_text.is_some() && resolved.len() != imports.len() {
        return Err("static-text import inventory differs from source".into());
    }
    resolved.sort_by(|a, b| a.symbol.cmp(&b.symbol));
    Ok(resolved)
}
