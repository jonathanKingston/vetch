//! Validate the callable part of an authorized host signature. The source
//! cast, actual callback body, runtime identity and reentrancy are checked
//! separately before admitting any call through the shared backend.
use super::{Result, SchemaWitness, Schemas, empty_arguments, l};
use serde_json::{Value, json};
use std::collections::BTreeSet;

fn state_record(
    schemas: &Schemas<'_>,
    source: &l::Source,
    state_root: Option<&str>,
) -> Result<l::Id> {
    let name = state_root.ok_or("host callback requires an authorized state export")?;
    let mut declarations = source.translated.fun_decls.iter().flatten().filter(|decl| {
        decl.item_meta.is_local
            && !decl.item_meta.is_extern
            && decl.item_meta.attr_info.public
            && decl.src == "Normal"
            && decl.item_meta.name.last().and_then(l::PathPart::ident) == Some(name)
    });
    let (Some(root), None) = (declarations.next(), declarations.next()) else {
        return Err("host callback state export must resolve uniquely".into());
    };
    let reasons = "host callback state export must return a closed local record";
    let signature: l::Signature =
        serde_json::from_value(root.signature.clone()).map_err(|_| reasons)?;
    if signature.is_unsafe != false
        || signature.abi != "Rust"
        || signature.is_variadic
        || root.generics.values().any(|args| !args.is_empty())
    {
        return Err("host callback state export must have a safe closed Rust signature".into());
    }
    let l::Type::Adt(state) = signature.output.get() else {
        return Err(reasons.into());
    };
    let record = schemas.types.get(&state.id).ok_or(reasons)?;
    if state.builtin.is_some()
        || !empty_arguments(state)
        || !record.item_meta.is_local
        || record.item_meta.is_extern
        || record.src != "Normal"
        || record.generics.values().any(|args| !args.is_empty())
        || record.kind.as_object().is_none_or(|kind| kind.len() != 1)
        || !record.kind["Struct"].is_array()
    {
        return Err(reasons.into());
    }
    Ok(state.id)
}

pub(super) fn witness(
    schemas: &Schemas<'_>,
    source: &l::Source,
    state_root: Option<&str>,
    binder: &l::FnPtrBinder,
    raw: &Value,
) -> Result<SchemaWitness> {
    let signature = &binder.skip_binder;
    if signature.is_unsafe
        || signature.abi != "Rust"
        || signature.is_variadic
        || raw.as_object().is_none_or(|binder| binder.len() != 3)
        || raw["skip_binder"]
            .as_object()
            .is_none_or(|sig| sig.len() != 5)
        || raw["regions"]
            != json!([{
                "index":0,"name":null,"variance":"Covariant","mutability":"Unknown","late_bound":false
            }])
        || raw["outlives"] != json!([])
    {
        return Err(
            "host callback requires a safe Rust function with one bound state region".into(),
        );
    }
    let [receiver, arguments @ ..] = signature.inputs.as_slice() else {
        return Err("host callback requires a state receiver".into());
    };
    let l::Type::Ref(region, inner, l::Mutability::Mut) = receiver.get() else {
        return Err("host callback requires a mutable state receiver".into());
    };
    let state = state_record(schemas, source, state_root)?;
    if *region != json!({"Var":{"Bound":[0,0]}})
        || !matches!(inner.get(), l::Type::Adt(adt)
            if adt.id == state && adt.builtin.is_none() && empty_arguments(adt))
    {
        return Err("host callback receiver differs from its bound state record".into());
    }
    let mut ids = BTreeSet::from([state]);
    let mut active = BTreeSet::new();
    if schemas.contract(signature.output.get(), &mut active, &mut ids, 7)? != "unit" {
        return Err("host callback must return unit".into());
    }
    let mut parts = vec!["&mut state".to_string()];
    for argument in arguments {
        // A callback may receive an owned `Result`, such as a fetch callback's
        // `Result<String, DomError>`, with the same `result(ok,err)` schema as
        // a host result.
        let result = match argument.get() {
            l::Type::Adt(adt) => {
                let decl = schemas
                    .types
                    .get(&adt.id)
                    .ok_or("unknown host nominal type")?;
                l::result_schema::payloads(decl, adt)?.map(|sides| (adt.id, sides))
            }
            _ => None,
        };
        parts.push(if let Some((id, [ok, err])) = result {
            ids.insert(id);
            format!(
                "result({},{})",
                schemas.contract(ok.get(), &mut active, &mut ids, 6)?,
                schemas.contract(err.get(), &mut active, &mut ids, 6)?
            )
        } else {
            schemas.contract(argument.get(), &mut active, &mut ids, 7)?
        });
    }
    Ok(SchemaWitness {
        contract: format!("fn({})", parts.join(",")),
        nominal_types: ids,
        borrowed: false,
    })
}
