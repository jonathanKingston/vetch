//! The LLBC operand carries a built-in Copy proof with a Clone parent. Both
//! must name the same function pointer, including its bound state region.
use super::{Result, Value, json, l};

use crate::llbc_generated_clone::{arguments, pointer as pointer_clone, standard_trait};

pub(super) fn checked_use(
    source: &l::Source,
    input: l::Id,
    pointer: &Value,
    operand: &Value,
    bound: u64,
) -> Result<Value> {
    let bad = "invalid callback Clone instantiation";
    let instance = &operand["Use"][0]["Copy"][1]["Untagged"]["kind"]["BuiltinOrAuto"]["parent_trait_refs"]
        [0]["skip_binder"]["Untagged"]["kind"]["TraitImpl"];
    let id = super::types::id(&instance["id"])?;
    let region = &instance["generics"]["regions"][0];
    let mut entries = source
        .translated
        .trait_impls
        .as_ref()
        .ok_or(bad)?
        .iter()
        .filter(|e| e["def_id"] == id);
    let (Some(entry), None) = (entries.next(), entries.next()) else {
        return Err(bad.into());
    };
    let signature = &pointer["Untagged"]["FnPtr"]["skip_binder"];
    let inputs = signature["inputs"].as_array().ok_or(bad)?;
    if inputs.len() != pointer_clone(source, entry)? || !super::types::body_region(region, bound) {
        return Err(bad.into());
    }
    let mut types = inputs.clone();
    types[0] = inputs[0]["Untagged"]["Ref"][1].clone();
    types.push(signature["output"].clone());
    let reference = |id, kind| {
        json!({"Untagged":{"kind":kind,
        "trait_decl_ref":{"id":id,"generics":arguments(json!([]),json!([pointer]))}}})
    };
    let clone = reference(
        entry["impl_trait"]["id"].clone(),
        json!({"TraitImpl":{"id":id,
        "generics":arguments(json!([region]),json!(types))}}),
    );
    let copy = reference(
        json!(standard_trait(source, "marker", "Copy")?),
        json!({"BuiltinOrAuto":{
        "builtin_data":"Copy","parent_trait_refs":[{"regions":[],"outlives":[],"skip_binder":clone}],
        "types":[],"vtable":null}}),
    );
    Ok(json!({"Use":[{"Copy":[{"kind":{"Local":input},"ty":pointer},copy]},"Yes"]}))
}
