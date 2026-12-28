//! Common declaration and implementation evidence for inherited Iterator methods.
use super::*;

pub(super) fn params(types: &[(&str, &str)], origin: &str, clauses: &[&Value]) -> Value {
    let mut p = empty();
    p["types"] = Value::Array(
        types
            .iter()
            .enumerate()
            .map(|(i, (name, variance))| type_param(i, name, variance))
            .collect(),
    );
    let clause = |(index, base): (usize, &&Value)| {
        json!({"clause_id":index,"origin":origin,"trait_":{
            "regions":[],"outlives":[],"skip_binder":base
        }})
    };
    p["trait_clauses"] = Value::Array(clauses.iter().enumerate().map(clause).collect());
    p
}
pub(super) fn bound_clause(base: &Value) -> Value {
    witness(json!({"Clause":[{"Bound":[1,0]},{"regions":[]}]}), base)
}
pub(super) fn slot_meta(entry: &Value, path: &str, diagnostic: Option<&str>) -> Option<()> {
    let meta: l::ItemMeta =
        serde_json::from_value(entry["skip_binder"]["item_meta"].clone()).ok()?;
    foreign(&meta, path, None, diagnostic).map(|_| ())
}

pub(super) fn slice_binding(
    t: &l::Translated,
    iter_id: usize,
    iterator: usize,
    slice_impl: usize,
) -> Option<(&Value, Value, Value)> {
    // Iter<'a, T>: Iterator<Item = &'a T>
    let base = iter(iter_id, &free(0), &variable(0));
    let element = shared(&free(0), &variable(0));
    let slice = implementation(t, slice_impl, &reference(iterator, &[&base, &element]))?;
    impl_parameters(slice, generics(false, false, false))?;
    let [a, b, k, block] = slice["item_meta"]["name"].as_array()?.as_slice() else {
        return None;
    };
    if *a != json!({"Ident":["core",0]})
        || *b != json!({"Ident":["slice",0]})
        || *k != json!({"Ident":["iter",0]})
        || block["Impl"]["Trait"]["impl_trait"]["Untagged"]["skip_binder"]
            != reference(
                iterator,
                &[
                    &iter(iter_id, &bound(0, 0), &variable_at(0, 0)),
                    &shared(&bound(0, 0), &variable_at(0, 0)),
                ],
            )
    {
        return None;
    }

    Some((slice, base, element))
}
