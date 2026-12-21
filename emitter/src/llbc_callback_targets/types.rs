//! Charon puts different regions on a function item, its type, the function
//! pointer, the target declaration and body locals. Check each representation.
use super::{Id, Result, Value, json, l};

pub(super) fn id(value: &Value) -> Result<Id> {
    value
        .as_u64()
        .and_then(|n| n.try_into().ok())
        .ok_or_else(|| "invalid callback identity".into())
}

pub(super) fn arguments(regions: &[Value]) -> Value {
    json!({"regions":regions,"types":[],"const_generics":[],"trait_refs":[]})
}

pub(super) fn body_region(value: &Value, bound: u64) -> bool {
    value.as_object().is_some_and(|o| o.len() == 1)
        && value["Body"].as_u64().is_some_and(|i| i < bound)
}

pub(super) fn params(count: usize) -> Value {
    let regions: Vec<_> = (0..count).map(|i| json!({
        "index":i,"name":null,"variance":"Covariant","mutability":"Unknown","late_bound":true
    })).collect();
    json!({"regions":regions,"types":[],"const_generics":[],"trait_clauses":[],
        "outlives":[],"trait_type_constraints":[]})
}

pub(super) fn check_target(decl: &l::Declaration, pointer: &Value) -> Result<()> {
    let frame = Frame::new(decl)?;
    if super::flow::mentions(&decl.body, &Default::default(), None) {
        return Err("nested function pointers in callback bodies are unsupported".into());
    }
    let mut expected = pointer["Untagged"]["FnPtr"]["skip_binder"].clone();
    // The host witness has already checked the exact Bound(0,0) binder.
    let receiver = expected
        .pointer_mut("/inputs/0/Untagged/Ref/0")
        .ok_or("missing bound callback receiver")?;
    *receiver = json!({"Var":{"Free":0}});
    if decl.signature != expected || frame.regions != 1 {
        return Err("named callback target differs from its checked pointer signature".into());
    }
    Ok(())
}

/// A direct reference parameter has one late-bound region, instantiated by
/// an in-scope Body region. Other types (including FnPtr) must agree exactly.
pub(super) fn matches_input(input: &Value, actual: &Value, region: usize, bound: u64) -> bool {
    let Some(reference) = input["Untagged"]["Ref"].as_array() else {
        return input == actual;
    };
    let [free, inner, kind] = reference.as_slice() else {
        return false;
    };
    let body = &actual["Untagged"]["Ref"][0];
    *free == json!({"Var":{"Free":region}})
        && body_region(body, bound)
        && *actual == json!({"Untagged":{"Ref":[body,inner,kind]}})
}

pub(super) struct Frame<'a> {
    pub decl: &'a l::Declaration,
    pub inputs: &'a [Value],
    pub locals: &'a [Value],
    pub statements: &'a [Value],
    pub bound: u64,
    pub regions: usize,
}

impl<'a> Frame<'a> {
    pub fn new(decl: &'a l::Declaration) -> Result<Self> {
        let meta = &decl.item_meta;
        let sig = &decl.signature;
        if !meta.is_local
            || meta.is_extern
            || meta.opacity != "Transparent"
            || decl.src != "Normal"
            || meta.name.is_empty()
            || meta.name.iter().any(|part| {
                !matches!(part, l::PathPart::Ident { ident:(name, disambiguator) }
                if !name.is_empty() && *disambiguator == 0)
            })
            || sig["is_unsafe"] != false
            || sig["is_variadic"] != false
            || sig["abi"] != "Rust"
            || sig.as_object().is_none_or(|s| s.len() != 5)
        {
            return Err("callback path requires safe local named Rust functions".into());
        }
        // Keep raw JSON for the binders, Copy proof and generic arguments
        // ignored by the legacy typed decoder.
        let _: l::Signature =
            serde_json::from_value(sig.clone()).map_err(|_| "invalid callback signature")?;
        let _: l::Body =
            serde_json::from_value(decl.body.clone()).map_err(|_| "invalid callback body")?;
        let body = &decl.body["Structured"];
        let invalid = "callback signature and structured body disagree";
        let inputs = sig["inputs"].as_array().ok_or(invalid)?;
        let locals = body["locals"]["locals"].as_array().ok_or(invalid)?;
        let statements = body["body"]["statements"].as_array().ok_or(invalid)?;
        let bound = body["bound_body_regions"].as_u64().ok_or(invalid)?;
        if statements.is_empty()
            || body["locals"]["arg_count"] != inputs.len()
            || locals.len() <= inputs.len()
            || locals[0]["ty"] != sig["output"]
            || locals
                .iter()
                .enumerate()
                .any(|(i, local)| local["index"] != i)
        {
            return Err(invalid.into());
        }
        let mut regions = 0;
        for (input, local) in inputs.iter().zip(&locals[1..]) {
            if !matches_input(input, &local["ty"], regions, bound) {
                return Err(invalid.into());
            }
            regions += usize::from(input["Untagged"].get("Ref").is_some());
        }
        if json!(decl.generics) != params(regions) {
            return Err("callback path requires only the declared late-bound regions".into());
        }
        Ok(Self {
            decl,
            inputs,
            locals,
            statements,
            bound,
            regions,
        })
    }

    pub fn ty(&self, local: Id) -> Result<&'a Value> {
        self.locals
            .get(local)
            .map(|entry| &entry["ty"])
            .ok_or_else(|| "unknown callback local".into())
    }

    pub fn named_item(&self, assignment: usize, pointer: &Value) -> Result<Id> {
        let value = &self.statements[assignment]["kind"]["Assign"][1];
        let item = &value["UnaryOp"][1]["Const"]["Untagged"]["kind"]["FnDef"];
        let target = id(&item["kind"]["Fun"])?;
        let region = &item["generics"]["regions"][0];
        let bound = json!({"Var":{"Bound":[0,0]}});
        let reference = |r| json!({"kind":{"Fun":target},"generics":arguments(&[r])});
        let expected = json!({"UnaryOp":[{"Cast":"FnDefToFnPtr"},{"Const":{"Untagged":{
            "kind":{"FnDef":reference(region.clone())},
            "ty":{"Untagged":{"FnDef":{
                "regions":pointer["Untagged"]["FnPtr"]["regions"],
                "outlives":[], "skip_binder":reference(bound)
            }}}
        }}}]});
        if !body_region(region, self.bound) || *value != expected {
            return Err("invalid callback FnDef constant, bound identity or reification".into());
        }
        Ok(target)
    }
}
