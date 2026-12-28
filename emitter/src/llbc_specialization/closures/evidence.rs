//! Join a closure's state declaration to its one concrete RustCall body.
//! The signature on an impl alone is not evidence of a compiler closure.
use super::*;

pub(super) struct Closure {
    // Only the closed text validator sets this. Scalar expansion still
    // accepts the same scalar payloads, captures and methods.
    pub text_payload: Option<Value>,
    pub method: usize,
    pub mutable: bool,
    pub by_ref: bool,
    pub impl_id: usize,
    pub trait_id: usize,
    pub fields: Vec<Value>,
    pub tuple: Value,
    pub result: Value,
    pub borrowed: bool,
    pub lifetimes: usize,
}

fn plain_args(args: &Value, regions: Vec<Value>) -> Value {
    let mut generics = empty_generics();
    generics["types"] = args.clone();
    generics["regions"] = Value::Array(regions);
    generics
}

pub(super) fn tuple(t: &Value, ty: &Value, allow_ref: bool) -> Result<Vec<Value>> {
    checked_tuple(t, ty, allow_ref, None)
}

fn checked_tuple(
    t: &Value,
    ty: &Value,
    allow_ref: bool,
    text: Option<Text<'_>>,
) -> Result<Vec<Value>> {
    let adt = &ty["Untagged"]["Adt"];
    let id = index(&adt["id"])?;
    let fields = array(&adt["generics"]["types"])?;
    let def = &t["type_decls"][id];
    let args = plain_args(&json!(fields), vec![]);
    if def["src"] != json!({"Builtin":"Tuple"})
        || def["item_meta"]["is_local"] != false
        || ty != &json!({"Untagged":{"Adt":{"id":id,"builtin":"Tuple","generics":args}}})
        || fields.len() > MAX_FIELDS
        || !match text {
            Some(t) => fields.is_empty() || matches!(fields, [arg] if arg == t.string),
            None => {
                fields.iter().all(scalar)
                    || allow_ref && fields.len() == 1 && shared(&fields[0]).is_some_and(scalar)
            }
        }
    {
        return Err("closure requires a builtin tuple of scalars".into());
    }
    Ok(fields.to_vec())
}

pub(super) fn check(t: &Value, id: usize, owner: &Value) -> Result<Closure> {
    check_in(t, id, owner, None)
}

#[derive(Clone, Copy)]
pub(super) struct Text<'a> {
    pub string: &'a Value,
    pub view: &'a Value,
}

impl Text<'_> {
    fn capture(self, ty: &Value, arity: usize) -> bool {
        let loan =
            |i, inner: &Value| json!({"Untagged":{"Ref":[{"Var":{"Free":i}},inner,"Shared"]}});
        *ty == loan(arity, &loan(arity + 1, self.view))
    }
}

pub(super) fn check_in(
    t: &Value,
    id: usize,
    owner: &Value,
    text: Option<Text<'_>>,
) -> Result<Closure> {
    let state = &t["type_decls"][id];
    let info = &state["src"]["Closure"]["info"];
    let method = index(&info["closure_body"]["id"])?;
    let body = &t["fun_decls"][method];
    let (kind, call, binding) = match info["kind"].as_str() {
        Some("Fn") => ("Fn", "call", "fn_impl"),
        Some("FnMut") => ("FnMut", "call_mut", "fn_mut_impl"),
        Some("FnOnce") => ("FnOnce", "call_once", "fn_once_impl"),
        _ => return Err("unknown closure receiver".into()),
    };
    let borrowed = kind != "FnOnce";
    let mutable = kind == "FnMut";
    let src = &body["src"]["TraitImpl"];
    let impl_id = index(&src["impl_ref"]["id"])?;
    let imp = &t["trait_impls"][impl_id];
    let trait_id = index(&src["trait_ref"]["id"])?;
    let interface = &t["trait_decls"][trait_id];
    for decl in [state, body, imp] {
        checked_item(decl)?;
        if generic(decl) || decl["item_meta"]["attr_info"]["public"] != false {
            return Err("closure requires a private monomorphic implementation".into());
        }
    }
    let Some((marker, parent)) = array(&state["item_meta"]["name"])?.split_last() else {
        return Err("missing closure owner".into());
    };
    let Some((method_name, impl_name)) = array(&body["item_meta"]["name"])?.split_last() else {
        return Err("missing closure method path".into());
    };
    let Some((item, scope)) = impl_name.split_last() else {
        return Err("missing closure implementation path".into());
    };
    if marker["Builtin"][0] != "Closure"
        || !marker["Builtin"][1].is_u64()
        || parent != array(&owner["item_meta"]["name"])?
        || scope != parent
        || method_name != &json!({"Ident":[call,0]})
        || impl_name != array(&imp["item_meta"]["name"])?
        || item["Impl"]["Trait"]["impl_id"] != impl_id
        || item["Impl"]["Trait"]["is_negative"] != false
        || imp["src"] != "Builtin"
        || imp["is_negative"] != false
        || imp["is_unsafe"] != false
        || imp["impl_trait"] != src["trait_ref"]
        || src["item_id"] != 0
        || src["reuses_default"] != false
        || array(&imp["methods"])?.len() != 1
        || imp["methods"][0]["skip_binder"]["id"] != method
        || imp["methods"][0]["kind"] != json!({"TraitMethod":[trait_id,0]})
        || interface["item_meta"]["is_local"] != false
        || interface["item_meta"]["is_extern"] != false
        || interface["item_meta"]["lang_item"] != kind
        || interface["item_meta"]["name"]
            != json!([
                {"Ident":["core",0]},{"Ident":["ops",0]},{"Ident":["function",0]},{"Ident":[kind,0]}
            ])
        || interface["methods"][0]["skip_binder"]["name"] != call
        || state["ptr_metadata"] != "None"
    {
        return Err("inconsistent closure implementation identity".into());
    }
    let lifetimes = array(&state["generics"]["regions"])?.len();
    let fields = array(&state["kind"]["Struct"])?;
    let arity = if text.is_some() {
        array(&owner["signature"]["inputs"])?.len()
    } else {
        0
    };
    if text.is_some() {
        if borrowed
            || fields.len() > 1
            || lifetimes != arity + fields.len() * 2
            || state["def_id"] != id
            || body["def_id"] != method
            || imp["def_id"] != impl_id
            || interface["def_id"] != trait_id
            || state["generics"] != body["generics"]
        {
            return Err("expected a closed FnOnce text environment".into());
        }
    } else if fields.len() > MAX_FIELDS || lifetimes > fields.len() {
        return Err("unsupported closure capture arity".into());
    }
    let mut captures = vec![];
    for (i, field) in fields.iter().enumerate() {
        let ty = &field["ty"];
        let borrowed = shared(ty).is_some_and(|s| {
            scalar(s)
                && index(&ty["Untagged"]["Ref"][0]["Var"]["Free"]).is_ok_and(|j| j < lifetimes)
        });
        let writable = mutable
            && ty["Untagged"]["Ref"][2] == "Mut"
            && index(&ty["Untagged"]["Ref"][0]["Var"]["Free"]).is_ok_and(|j| j < lifetimes)
            && mutable::plain(t, &ty["Untagged"]["Ref"][1]);
        if field["name"] != format!("_{i}")
            || field["is_positional"] != true
            || !match text {
                Some(t) => t.capture(ty, arity),
                None => scalar(ty) || borrowed || writable,
            }
        {
            return Err("closure captures must be scalars or shared scalar references".into());
        }
        captures.push(ty.clone());
    }
    let mut regions: Vec<_> = (0..lifetimes).map(|i| json!({"Var":{"Free":i}})).collect();
    let args = plain_args(&json!([]), regions.clone());
    let state_ty = json!({"Untagged":{"Adt":{"id":id,"builtin":null,"generics":args}}});
    let receiver = if borrowed {
        regions.push(json!("Erased"));
        json!({"Untagged":{"Ref":[{"Var":{"Free":lifetimes}},state_ty,if mutable {"Mut"}else{"Shared"}]}})
    } else {
        state_ty.clone()
    };
    let signature = &body["signature"];
    let bundle = &signature["inputs"][1];
    let mut parameters = checked_tuple(t, bundle, !borrowed, text)?;
    let by_ref = parameters.first().and_then(shared).is_some();
    let mut impl_params = state["generics"].clone();
    let mut declared = src["impl_ref"].clone();
    let mut impl_args = args.clone();
    let mut lifebinders = vec![];
    if by_ref {
        let bound = json!({"Var":{"Bound":[0,0]}});
        let free = json!({"Var":{"Free":lifetimes}});
        if parameters[0]["Untagged"]["Ref"][0] != free {
            return Err("invalid shared closure argument lifetime".into());
        }
        parameters[0]["Untagged"]["Ref"][0] = bound.clone();
        lifebinders.push(json!({"index":0,"name":null,"variance":"Covariant","mutability":"Unknown","late_bound":false}));
        let mut extra = lifebinders[0].clone();
        extra["index"] = json!(lifetimes);
        extra["late_bound"] = json!(true);
        impl_params["regions"]
            .as_array_mut()
            .ok_or("missing closure regions")?
            .push(extra);
        regions.push(json!("Erased"));
        impl_args["regions"]
            .as_array_mut()
            .ok_or("missing implementation regions")?
            .push(free);
        declared["generics"] = args;
        declared["generics"]["regions"]
            .as_array_mut()
            .ok_or("missing implementation regions")?
            .push(bound);
    }
    if imp["generics"] != impl_params
        || info[binding] != json!({"regions":lifebinders,"outlives":[],"skip_binder":declared})
    {
        return Err("inconsistent closure region evidence".into());
    }
    let result = &signature["output"];
    let trait_args = plain_args(&json!([state_ty, bundle, result]), vec![]);
    let valid_result = if let Some(t) = text {
        result == t.string || *result == json!({"Untagged":{"Scalar":"Bool"}})
    } else if mutable {
        scalar(result) || tuple(t, result, false).is_ok_and(|v| v.is_empty())
    } else {
        scalar(result) || option::payload(t, result).is_some()
    };
    if !valid_result
        || signature
            != &json!({"is_unsafe":false,"abi":"RustCall","is_variadic":false,
            "inputs":[receiver,bundle],"output":result})
        || info["signature"]
            != json!({"regions":lifebinders,"outlives":[],"skip_binder":{
            "is_unsafe":false,"abi":"Rust","is_variadic":false,"inputs":parameters,"output":result}})
        || src["impl_ref"]["generics"] != impl_args
        || src["trait_ref"]["generics"] != trait_args
        || array(&body["generics"]["regions"])?.len() != regions.len()
        || info["closure_body"]["generics"] != plain_args(&json!([]), regions)
    {
        return Err("inconsistent closure call signature".into());
    }
    Ok(Closure {
        text_payload: text.map(|t| t.string.clone()),
        method,
        mutable,
        impl_id,
        trait_id,
        by_ref,
        fields: captures,
        tuple: bundle.clone(),
        result: result.clone(),
        borrowed,
        lifetimes,
    })
}
