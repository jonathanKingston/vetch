//! Authenticate the two trait implementations that are specific to borrowed
//! inputs. The slice iterator and adapter evidence is shared with arrays.
use super::*;
use evidence::{
    arguments, checked_trait, function, implementation, reference, signature, variable,
};

fn id(v: &Value) -> Option<usize> {
    usize::try_from(v.as_u64()?).ok()
}

fn parameters(vector: bool, bound: bool) -> Value {
    let name = vector.then_some("'a");
    let mut params = nominals::binders(false);
    params["regions"] = json!([{"index":0,"name":name,"variance":"Unknown","mutability":"Unknown","late_bound":false}]);
    let mut types = vec![];
    let mut bounds = vec![];
    for (i, label) in ["T", "A"]
        .into_iter()
        .take(if vector { 2 } else { 1 })
        .enumerate()
    {
        types.push(json!({"index":i,"name":label,"variance":"Unknown"}));
        let (arg, r) = if bound {
            (
                json!({"Untagged":{"TypeVar":{"Bound":[1,i]}}}),
                json!({"Var":{"Bound":[1,0]}}),
            )
        } else {
            (variable(i), json!({"Var":{"Free":0}}))
        };
        bounds.push(json!({"regions":[],"outlives":[],"skip_binder":[{"Lub":arg},r]}));
    }
    params["types"] = Value::Array(types);
    params["outlives"] = Value::Array(bounds);
    params
}

fn owner<'a>(
    t: &'a l::Translated,
    impl_id: usize,
    generic: &Value,
    bound: &Value,
    vector: bool,
) -> Option<&'a Value> {
    let decl = implementation(t, impl_id, generic)?;
    let (krate, module) = if vector {
        ("alloc", "vec")
    } else {
        ("core", "marker")
    };
    let path = json!([{"Ident":[krate,0]},{"Ident":[module,0]},{"Impl":{"Trait":{"impl_id":impl_id,"impl_trait":{"Untagged":{
        "params":parameters(vector,true),"skip_binder":bound,"kind":"TraitImplBlock"
    }},"is_negative":false}}}]);
    (decl["item_meta"]["name"] == path && decl["generics"] == parameters(vector, false))
        .then_some(decl)
}

fn args(r: Value, types: &[&Value]) -> Value {
    let mut args = arguments(types, &[]);
    args["regions"] = json!([r]);
    args
}

/// Copy on &T requires a shared reference implementation, independently
/// of whether T itself implements Copy.
pub(super) fn shared_copy(t: &l::Translated, row: &Value, ty: &Value, at: usize) -> Option<Value> {
    let proof = &row["Assign"][1]["Use"][0]["Copy"][1]["Untagged"];
    let impl_id = id(&proof["kind"]["TraitImpl"]["id"])?;
    let trait_id = id(&proof["trait_decl_ref"]["id"])?;
    checked_trait(t, trait_id, "core::marker::Copy", Some("Copy"), "Copy")?;
    let binding = |var: Value| {
        reference(
            trait_id,
            &[&loan(
                &json!({"Untagged":{"TypeVar":var}}),
                json!({"Var":var}),
                "Shared",
            )],
        )
    };
    let decl = owner(
        t,
        impl_id,
        &binding(json!({"Free":0})),
        &binding(json!({"Bound":[0,0]})),
        false,
    )?;
    (decl["methods"] == json!([])).then(|| {
        json!({"Untagged":{
            "kind":{"TraitImpl":{"id":impl_id,"generics":args(region(at+1),&[ty])}},
            "trait_decl_ref":reference(trait_id,&[&shared(ty,at)])
        }})
    })
}

pub(super) fn iterator(lookup: usize, r: Value, ty: &Value) -> Value {
    let mut it = evidence::nominal(lookup, ty);
    it["Untagged"]["Adt"]["generics"]["regions"] = json!([r]);
    it
}

/// &Vec<T> enters the ordinary slice iterator only through the concrete
/// IntoIterator implementation with the canonical global allocator.
pub(super) fn vector_into(
    types: &Intrinsics,
    t: &l::Translated,
    iter: usize,
    ptr: &Value,
) -> Option<()> {
    let (f, path) = function(t, ptr, "alloc::vec::impl::into_iter", None)?;
    let impl_id = id(&f.src["TraitImpl"]["impl_ref"]["id"])?;
    let trait_id = id(&f.src["TraitImpl"]["trait_ref"]["id"])?;
    let trait_decl = checked_trait(
        t,
        trait_id,
        "core::iter::traits::collect::IntoIterator",
        None,
        "IntoIterator",
    )?;
    let vec_id = types.vector?;
    let binding = |var: Value| {
        let r = json!({"Var":var});
        let ty = json!({"Untagged":{"TypeVar":var}});
        let receiver = loan(&vector(vec_id, ty.clone()), r.clone(), "Shared");
        let item = loan(&ty, r.clone(), "Shared");
        reference(trait_id, &[&receiver, &item, &iterator(iter, r, &ty)])
    };
    let generic = binding(json!({"Free":0}));
    let implementation = owner(t, impl_id, &generic, &binding(json!({"Bound":[0,0]})), true)?;
    let slot = &trait_decl.details.get("methods")?[0];
    let method = json!({"TraitMethod":[trait_id,0]});
    let roles = &generic["generics"]["types"];
    let substitutions = args(json!({"Var":{"Free":0}}), &[&variable(0), &variable(1)]);
    let allocator = json!({"Untagged":{"Adt":{"id":types.global_allocator?,"generics":arguments(&[],&[]),"builtin":null}}});
    (path.as_array()?.split_last()?.1==implementation["item_meta"]["name"].as_array()?.as_slice()
        && slot["kind"]==method
        && slot["skip_binder"]["name"]=="into_iter"
        && slot["skip_binder"]["signature"]==signature(&[&variable(0)],&variable(2))
        && implementation["methods"]==json!([{"params":nominals::binders(false),"skip_binder":{"id":f.def_id,"generics":substitutions},"kind":method}])
        && f.src==json!({"TraitImpl":{"impl_ref":{"id":impl_id,"generics":substitutions},"trait_ref":generic,"item_id":0,"reuses_default":false}})
        && json!(f.generics)==parameters(true,false)
        && f.signature==signature(&[&roles[0]],&roles[2])
        && ptr["generics"]==args(region(20),&[&word(),&allocator])
    ).then_some(())
}
