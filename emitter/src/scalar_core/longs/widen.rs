//! Recognize standard unsigned widening. Check the trait method and selected
//! implementation slot for both u64 arithmetic and private byte table indices.
use super::super::{
    RecordContext, Result, cleanup_free_call,
    ranges::evidence::{
        arguments, checked_trait, foreign, function, implementation, reference, signature, variable,
    },
    ty,
};
use super::{LONG, c, l};
use serde_json::json;

const BAD: &str = "invalid standard unsigned widening conversion";

pub(crate) fn byte_to_size(t: &l::Translated, id: l::Id) -> Option<()> {
    validate(t, id, "U8", "Usize")
}

fn validate(t: &l::Translated, id: l::Id, width: &str, result: &str) -> Option<()> {
    let (decl, path) = function(
        t,
        &json!({"kind":{"Fun":id}}),
        "core::convert::num::impl::from",
        None,
    )?;
    let site = &decl.src["TraitImpl"];
    let owner_id = usize::try_from(site["trait_ref"]["id"].as_u64()?).ok()?;
    let impl_id = usize::try_from(site["impl_ref"]["id"].as_u64()?).ok()?;
    let owner = checked_trait(t, owner_id, "core::convert::From", Some("From"), "From")?;
    let details = &owner.details;
    let [entry] = details.get("methods")?.as_array()?.as_slice() else {
        return None;
    };
    let slot = json!({"TraitMethod":[owner_id,0]});
    let method = &entry["skip_binder"];
    let meta = serde_json::from_value(method["item_meta"].clone()).ok()?;
    foreign(
        &meta,
        "core::convert::From::from",
        Some("FromFn"),
        Some("from_fn"),
    )?;
    let empty = json!({"regions":[], "types":[], "const_generics":[], "trait_clauses":[],
        "outlives":[], "trait_type_constraints":[]});
    let mut params = empty.clone();
    params["types"] = json!([
        {"index":0, "name":"Self", "variance":"Unknown"},
        {"index":1, "name":"T", "variance":"Unknown"}
    ]);
    (details.get("src")? == "Normal"
        && details.get("is_unsafe")? == false
        && details.get("is_auto")? == false
        && details.get("impl_restriction")? == "Unrestricted"
        && details.get("implied_clauses")? == &json!([])
        && details.get("consts")? == &json!([])
        && details.get("types")? == &json!([])
        && details.get("generics")? == &params
        && entry["kind"] == slot
        && entry["params"] == empty
        && method["name"] == "from"
        && method.get("default")?.is_null()
        && method["signature"] == signature(&[&variable(1)], &variable(0)))
    .then_some(())?;

    let uint = |w: &str| json!({"Untagged":{"Scalar":{"Integer":{"Unsigned":w}}}});
    let (src, dst) = (uint(width), uint(result));
    let binding = reference(owner_id, &[&dst, &src]);
    let imp = implementation(t, impl_id, &binding)?;
    let binder = json!({"Impl":{"Trait":{"impl_id":impl_id,"is_negative":false,
        "impl_trait":{"Untagged":{"kind":"TraitImplBlock","params":empty,"skip_binder":binding}}
    }}});
    (path[3] == binder
        && path.as_array()?.split_last()?.1 == imp["item_meta"]["name"].as_array()?.as_slice()
        && imp["generics"] == empty
        && imp["implied_trait_refs"] == json!([])
        && imp["consts"] == json!([])
        && imp["types"] == json!([])
        && imp["methods"] == json!([{"kind":slot,"params":empty,"skip_binder":reference(id,&[])}])
        && decl.src
            == json!({"TraitImpl":{"impl_ref":reference(impl_id,&[]),"trait_ref":binding,
            "item_id":0,"reuses_default":false}})
        && json!(decl.generics) == empty
        && decl.signature == signature(&[&src], &dst))
    .then_some(())
}

impl RecordContext<'_> {
    pub(crate) fn widening_from(&self, call: &l::CallStatement) -> Result<Option<c::Type>> {
        let Some(t) = self.word_source else {
            return Ok(None);
        };
        let l::Function::Regular(target) = &call.call.func;
        let l::FunctionKind::Fun(id) = target.kind;
        let Some(d) = t.fun_decls.get(id).and_then(Option::as_ref) else {
            return Ok(None);
        };
        let [root, convert, num, _, name] = d.item_meta.name.as_slice() else {
            return Ok(None);
        };
        if self.shared_profile.is_none()
            || root.ident() != Some("core")
            || convert.ident() != Some("convert")
            || num.ident() != Some("num")
            || name.ident() != Some("from")
            || ty(call.dest.ty.get()).ok() != Some(LONG)
        {
            return Ok(None);
        }
        let [arg] = call.call.args.as_slice() else {
            return Err(BAD.into());
        };
        let input = ty(arg.ty())?;
        let width = match input {
            c::Type::UInt(c::UInt::U8) => "U8",
            c::Type::UInt(c::UInt::U32) => "U32",
            _ => return Err(BAD.into()),
        };
        if call.call.safety != "Inherit" || json!(target.generics) != arguments(&[], &[]) {
            return Err(BAD.into());
        }
        validate(t, id, width, "U64").ok_or(BAD)?;
        cleanup_free_call(call)?;
        Ok(Some(input))
    }
}
