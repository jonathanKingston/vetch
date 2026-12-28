//! Rust's cold-path hint only affects code layout. Keep the control flow
//! around it and yield a real unit value at the original destination.
use super::{
    RecordContext, Result, cleanup_free_call,
    dispatch_prefix::nominals::{binders, unit},
    l,
    ranges::evidence::{arguments, foreign, indexed, signature},
};
use serde_json::json;

const BAD: &str = "invalid core::hint::cold_path evidence";

impl RecordContext<'_> {
    pub(crate) fn cold_path(&self, call: &l::CallStatement) -> Result<bool> {
        let (Some(source), Some(_)) = (self.pattern_source, self.shared_profile) else {
            return Ok(false);
        };
        let t = &source.translated;
        let l::Function::Regular(target) = &call.call.func;
        let l::FunctionKind::Fun(id) = target.kind;
        let Some(f) = t.fun_decls.get(id).and_then(Option::as_ref) else {
            return Ok(false);
        };
        let meta = &f.item_meta;
        if meta.is_local
            || !matches!(meta.name.as_slice(), [root, module, name]
            if root.ident() == Some("core") && module.ident() == Some("hint")
                && name.ident() == Some("cold_path"))
        {
            return Ok(false);
        }
        let path = foreign(meta, "core::hint::cold_path", None, None).ok_or(BAD)?;
        indexed(t, json!({"Fun":id}), &path).ok_or(BAD)?;
        let l::Type::Adt(dest) = call.dest.ty.get() else {
            return Err(BAD.into());
        };
        let args = arguments(&[], &[]);
        let result = json!({"Untagged":{"Adt":{"id":dest.id,"generics":args,"builtin":"Tuple"}}});
        let tuple = json!({"Builtin":[{"Tuple":0},0]});
        indexed(t, json!({"Type":dest.id}), &json!([tuple])).ok_or(BAD)?;
        unit(source, &result).map_err(|_| BAD)?;
        let decl = t
            .type_decls
            .get(dest.id)
            .and_then(Option::as_ref)
            .ok_or(BAD)?;
        if f.def_id != id
            || f.body != "Opaque"
            || f.src != "Normal"
            || meta.has_errors != Some(false)
            || json!(f.generics) != binders(false)
            || f.signature != signature(&[], &result)
            || call.call.safety != "Inherit"
            || !call.call.args.is_empty()
            || json!(target.generics) != args
            || !matches!(call.dest.kind, l::PlaceKind::Local(_))
            || dest.builtin.as_deref() != Some("Tuple")
            || json!(dest.generics) != args
            || decl.def_id != dest.id
            || decl.item_meta.has_errors != Some(false)
            || !matches!(decl.item_meta.name.as_slice(), [l::PathPart::Other(item)] if item == &tuple)
            || decl.ptr_metadata != "None"
        {
            return Err(BAD.into());
        }
        cleanup_free_call(call)?;
        Ok(true)
    }
}
