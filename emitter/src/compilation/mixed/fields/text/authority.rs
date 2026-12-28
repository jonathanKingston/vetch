use super::*;

impl Lower<'_, '_> {
    pub(super) fn deref_declaration(&self, d: &l::Declaration) -> Result<()> {
        let t = &self.source.translated;
        let info = &d.src["TraitImpl"];
        let id = index(&info["trait_ref"]["id"])?;
        let imp = index(&info["impl_ref"]["id"])?;
        let decl = t.trait_decls.get(id).and_then(Option::as_ref).ok_or(CALL)?;
        let implementation = t
            .trait_impls
            .as_ref()
            .and_then(|entries| entries.get(imp))
            .ok_or(CALL)?;
        let mut generics = args(json!([]));
        generics["types"] = json!([self.field, self.view]);
        let reference = json!({"id":id,"generics":generics});
        let mut parameters = binders(1);
        parameters["regions"][0]["variance"] = json!("Invariant");
        let path = json!({"Impl":{"Trait":{"impl_id":imp,"is_negative":false,
            "impl_trait":{"Untagged":{"params":binders(0),"skip_binder":reference,"kind":"TraitImplBlock"}}}}});
        let region = json!({"Var":{"Free":0}});
        let from = loan(self.field, region.clone(), "Shared");
        let to = loan(self.view, region, "Shared");
        if decl.item_meta.is_local
            || decl.item_meta.is_extern
            || decl.item_meta.lang_item.as_deref() != Some("Deref")
            || decl.item_meta.diagnostic_item != "Deref"
            || decl
                .item_meta
                .name
                .iter()
                .map(l::PathPart::ident)
                .ne(["core", "ops", "deref", "Deref"].map(Some))
            || decl.details.get("is_unsafe") != Some(&Value::Bool(false))
            || !matches!(&d.item_meta.name[2],l::PathPart::Other(value) if *value==path)
            || implementation["item_meta"]["name"]
                != json!([{"Ident":["alloc",0]},{"Ident":["string",0]},path])
            || implementation["item_meta"]["is_local"] != false
            || implementation["item_meta"]["is_extern"] != false
            || implementation["src"] != "Normal"
            || implementation["is_negative"] != false
            || implementation["is_unsafe"] != false
            || implementation["generics"] != binders(0)
            || implementation["impl_trait"] != reference
            || implementation["methods"]
                != json!([{"params":parameters,"skip_binder":{"id":d.def_id,"generics":args(json!([{"Var":{"Bound":[0,0]}}]))},"kind":{"TraitMethod":[id,0]}}])
            || d.src
                != json!({"TraitImpl":{"impl_ref":{"id":imp,"generics":args(json!([]))},"trait_ref":reference,"item_id":0,"reuses_default":false}})
            || json!(d.generics) != parameters
            || d.signature != nominals::signature(&[&from], &to)
        {
            return Err(CALL.into());
        }
        Ok(())
    }
}
