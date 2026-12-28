use super::*;

impl<C> Target<C> {
    fn reverse_searcher(&self, source: &l::Source) -> Result<(l::Id, l::Id)> {
        let reverse =
            unique(
                source.translated.trait_decls.iter().flatten().filter(|t| {
                    named(&t.item_meta, &["core", "str", "pattern", "ReverseSearcher"])
                }),
            )?;
        let mut scope = params(json!("'a"));
        scope["types"] = json!([{"index":0,"name":"Self","variance":"Unknown"}]);
        let details = json!(reverse.details);
        let mut searcher = adt(self.searcher, None);
        searcher["Untagged"]["Adt"]["generics"]["regions"] = json!([free(0), free(1)]);
        let selected =
            json!({"id":reverse.def_id,"generics":arguments(json!([free(0)]),json!([searcher]))});
        let implementations = source.translated.trait_impls.as_deref().ok_or(DECL)?;
        let entry = unique(
            implementations
                .iter()
                .filter(|x| x["impl_trait"] == selected),
        )?;
        let id = usize::try_from(entry["def_id"].as_u64().ok_or(DECL)?).map_err(|_| DECL)?;
        let mut binders = params(json!("'a"));
        binders["regions"].as_array_mut().unwrap().push(json!({"index":1,"name":"'b","variance":"Unknown","mutability":"Unknown","late_bound":false}));
        if details["src"] != "Normal"
            || details["is_auto"] != false
            || details["is_unsafe"] != true
            || details["generics"] != scope
            || reverse.item_meta.opacity != "Foreign"
            || entry["src"] != "Normal"
            || entry["is_unsafe"] != true
            || entry["is_negative"] != false
            || entry["item_meta"]["is_local"] != false
            || entry["item_meta"]["is_extern"] != false
            || entry["item_meta"]["opacity"] != "Foreign"
            || entry["generics"] != binders
            || implementations.iter().filter(|m| m["def_id"] == id).count() != 1
            || source
                .translated
                .trait_decls
                .iter()
                .flatten()
                .filter(|t| t.def_id == reverse.def_id)
                .count()
                != 1
        {
            return Err(DECL.into());
        }
        Ok((reverse.def_id, id))
    }

    pub(super) fn check_declaration(
        &mut self,
        source: &l::Source,
        d: &l::Declaration,
        owned: Option<l::Id>,
        unit: Option<l::Id>,
    ) -> Result<()> {
        let view = adt(self.string, Some("Str"));
        let input = shared(&free(0), &view);
        let generic = tag(json!({"TypeVar":{"Free":0}}));
        let string = owned.map(|id| adt(id, None));
        if d.item_meta.is_local
            || d.item_meta.is_extern
            || d.item_meta.opacity != "Foreign"
            || d.item_meta.lang_item.is_some()
            || d.body != "Opaque"
            || d.item_meta
                .name
                .iter()
                .any(|p| matches!(p,l::PathPart::Ident{ident:(_,index)} if *index!=0))
        {
            return Err(DECL.into());
        }
        if self.method == Method::Add {
            return super::check_add(source, d, string.as_ref().ok_or(DECL)?, &view);
        }
        let base = if self.method == Method::New {
            string.as_ref().ok_or(DECL)?
        } else {
            &view
        };
        let inherent = json!({"Impl":{"Ty":{"params":parameters(json!([])),"skip_binder":base,"kind":"InherentImplBlock"}}});
        if !matches!(d.item_meta.name.get(2),Some(l::PathPart::Other(block)) if *block==inherent)
            || d.src != json!({"InherentImpl":{"self_ty":base}})
        {
            return Err(DECL.into());
        }
        let mut scope = late();
        let (inputs, output) = if self.method == Method::New {
            scope = parameters(json!([]));
            if d.item_meta.diagnostic_item != "string_new" {
                return Err(DECL.into());
            }
            (json!([]), string.ok_or(DECL)?)
        } else {
            let diagnostic = match self.method {
                Method::Search(core_ir::TextSearch::StartsWith) => json!("str_starts_with"),
                Method::Search(core_ir::TextSearch::EndsWith) => json!("str_ends_with"),
                _ => Value::Null,
            };
            if d.item_meta.diagnostic_item != diagnostic {
                return Err(DECL.into());
            }
            let clauses = d.generics.get("trait_clauses").ok_or(DECL)?;
            let clause = clauses.first().ok_or(DECL)?;
            scope["types"] = json!([{"index":0,"name":"P","variance":"Contravariant"}]);
            scope["trait_clauses"] = json!([{"clause_id":0,"span":clause["span"],"origin":"WhereClauseOnFn",
                "trait_":{"regions":[],"outlives":[],"skip_binder":reference(self.pattern,&generic)}}]);
            if self.method == Method::Replace {
                scope["regions"]=Value::Array([0,1].map(|index|json!({"index":index,"name":null,"variance":"Covariant","mutability":"Unknown","late_bound":true})).into());
                (
                    json!([input, generic, shared(&free(1), &view)]),
                    string.ok_or(DECL)?,
                )
            } else {
                if matches!(
                    self.method,
                    Method::Suffix | Method::Search(core_ir::TextSearch::EndsWith)
                ) {
                    let (reverse, id) = self.reverse_searcher(source)?;
                    self.reverse = Some((reverse, id));
                    let assoc = tag(
                        json!({"TraitType":[tag(json!({"kind":{"Clause":[{"Free":0},{"regions":[]}]},"trait_decl_ref":reference(self.pattern,&generic)})),0,arguments(json!([bound(0)]),json!([]))]}),
                    );
                    scope["trait_clauses"].as_array_mut().unwrap().push(json!({"clause_id":1,"span":clauses.get(1).ok_or(DECL)?["span"],"origin":"WhereClauseOnFn",
                        "trait_":{"regions":params(json!("'a"))["regions"],"outlives":[],"skip_binder":{"id":reverse,"generics":arguments(json!([bound(0)]),json!([assoc]))}}}));
                }
                let result = if matches!(self.method, Method::Search(_)) {
                    scope["regions"][0]["variance"] = json!("Covariant");
                    tag(json!({"Scalar":"Bool"}))
                } else {
                    let mut result = adt(l::option_schema::identify(source)?.ok_or(DECL)?, None);
                    let payload = if self.method == Method::Split {
                        let mut tuple = adt(unit.ok_or(DECL)?, Some("Tuple"));
                        tuple["Untagged"]["Adt"]["generics"]["types"] = json!([input, input]);
                        tuple
                    } else {
                        input.clone()
                    };
                    result["Untagged"]["Adt"]["generics"]["types"] = json!([payload]);
                    result
                };
                (json!([input, generic]), result)
            }
        };
        if json!(d.generics) != scope
            || d.signature
                != json!({"is_unsafe":false,"abi":"Rust","is_variadic":false,"inputs":inputs,"output":output})
        {
            return Err(DECL.into());
        }
        Ok(())
    }

    pub(super) fn check_args(&self, reference_: &l::FunctionRef, limit: u64) -> Result<()> {
        let args = &reference_.generics;
        let regions = args.get("regions").ok_or(CALL)?;
        let count = match self.method {
            Method::New => 0,
            Method::Replace => 2,
            _ => 1,
        };
        if regions.len() != count || !regions.iter().all(|r| wire_views::body_region(r, limit)) {
            return Err(CALL.into());
        }
        let mut expected = arguments(json!(regions), json!([]));
        if !matches!(self.method, Method::Add | Method::New) {
            let actual = json!(args);
            let region = &actual["types"][0]["Untagged"]["Ref"][0];
            if !wire_views::body_region(region, limit) {
                return Err(CALL.into());
            }
            let ty = shared(region, &adt(self.string, Some("Str")));
            expected["types"] = json!([ty]);
            let mut refs = vec![json!({"regions":[],"outlives":[],"skip_binder":tag(json!({
                "kind":{"TraitImpl":{"id":self.implementation,"generics":arguments(json!([region]),json!([]))}},
                "trait_decl_ref":reference(self.pattern,&ty)
            }))})];
            if let Some((reverse, id)) = self.reverse {
                let args = &actual["trait_refs"][1]["skip_binder"]["Untagged"]["kind"]["TraitImpl"]
                    ["generics"]["regions"];
                let Some([a, b]) = args.as_array().map(Vec::as_slice) else {
                    return Err(CALL.into());
                };
                if !wire_views::body_region(a, limit) || !wire_views::body_region(b, limit) {
                    return Err(CALL.into());
                }
                let mut searcher = adt(self.searcher, None);
                searcher["Untagged"]["Adt"]["generics"]["regions"] = json!([bound(0), b]);
                refs.push(json!({"regions":params(json!("'a"))["regions"],"outlives":[],"skip_binder":tag(json!({
                    "kind":{"TraitImpl":{"id":id,"generics":arguments(json!([a,b]),json!([]))}},
                    "trait_decl_ref":{"id":reverse,"generics":arguments(json!([bound(0)]),json!([searcher]))}
                }))}));
            }
            expected["trait_refs"] = json!(refs);
        }
        if json!(args) != expected {
            return Err(CALL.into());
        }
        Ok(())
    }
}

pub(crate) fn check_add(
    source: &l::Source,
    d: &l::Declaration,
    string: &Value,
    view: &Value,
) -> Result<()> {
    let add = unique(
        source
            .translated
            .trait_decls
            .iter()
            .flatten()
            .filter(|t| named(&t.item_meta, &["core", "ops", "arith", "Add"])),
    )?;
    let trait_ref = |r| json!({"id":add.def_id,"generics":arguments(json!([]),json!([string,shared(&r,view),string]))});
    let target = trait_ref(free(0));
    let implementations = source.translated.trait_impls.as_deref().ok_or(DECL)?;
    let entry = unique(implementations.iter().filter(|x| x["impl_trait"] == target))?;
    let id = entry["def_id"].as_u64().ok_or(DECL)?;
    let scope = params(Value::Null);
    let path = json!({"Impl":{"Trait":{"impl_id":id,"is_negative":false,"impl_trait":tag(json!({
        "params":scope,"skip_binder":trait_ref(bound(0)),"kind":"TraitImplBlock"}))}}});
    if add.item_meta.lang_item.as_deref() != Some("Add")
        || add.details.get("is_unsafe") != Some(&json!(false))
        || source
            .translated
            .trait_decls
            .iter()
            .flatten()
            .filter(|t| t.def_id == add.def_id)
            .count()
            != 1
        || implementations.iter().filter(|x| x["def_id"] == id).count() != 1
        || entry["src"] != "Normal"
        || entry["is_negative"] != false
        || entry["is_unsafe"] != false
        || entry["item_meta"]["is_local"] != false
        || entry["item_meta"]["is_extern"] != false
        || entry["generics"] != scope
        || json!(d.generics) != scope
        || entry["methods"]
            != json!([{"params":parameters(json!([])),"skip_binder":{"id":d.def_id,"generics":arguments(json!([free(0)]),json!([]))},"kind":{"TraitMethod":[add.def_id,0]}}])
        || !matches!(d.item_meta.name.get(2),Some(l::PathPart::Other(block)) if *block==path)
        || d.src
            != json!({"TraitImpl":{"impl_ref":{"id":id,"generics":arguments(json!([free(0)]),json!([]))},"trait_ref":target,"item_id":0,"reuses_default":false}})
        || d.signature
            != json!({"is_unsafe":false,"abi":"Rust","is_variadic":false,"inputs":[string,shared(&free(0),view)],"output":string})
    {
        return Err(DECL.into());
    }
    Ok(())
}
