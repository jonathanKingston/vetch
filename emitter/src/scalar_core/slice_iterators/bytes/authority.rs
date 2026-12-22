//! Check the real standard fold slot and concrete type substitutions, not a
//! method spelling or an inferred type based on the final cast.
use super::*;
mod reverse;

pub(super) fn language_trait<'a>(
    t: &'a l::Translated,
    n: usize,
    path: &str,
    name: &str,
) -> Option<&'a l::TraitDeclaration> {
    let d = t.trait_decls.get(n)?.as_ref()?;
    let path = foreign(&d.item_meta, path, Some(name), None)?;
    indexed(t, json!({"TraitDecl":n}), &path)?;
    (d.def_id == n
        && d.details.get("src")? == "Normal"
        && d.details.get("is_auto")? == false
        && d.details.get("is_unsafe")? == false
        && t.trait_decls
            .iter()
            .flatten()
            .filter(|v| v.def_id == n)
            .count()
            == 1)
        .then_some(d)
}

pub(super) fn position_option(source: &l::Source) -> Option<usize> {
    let n = l::option_schema::identify(source).ok()??;
    let t = &source.translated;
    let declaration = t.type_decls.get(n)?.as_ref()?;
    let path = foreign(
        &declaration.item_meta,
        "core::option::Option",
        Some("Option"),
        Some("Option"),
    )?;
    indexed(t, json!({"Type":n}), &path)?;
    (declaration.def_id == n).then_some(n)
}

fn clause(n: usize, referent: &Value) -> Value {
    json!({"clause_id":n,"origin":"WhereClauseOnFn","trait_":{"regions":[],"outlives":[],"skip_binder":referent}})
}

pub(super) fn parameters(mut actual: Value, expected: Value) -> Option<()> {
    for c in actual["trait_clauses"].as_array_mut()? {
        c.as_object_mut()?.remove("span");
    }
    (actual == expected).then_some(())
}

impl Plan<'_> {
    fn callable(&self, f: &Value, acc: &Value, item: &Value) -> Value {
        reference(self.callable, &[f, &tuple(self.tuple, &[acc, item]), acc])
    }
    fn slot(
        &self,
        target: &Value,
        receiver: &Value,
        item: &Value,
        required: bool,
    ) -> Option<Value> {
        let clauses = &target["params"]["trait_clauses"];
        let destruct = id(&clauses[0]["trait_"]["skip_binder"]["id"])?;
        language_trait(
            &self.source.translated,
            destruct,
            "core::marker::Destruct",
            "Destruct",
        )?;
        let f = variable_at(1, 1);
        let callable = self.callable(&f, &variable_at(1, 0), item);
        let mut params = empty();
        let (b_variance, f_variance) = if required {
            ("Invariant", "Contravariant")
        } else {
            ("Contravariant", "Unknown")
        };
        params["types"] = json!([{"index":0,"name":"B","variance":b_variance},
            {"index":1,"name":"F","variance":f_variance}]);
        params["trait_clauses"] = json!([
            clause(0, &reference(destruct, &[receiver])),
            clause(1, &callable),
            clause(2, &reference(destruct, &[&f]))
        ]);
        parameters(target["params"].clone(), params)?;
        Some(witness(
            json!({"Clause":[{"Bound":[1,1]},{"regions":[]}]}),
            &callable,
        ))
    }
    pub(super) fn dispatch(&self, call: &Value) -> Option<()> {
        let t = &self.source.translated;
        let (f, path) = function(t, call, self.consumer.path(), None)?;
        nominals::function(self.source, f.def_id).ok()?;
        let source = &f.src["TraitImpl"];
        let trait_id = id(&source["trait_ref"]["id"])?;
        let impl_id = id(&source["impl_ref"]["id"])?;
        let index = id(&source["item_id"])?;
        let owner = checked_trait(
            t,
            trait_id,
            "core::iter::traits::iterator::Iterator",
            Some("Iterator"),
            "Iterator",
        )?;
        let template = |r: &Value, elem: &Value| {
            reference(trait_id, &[&iter(self.iter, r, elem), &shared(r, elem)])
        };
        let binding = template(&free(0), &variable(0));
        let d = implementation(t, impl_id, &binding)?;
        impl_parameters(d, generics(false, false, false))?;
        let (_, prefix) = path.as_array()?.split_last()?;
        let types = &binding["generics"]["types"];
        let slot = json!({"TraitMethod":[trait_id,index]});
        let required = &owner.details.get("methods")?[index];
        let target = &d["methods"][index];
        let backwards = if self.consumer.reverse() {
            Some(reverse::Bounds::resolve(self, call, trait_id, impl_id)?)
        } else {
            None
        };
        let subst = if matches!(self.consumer, Consumer::Fold(_)) {
            self.fold_method(f, required, target, types)?
        } else {
            self.short_method(f, owner, required, target, types, backwards.as_ref())?
        };
        if prefix != d["item_meta"]["name"].as_array()?.as_slice()
            || prefix.last()?["Impl"]["Trait"]["impl_trait"]["Untagged"]["skip_binder"]
                != template(&bound(0, 0), &variable_at(0, 0))
            || required["kind"] != slot
            || required["skip_binder"]["name"] != self.consumer.name()
            || target["kind"] != slot
            || target["skip_binder"] != json!({"id":f.def_id,"generics":subst})
            || f.src
                != json!({"TraitImpl":{"impl_ref":{"id":impl_id,"generics":bindings(&variable(0),&free(0),None)},
                "trait_ref":binding,"item_id":index,"reuses_default":false}})
        {
            return None;
        }

        // rposition's two extra supertrait items are erased. Its tuple's
        // region still comes from the callback but need not be Iter's region.
        let regions =
            self.consumer.callback(&call["generics"])?["Untagged"]["Adt"]["generics"]["regions"]
                .as_array()?;
        let method_regions = call["generics"]["regions"].as_array()?;
        let fold = matches!(self.consumer, Consumer::Fold(_));
        if regions.len() != self.region_count()
            || method_regions.len() != if fold { 1 } else { 2 }
            || (backwards.is_none() && method_regions[0] != regions[1])
            || regions.iter().chain(method_regions).any(|r| {
                r.as_object()
                    .is_none_or(|m| m.len() != 1 || id(&r["Body"]).is_none())
            })
        {
            return None;
        }
        let mut types = vec![byte()];
        if fold {
            types.push(self.consumer.result());
        }
        types.push(closure(self.env, regions));
        let proof = witness(
            json!({"TraitImpl":{"id":self.implementation,"generics":lifetimes(regions)}}),
            &self.method(self.callable, regions),
        );
        let mut refs = vec![proof];
        if let Some(bindings) = backwards {
            bindings.instantiate(self.iter, &method_regions[0], &mut types, &mut refs);
        }
        let mut args = arguments(
            &types.iter().collect::<Vec<_>>(),
            &refs.iter().collect::<Vec<_>>(),
        );
        args["regions"] = json!(method_regions);
        (*call == json!({"kind":{"Fun":f.def_id},"generics":args})).then_some(())
    }

    fn fold_method(
        &self,
        f: &l::Declaration,
        required: &Value,
        target: &Value,
        types: &Value,
    ) -> Option<Value> {
        self.slot(required, &variable(0), &variable(1), true)?;
        let proof = self.slot(target, &types[0], &types[1], false)?;
        let b = variable_at(0, 0);
        let function_type = variable_at(0, 1);
        let mut subst = arguments(&[&variable(0), &b, &function_type], &[&proof]);
        subst["regions"] = json!([free(0)]);
        let mut params = generics(false, false, false);
        params["types"].as_array_mut()?.extend([
            json!({"index":1,"name":"B","variance":"Invariant"}),
            json!({"index":2,"name":"F","variance":"Contravariant"}),
        ]);
        params["trait_clauses"] = json!([clause(
            0,
            &self.callable(&variable(2), &variable(1), &types[1])
        )]);
        parameters(json!(f.generics), params)?;
        (required["skip_binder"]["signature"] == signature(&[&variable(0), &b, &function_type], &b)
            && f.signature == signature(&[&types[0], &variable(1), &variable(2)], &variable(1)))
        .then_some(subst)
    }

    fn short_method(
        &self,
        f: &l::Declaration,
        iterator: &l::TraitDeclaration,
        required: &Value,
        target: &Value,
        types: &Value,
        backwards: Option<&reverse::Bounds>,
    ) -> Option<Value> {
        let parameter = if matches!(self.consumer, Consumer::Position { .. }) {
            let meta = serde_json::from_value(required["skip_binder"]["item_meta"].clone()).ok()?;
            foreign(
                &meta,
                if backwards.is_some() {
                    "core::iter::traits::iterator::Iterator::rposition"
                } else {
                    "core::iter::traits::iterator::Iterator::position"
                },
                None,
                None,
            )?;
            let mut params = empty();
            params["types"] = json!([
                {"index":0,"name":"Self","variance":"Unknown"},
                {"index":1,"name":"Self_Item","variance":"Invariant"}
            ]);
            if iterator.details.get("src")? != "Normal"
                || iterator.details.get("is_auto")? != false
                || iterator.details.get("is_unsafe")? != false
                || iterator.details.get("implied_clauses")? != &json!([])
                || iterator.details.get("generics")? != &params
            {
                return None;
            }
            if let Some(bindings) = backwards {
                return bindings.substitutions(self, f, required, target, &types[0]);
            }
            "P"
        } else {
            "F"
        };
        let callable = |operation: &Value, item: &Value| {
            reference(
                self.callable,
                &[operation, &tuple(self.tuple, &[item]), &boolean()],
            )
        };
        let slot = |decl: &Value, item: &Value, is_trait: bool| {
            let mut params = empty();
            params["regions"] = json!([lifetime(0, "Covariant", true)]);
            params["types"] = json!([{"index":0,"name":parameter,"variance":if is_trait{"Contravariant"}else{"Unknown"}}]);
            if is_trait {
                params["outlives"] = json!([{"regions":[],"outlives":[],"skip_binder":[{"Lub":variable(0)},bound(1,0)]}]);
            }
            let method = callable(&variable_at(1, 0), item);
            params["trait_clauses"] = json!([clause(0, &method)]);
            if self.consumer == Consumer::All {
                let destruct =
                    id(&decl["params"]["trait_clauses"][1]["trait_"]["skip_binder"]["id"])?;
                language_trait(
                    &self.source.translated,
                    destruct,
                    "core::marker::Destruct",
                    "Destruct",
                )?;
                params["trait_clauses"]
                    .as_array_mut()?
                    .push(clause(1, &reference(destruct, &[&variable_at(1, 0)])));
            }
            parameters(decl["params"].clone(), params)?;
            Some(witness(
                json!({"Clause":[{"Bound":[1,0]},{"regions":[]}]}),
                &method,
            ))
        };
        slot(required, &variable(1), true)?;
        let proof = slot(target, &types[1], false)?;
        let mut subst = arguments(&[&variable(0), &variable_at(0, 0)], &[&proof]);
        subst["regions"] = json!([free(0), bound(0, 0)]);
        let mut params = generics(false, false, true);
        params["types"]
            .as_array_mut()?
            .push(json!({"index":1,"name":parameter,"variance":"Contravariant"}));
        params["trait_clauses"] = json!([clause(0, &callable(&variable(1), &types[1]))]);
        parameters(json!(f.generics), params)?;
        let sig = |r: &Value, receiver: &Value, op: &Value| {
            signature(
                &[&borrow(r, receiver, "Mut"), op],
                &self.consumer.short_output(),
            )
        };
        (required["skip_binder"]["signature"]
            == sig(&bound(0, 0), &variable(0), &variable_at(0, 0))
            && f.signature == sig(&free(1), &types[0], &variable(1)))
        .then_some(subst)
    }
}
