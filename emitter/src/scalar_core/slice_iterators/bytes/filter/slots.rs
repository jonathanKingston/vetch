//! Join the Iterator trait slots to Iter's inherited filter and
//! Filter's overridden count, including the higher-ranked callback bound.
use super::*;

impl Plan<'_> {
    pub(super) fn filter_slot(
        &self,
        f: &l::Declaration,
        c: &Chain,
        owner: &l::TraitDeclaration,
    ) -> Option<()> {
        let t = &self.source.translated;
        let j = id(&f.src["TraitDefault"]["item_id"])?;
        let slot = &owner.details.get("methods")?[j];
        let trait_ref = reference(c.iterator, &[&variable(0), &variable(2)]);
        let required =
            self.bound_predicate(self.callable, &variable(1), &bound(0, 0), &variable(2));
        let mut params = empty();
        params["types"] = json!([
            type_param(0, "Self", "Unknown"),
            type_param(1, "P", "Invariant"),
            type_param(2, "Clause0_Item", "Invariant")
        ]);
        params["trait_clauses"] = json!([
            clause(0, "TraitSelf", &trait_ref, false),
            clause(1, "WhereClauseOnFn", &required, true)
        ]);
        authority::parameters(json!(f.generics), params)?;
        if f.src != json!({"TraitDefault":{"trait_ref":trait_ref,"item_id":j}})
            || f.signature
                != signature(
                    &[&variable(0), &variable(1)],
                    &filtered(c.filter, &variable(0), &variable(1)),
                )
        {
            return None;
        }
        let iterator = iter(self.iter, &free(0), &variable(0));
        let item = shared(&free(0), &variable(0));
        let binding = reference(c.iterator, &[&iterator, &item]);
        let imp = implementation(t, c.slice_impl, &binding)?;
        impl_parameters(imp, generics(false, false, false))?;
        let [a, b, k, block] = imp["item_meta"]["name"].as_array()?.as_slice() else {
            return None;
        };
        if *a != json!({"Ident":["core",0]})
            || *b != json!({"Ident":["slice",0]})
            || *k != json!({"Ident":["iter",0]})
            || block["Impl"]["Trait"]["impl_trait"]["Untagged"]["skip_binder"]
                != reference(
                    c.iterator,
                    &[
                        &iter(self.iter, &bound(0, 0), &variable_at(0, 0)),
                        &shared(&bound(0, 0), &variable_at(0, 0)),
                    ],
                )
        {
            return None;
        }
        let target = &imp["methods"][j];
        for (entry, subject, element, is_default) in [
            (slot, variable(0), variable(1), true),
            (target, iterator, item, false),
        ] {
            let requirement =
                self.bound_predicate(self.callable, &variable_at(1, 0), &bound(0, 0), &element);
            let mut params = empty();
            params["types"] = json!([type_param(0, "P", "Invariant")]);
            params["trait_clauses"] = json!([clause(0, "WhereClauseOnFn", &requirement, true)]);
            authority::parameters(entry["params"].clone(), params)?;
            let receiver = if is_default {
                json!("SelfId")
            } else {
                json!({"TraitImpl":{"id":c.slice_impl,"generics":bindings(&variable(0),&free(0),None)}})
            };
            let base = witness(receiver, &reference(c.iterator, &[&subject, &element]));
            let predicate = predicate_witness(
                json!({"Clause":[{"Bound":[1,0]},{"regions":[bound(0,0)]}]}),
                &requirement,
            );
            let args = arguments(
                &[&subject, &variable_at(0, 0), &element],
                &[&base, &predicate],
            );
            let dispatch = json!({"id":f.def_id,"generics":args});
            let method = if is_default {
                let sig = signature(
                    &[&subject, &variable_at(0, 0)],
                    &filtered(c.filter, &subject, &variable_at(0, 0)),
                );
                let raw = &entry["skip_binder"]["item_meta"];
                let meta: l::ItemMeta = serde_json::from_value(raw.clone()).ok()?;
                foreign(&meta, self.consumer.path(), None, Some("iter_filter"))?;
                json!({"name":"filter","item_meta":raw,"signature":sig,"default":dispatch})
            } else {
                dispatch
            };
            if entry["kind"] != json!({"TraitMethod":[c.iterator,j]})
                || entry["skip_binder"] != method
            {
                return None;
            }
        }
        Some(())
    }

    pub(super) fn count_slot(
        &self,
        call: &Value,
        c: &Chain,
        owner: &l::TraitDeclaration,
    ) -> Option<()> {
        let t = &self.source.translated;
        let (f, path) = function(t, call, "core::iter::adapters::filter::impl::count", None)?;
        nominals::function(self.source, f.def_id).ok()?;
        let source = &f.src["TraitImpl"];
        let n = id(&source["impl_ref"]["id"])?;
        let j = id(&source["item_id"])?;
        let subject = filtered(c.filter, &variable(0), &variable(1));
        let trait_ref = reference(c.iterator, &[&subject, &variable(2)]);
        let imp = implementation(t, n, &trait_ref)?;
        let params = |v: fn(usize) -> Value| {
            let mut params = empty();
            let binding = reference(c.iterator, &[&v(0), &v(2)]);
            let predicate = self.bound_predicate(self.callable, &v(1), &bound(0, 0), &v(2));
            params["types"] = json!([
                type_param(0, "I", "Unknown"),
                type_param(1, "P", "Unknown"),
                type_param(2, "Clause0_Item", "Invariant")
            ]);
            params["trait_clauses"] = json!([
                clause(0, "WhereClauseOnImpl", &binding, false),
                clause(1, "WhereClauseOnImpl", &predicate, true)
            ]);
            params
        };
        authority::parameters(json!(f.generics), params(variable))?;
        authority::parameters(imp["generics"].clone(), params(variable))?;
        let (_, prefix) = path.as_array()?.split_last()?;
        let block = &prefix.last()?["Impl"]["Trait"]["impl_trait"]["Untagged"];
        authority::parameters(block["params"].clone(), params(|i| variable_at(1, i)))?;
        let bound_ty = filtered(c.filter, &variable_at(0, 0), &variable_at(0, 1));
        if prefix != imp["item_meta"]["name"].as_array()?.as_slice()
            || block["skip_binder"] != reference(c.iterator, &[&bound_ty, &variable_at(0, 2)])
        {
            return None;
        }
        let base = witness(
            json!({"Clause":[{"Free":0},{"regions":[]}]}),
            &reference(c.iterator, &[&variable(0), &variable(2)]),
        );
        let predicate = predicate_witness(
            json!({"Clause":[{"Free":1},{"regions":[bound(0,0)]}]}),
            &self.bound_predicate(self.callable, &variable(1), &bound(0, 0), &variable(2)),
        );
        let args = arguments(
            &[&variable(0), &variable(1), &variable(2)],
            &[&base, &predicate],
        );
        if f.src
            != json!({"TraitImpl":{"impl_ref":{"id":n,"generics":args},"trait_ref":trait_ref,"item_id":j,"reuses_default":false}})
            || f.signature != signature(&[&subject], &usize_type())
        {
            return None;
        }
        let slot = &owner.details.get("methods")?[j];
        let target = &imp["methods"][j];
        let meta: l::ItemMeta =
            serde_json::from_value(slot["skip_binder"]["item_meta"].clone()).ok()?;
        foreign(
            &meta,
            "core::iter::traits::iterator::Iterator::count",
            None,
            None,
        )?;
        let destruct = id(&slot["params"]["trait_clauses"][0]["trait_"]["skip_binder"]["id"])?;
        authority::language_trait(t, destruct, "core::marker::Destruct", "Destruct")?;
        for (entry, receiver, item) in [
            (slot, variable(0), variable(1)),
            (target, subject, variable(2)),
        ] {
            let mut params = empty();
            params["trait_clauses"] = json!([
                clause(
                    0,
                    "WhereClauseOnFn",
                    &reference(destruct, &[&receiver]),
                    false
                ),
                clause(1, "WhereClauseOnFn", &reference(destruct, &[&item]), false)
            ]);
            authority::parameters(entry["params"].clone(), params)?;
            if entry["kind"] != json!({"TraitMethod":[c.iterator,j]}) {
                return None;
            }
        }
        (slot["skip_binder"]["name"] == "count"
            && slot["skip_binder"]["signature"] == signature(&[&variable(0)], &usize_type())
            && target["skip_binder"] == json!({"id":f.def_id,"generics":args}))
        .then_some(())
    }
}
