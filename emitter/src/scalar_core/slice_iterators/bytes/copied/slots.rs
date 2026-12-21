//! Resolve Iterator::copied and the inherited any/all default methods.
//! Check both the trait slots and their substitutions on concrete impls.
use super::*;

fn outlives(ty: &Value, region: &Value) -> Value {
    json!([{"regions":[],"outlives":[],"skip_binder":[{"Lub":ty},region]}])
}

impl Chain {
    fn requirements(&self, i: &Value, t: &Value, r: &Value) -> [Value; 2] {
        [
            reference(self.iterator, &[i, &shared(r, t)]),
            reference(self.copy, &[t]),
        ]
    }

    fn copied_impl<'a>(&self, t: &'a l::Translated) -> Option<(&'a Value, Value)> {
        let receiver = nominal(self.adapter, &variable(0));
        let binding = reference(self.iterator, &[&receiver, &variable(1)]);
        let imp = implementation(t, self.copied_impl, &binding)?;
        let expected = |i: Value, ty: Value, r: Value| {
            let [iter, copy] = self.requirements(&i, &ty, &r);
            let mut params = params(
                &[("I", "Unknown"), ("T", "Unknown")],
                "WhereClauseOnImpl",
                &[&iter, &copy],
            );
            params["regions"] = json!([lifetime(0, "Unknown", false)]);
            params["outlives"] = outlives(&ty, &r);
            params
        };
        authority::parameters(
            imp["generics"].clone(),
            expected(variable(0), variable(1), free(0)),
        )?;
        let [a, b, k, m, block] = imp["item_meta"]["name"].as_array()?.as_slice() else {
            return None;
        };
        let binder = &block["Impl"]["Trait"]["impl_trait"]["Untagged"];
        authority::parameters(
            binder["params"].clone(),
            expected(variable_at(1, 0), variable_at(1, 1), bound(1, 0)),
        )?;
        if *a != json!({"Ident":["core",0]})
            || *b != json!({"Ident":["iter",0]})
            || *k != json!({"Ident":["adapters",0]})
            || *m != json!({"Ident":["copied",0]})
            || binder["skip_binder"]
                != reference(
                    self.iterator,
                    &[
                        &nominal(self.adapter, &variable_at(0, 0)),
                        &variable_at(0, 1),
                    ],
                )
        {
            return None;
        }
        let [iter, copy] = self.requirements(&variable(0), &variable(1), &free(0));
        let clause =
            |n: usize, ty: &Value| witness(json!({"Clause":[{"Free":n},{"regions":[]}]}), ty);
        let generics = args(
            &free(0),
            &[&variable(0), &variable(1)],
            &[&clause(0, &iter), &clause(1, &copy)],
        );
        Some((imp, applied(self.copied_impl, generics)))
    }

    pub(super) fn slots(
        &self,
        plan: &Plan<'_>,
        owner: &l::TraitDeclaration,
        first: &l::Declaration,
        last: &l::Declaration,
    ) -> Option<()> {
        let t = &plan.source.translated;
        let (slice, base, element) =
            defaults::slice_binding(t, plan.iter, self.iterator, self.slice_impl)?;
        let (copied, dispatch) = self.copied_impl(t)?;
        for (f, imp, subject, item, kind, start) in [
            (
                first,
                slice,
                base,
                element,
                applied(self.slice_impl, bindings(&variable(0), &free(0), None)),
                true,
            ),
            (
                last,
                copied,
                nominal(self.adapter, &variable(0)),
                variable(1),
                dispatch,
                false,
            ),
        ] {
            let (name, path, diagnostic) = if start {
                ("copied", COPIED, Some("iter_copied"))
            } else if self.destruct.is_some() {
                ("all", ALL, Some("iter_all"))
            } else {
                ("any", ANY, Some("iter_any"))
            };
            let n = f.def_id;
            let path_value = foreign(&f.item_meta, path, None, diagnostic)?;
            indexed(t, json!({"Fun":n}), &path_value)?;
            let j = id(&f.src["TraitDefault"]["item_id"])?;
            let sig = |r: &Value, receiver: &Value, callback: &Value| {
                if start {
                    signature(&[receiver], &nominal(self.adapter, receiver))
                } else {
                    signature(&[&borrow(r, receiver, "Mut"), callback], &boolean())
                }
            };
            let clauses = |subject: &Value, ty: &Value, item: &Value| {
                if start {
                    vec![
                        reference(self.copy, &[ty]),
                        reference(self.iterator, &[subject, item]),
                    ]
                } else {
                    let mut refs = vec![reference(
                        plan.callable,
                        &[ty, &tuple(plan.tuple, &[item]), &boolean()],
                    )];
                    if let Some(destruct) = self.destruct {
                        refs.push(reference(destruct, &[ty]));
                    }
                    refs
                }
            };
            let generic = if start {
                ("T", "Invariant")
            } else {
                ("F", "Contravariant")
            };
            let region = if start {
                lifetime(0, "Invariant", false)
            } else {
                lifetime(0, "Covariant", true)
            };
            let input = if start {
                shared(&free(0), &variable(1))
            } else {
                variable(2)
            };
            let trait_ref = reference(self.iterator, &[&variable(0), &input]);
            let mut refs = vec![trait_ref.clone()];
            refs.extend(clauses(&variable(0), &variable(1), &variable(2)));
            let last_ty = if start {
                "Clause2_Item"
            } else {
                "Clause0_Item"
            };
            let mut p = params(
                &[("Self", "Unknown"), generic, (last_ty, "Invariant")],
                "WhereClauseOnFn",
                &refs.iter().collect::<Vec<_>>(),
            );
            p["regions"] = json!([region]);
            p["outlives"] = outlives(&variable(usize::from(start)), &free(0));
            p["trait_clauses"][0]["origin"] = json!("TraitSelf");
            authority::parameters(json!(f.generics), p)?;
            if !std::ptr::eq(f, t.fun_decls.get(n)?.as_ref()?)
                || f.body != "Opaque"
                || f.src != json!({"TraitDefault":{"trait_ref":trait_ref,"item_id":j}})
                || f.signature != sig(&free(0), &variable(0), &variable(1))
            {
                return None;
            }
            let slot = &owner.details.get("methods")?[j];
            defaults::slot_meta(slot, path, diagnostic)?;
            for (entry, ty, elem, dispatch, in_trait) in [
                (slot, variable(0), variable(1), json!("SelfId"), true),
                (&imp["methods"][j], subject, item, kind, false),
            ] {
                let other = if start {
                    variable_at(1, 1)
                } else {
                    elem.clone()
                };
                let needed = clauses(&ty, &variable_at(1, 0), &other);
                let mut types = vec![generic];
                if start {
                    types.push(("Clause1_Item", "Invariant"));
                }
                let mut p = params(
                    &types,
                    "WhereClauseOnFn",
                    &needed.iter().collect::<Vec<_>>(),
                );
                p["regions"] = json!([region]);
                let receiver = witness(dispatch, &reference(self.iterator, &[&ty, &elem]));
                if start {
                    p["outlives"] = outlives(&variable_at(1, 0), &bound(1, 0));
                    // Iterator::copied requires Self::Item = &'a T on both
                    // the trait slot and the inherited slice implementation.
                    p["trait_type_constraints"] = json!([{"regions":[], "outlives":[], "skip_binder":{
                        "trait_ref":receiver["skip_binder"], "type_id":0,
                        "ty":shared(&bound(1,0), &variable_at(1,0))
                    }}]);
                } else if in_trait {
                    p["outlives"] = outlives(&ty, &bound(1, 0));
                }
                authority::parameters(entry["params"].clone(), p)?;
                let mut refs = vec![receiver];
                refs.extend(
                    needed.iter().enumerate().map(|(i, c)| {
                        witness(json!({"Clause":[{"Bound":[1,i]},{"regions":[]}]}), c)
                    }),
                );
                let output = if start { variable_at(0, 1) } else { elem };
                let args = args(
                    &bound(0, 0),
                    &[&ty, &variable_at(0, 0), &output],
                    &refs.iter().collect::<Vec<_>>(),
                );
                let target = json!({"id":n,"generics":args});
                let expected = if in_trait {
                    json!({"name":name,"item_meta":entry["skip_binder"]["item_meta"],
                        "signature":sig(&bound(0,0),&ty,&variable_at(0,0)),"default":target})
                } else {
                    target
                };
                if entry["kind"] != json!({"TraitMethod":[self.iterator,j]})
                    || entry["skip_binder"] != expected
                {
                    return None;
                }
            }
        }
        Some(())
    }
}
