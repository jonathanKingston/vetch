//! Validate inherited slots and generic substitutions at declaration sites,
//! separately from the concrete calls checked in mapped.rs.
use super::*;

pub(super) fn params(types: &[(&str, &str)], origin: &str, clauses: &[&Value]) -> Value {
    let mut p = empty();
    p["types"] = Value::Array(
        types
            .iter()
            .enumerate()
            .map(|(i, (name, variance))| type_param(i, name, variance))
            .collect(),
    );
    let clause = |(index, base): (usize, &&Value)| {
        json!({"clause_id":index,"origin":origin,"trait_":{
            "regions":[],"outlives":[],"skip_binder":base
        }})
    };
    p["trait_clauses"] = Value::Array(clauses.iter().enumerate().map(clause).collect());
    p
}
pub(super) fn bound_clause(base: &Value) -> Value {
    witness(json!({"Clause":[{"Bound":[1,0]},{"regions":[]}]}), base)
}
pub(super) fn slot_meta(entry: &Value, path: &str, diagnostic: Option<&str>) -> Option<()> {
    let meta: l::ItemMeta =
        serde_json::from_value(entry["skip_binder"]["item_meta"].clone()).ok()?;
    foreign(&meta, path, None, diagnostic).map(|_| ())
}

impl Plan<'_> {
    fn mapper(&self, f: &Value, item: &Value, output: &Value) -> Value {
        reference(self.callable, &[f, &tuple(self.tuple, &[item]), output])
    }

    pub(super) fn map_slots(
        &self,
        c: &Chain,
        owner: &l::TraitDeclaration,
        map: &l::Declaration,
        end: &l::Declaration,
    ) -> Option<()> {
        let t = &self.source.translated;
        // Iter<'a, T>: Iterator<Item = &'a T>
        let base = iter(self.iter, &free(0), &variable(0));
        let element = shared(&free(0), &variable(0));
        let slice = implementation(t, c.slice_impl, &reference(c.iterator, &[&base, &element]))?;
        impl_parameters(slice, generics(false, false, false))?;
        let [a, b, k, block] = slice["item_meta"]["name"].as_array()?.as_slice() else {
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

        // Map<I, F>: Iterator<Item = B> where I: Iterator, F: FnMut(I::Item) -> B.
        let adapter = adapted(c.adapter, &variable(1), &variable(2));
        let output = variable(0);
        let mapped = implementation(t, c.map_impl, &reference(c.iterator, &[&adapter, &output]))?;
        let conditions = |v: fn(usize) -> Value| {
            [
                reference(c.iterator, &[&v(1), &v(3)]),
                self.mapper(&v(2), &v(3), &v(0)),
            ]
        };
        let parameters = |v| {
            let [iter, callback] = conditions(v);
            params(
                &[
                    ("B", "Unknown"),
                    ("I", "Unknown"),
                    ("F", "Unknown"),
                    ("Clause0_Item", "Invariant"),
                ],
                "WhereClauseOnImpl",
                &[&iter, &callback],
            )
        };
        authority::parameters(mapped["generics"].clone(), parameters(variable))?;
        let [a, b, k, m, block] = mapped["item_meta"]["name"].as_array()?.as_slice() else {
            return None;
        };
        let binder = &block["Impl"]["Trait"]["impl_trait"]["Untagged"];
        authority::parameters(binder["params"].clone(), parameters(|i| variable_at(1, i)))?;
        if *a != json!({"Ident":["core",0]})
            || *b != json!({"Ident":["iter",0]})
            || *k != json!({"Ident":["adapters",0]})
            || *m != json!({"Ident":["map",0]})
            || binder["skip_binder"]
                != reference(
                    c.iterator,
                    &[
                        &adapted(c.adapter, &variable_at(0, 1), &variable_at(0, 2)),
                        &variable_at(0, 0),
                    ],
                )
        {
            return None;
        }
        let [iter, callback] = conditions(variable);
        let clause = |n: usize, referent: &Value| {
            witness(json!({"Clause":[{"Free":n},{"regions":[]}]}), referent)
        };
        let mapped_args = arguments(
            &[&variable(0), &variable(1), &variable(2), &variable(3)],
            &[&clause(0, &iter), &clause(1, &callback)],
        );

        // Both methods use Iterator's default. Check the trait declaration,
        // provided function and concrete impl substitution at each slot.
        for (f, imp, subject, item, kind, is_map) in [
            (
                map,
                slice,
                base,
                element,
                applied(c.slice_impl, bindings(&variable(0), &free(0), None)),
                true,
            ),
            (
                end,
                mapped,
                adapter,
                output,
                applied(c.map_impl, mapped_args),
                false,
            ),
        ] {
            let collect = matches!(self.consumer, Consumer::MapCollect(..));
            let (name, path, diag, offset) = if is_map {
                ("map", MAP, Some("IteratorMap"), 3)
            } else if collect {
                ("collect", COLLECT, Some("iterator_collect_fn"), 2)
            } else {
                ("sum", SUM, Some("iter_sum"), 2)
            };
            let n = f.def_id;
            let method = foreign(&f.item_meta, path, None, diag)?;
            indexed(t, json!({"Fun":n}), &method)?;
            let j = id(&f.src["TraitDefault"]["item_id"])?;
            let trait_ref = reference(c.iterator, &[&variable(0), &variable(offset)]);
            let requirement = |item: &Value, v: fn(usize) -> Value| {
                if is_map {
                    self.mapper(&v(1), item, &v(0))
                } else {
                    reference(c.result_trait, &[&v(0), item])
                }
            };
            let method_signature = |subject: &Value, v: fn(usize) -> Value| {
                if is_map {
                    signature(&[subject, &v(1)], &adapted(c.adapter, subject, &v(1)))
                } else {
                    signature(&[subject], &v(0))
                }
            };
            let generic = if is_map {
                vec![("B", "Invariant"), ("F", "Invariant")]
            } else if collect {
                vec![("B", "Covariant")]
            } else {
                vec![("S", "Covariant")]
            };
            let mut all = vec![("Self", "Unknown")];
            all.extend(&generic);
            all.push(("Clause0_Item", "Invariant"));
            let mut p = params(
                &all,
                "WhereClauseOnFn",
                &[
                    &trait_ref,
                    &requirement(&variable(offset), |i| variable(i + 1)),
                ],
            );
            p["trait_clauses"][0]["origin"] = json!("TraitSelf");
            authority::parameters(json!(f.generics), p)?;
            if !std::ptr::eq(f, t.fun_decls.get(n)?.as_ref()?)
                || f.body != "Opaque"
                || f.src != json!({"TraitDefault":{"trait_ref":trait_ref,"item_id":j}})
                || f.signature != method_signature(&variable(0), |i| variable(i + 1))
            {
                return None;
            }
            let slot = &owner.details.get("methods")?[j];
            slot_meta(slot, path, diag)?;
            for (entry, ty, elem, dispatch, in_trait) in [
                (slot, variable(0), variable(1), json!("SelfId"), true),
                (&imp["methods"][j], subject, item, kind, false),
            ] {
                let needed = requirement(&elem, |i| variable_at(1, i));
                authority::parameters(
                    entry["params"].clone(),
                    params(&generic, "WhereClauseOnFn", &[&needed]),
                )?;
                let receiver = witness(dispatch, &reference(c.iterator, &[&ty, &elem]));
                let mut types = vec![ty.clone(), variable_at(0, 0)];
                if is_map {
                    types.push(variable_at(0, 1));
                }
                types.push(elem);
                let args = arguments(
                    &types.iter().collect::<Vec<_>>(),
                    &[&receiver, &bound_clause(&needed)],
                );
                let target = json!({"id":n,"generics":args});
                let expected = if in_trait {
                    json!({"name":name,"item_meta":entry["skip_binder"]["item_meta"],
                        "signature":method_signature(&ty,|i|variable_at(0,i)),"default":target})
                } else {
                    target
                };
                if entry["kind"] != json!({"TraitMethod":[c.iterator,j]})
                    || entry["skip_binder"] != expected
                {
                    return None;
                }
            }
        }
        Some(())
    }
}

impl Chain {
    // Avoid erasing a custom accumulator, an implementation for a different
    // integer, or a replacement for the primitive Sum::sum.
    pub(super) fn primitive_sum(&self, source: &l::Source, ty: &Value) -> Option<()> {
        let t = &source.translated;
        let owner = t.trait_decls.get(self.result_trait)?.as_ref()?;
        let path = foreign(
            &owner.item_meta,
            "core::iter::traits::accum::Sum",
            None,
            None,
        )?;
        indexed(t, json!({"TraitDecl":self.result_trait}), &path)?;
        let mut trait_params = empty();
        trait_params["types"] = json!([
            type_param(0, "Self", "Unknown"),
            type_param(1, "A", "Unknown")
        ]);
        if owner.def_id != self.result_trait
            || t.trait_decls
                .iter()
                .flatten()
                .filter(|d| d.def_id == self.result_trait)
                .count()
                != 1
            || owner.details.get("src")? != "Normal"
            || owner.details.get("is_auto")? != false
            || owner.details.get("is_unsafe")? != false
            || *owner.details.get("generics")? != trait_params
        {
            return None;
        }
        let binding = reference(self.result_trait, &[ty, ty]);
        let imp = implementation(t, self.result_impl, &binding)?;
        impl_parameters(imp, empty())?;
        let [required] = owner.details.get("methods")?.as_array()?.as_slice() else {
            return None;
        };
        let [target] = imp["methods"].as_array()?.as_slice() else {
            return None;
        };
        let n = id(&target["skip_binder"]["id"])?;
        let f = nominals::function(source, n).ok()?;
        let path = foreign(
            &f.item_meta,
            "core::iter::traits::accum::impl::sum",
            None,
            None,
        )?;
        indexed(t, json!({"Fun":n}), &path)?;
        let (_, prefix) = path.as_array()?.split_last()?;
        let iterator = |arg: &Value, item: &Value| reference(self.iterator, &[arg, item]);
        let input = variable(0);
        let expected = params(
            &[("I", "Contravariant")],
            "WhereClauseOnFn",
            &[&iterator(&input, ty)],
        );
        authority::parameters(json!(f.generics), expected)?;
        if !std::ptr::eq(f, t.fun_decls.get(n)?.as_ref()?)
            || prefix != imp["item_meta"]["name"].as_array()?.as_slice()
            || prefix.last()?["Impl"]["Trait"]["impl_trait"]["Untagged"]["skip_binder"] != binding
            || f.src
                != json!({"TraitImpl":{"impl_ref":{"id":self.result_impl,"generics":arguments(&[],&[])},
                "trait_ref":binding,"item_id":0,"reuses_default":false}})
            || f.body != "Opaque"
            || f.signature != signature(&[&input], ty)
        {
            return None;
        }
        let arg = variable_at(0, 0);
        slot_meta(required, "core::iter::traits::accum::Sum::sum", None)?;
        for (entry, elem, variance) in [
            (required, variable(1), "Contravariant"),
            (target, ty.clone(), "Covariant"),
        ] {
            let need = iterator(&variable_at(1, 0), &elem);
            authority::parameters(
                entry["params"].clone(),
                params(&[("I", variance)], "WhereClauseOnFn", &[&need]),
            )?;
            if entry["kind"] != json!({"TraitMethod":[self.result_trait,0]}) {
                return None;
            }
        }
        let proof = bound_clause(&iterator(&variable_at(1, 0), ty));
        (required["skip_binder"]
            == json!({"name":"sum","item_meta":required["skip_binder"]["item_meta"],
            "signature":signature(&[&arg],&variable(0)),"default":null})
            && target["skip_binder"] == json!({"id":n,"generics":arguments(&[&arg],&[&proof])}))
        .then_some(())
    }
}
