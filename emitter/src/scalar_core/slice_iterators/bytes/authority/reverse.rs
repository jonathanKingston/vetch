//! The slice override of rposition carries separate ExactSizeIterator and
//! DoubleEndedIterator witnesses. Charon erases the region on their projected
//! items. Both proofs must still name this Iter and its Iterator implementation.
use super::*;

struct Evidence {
    owner: usize,
    implementation: usize,
}
pub(super) struct Bounds([Evidence; 2]);

fn erased_item(ty: &Value) -> Value {
    shared(&json!("Erased"), ty)
}

// DoubleEndedIterator requires next_back. Join its declaration and concrete
// slice override to the same Option type even though rposition is opaque.
fn next_back(plan: &Plan<'_>, owner: &l::TraitDeclaration, imp: &Value) -> Option<()> {
    let Consumer::Position { option, .. } = plan.consumer else {
        return None;
    };
    let required = &owner.details.get("methods")?[0];
    let target = &imp["methods"][0];
    let raw = &required["skip_binder"]["item_meta"];
    let meta: l::ItemMeta = serde_json::from_value(raw.clone()).ok()?;
    foreign(
        &meta,
        "core::iter::traits::double_ended::DoubleEndedIterator::next_back",
        None,
        None,
    )?;
    let n = id(&target["skip_binder"]["id"])?;
    let t = &plan.source.translated;
    let (f, path) = function(
        t,
        &json!({"kind":{"Fun":n}}),
        "core::slice::iter::impl::next_back",
        None,
    )?;
    nominals::function(plan.source, n).ok()?;
    let (_, prefix) = path.as_array()?.split_last()?;
    let mut params = empty();
    params["regions"] = json!([lifetime(0, "Covariant", true)]);
    let mut args = arguments(&[&variable(0)], &[]);
    args["regions"] = json!([free(0), bound(0, 0)]);
    let slot = json!({"TraitMethod":[owner.def_id,0]});
    if *target != json!({"kind":slot,"params":params,"skip_binder":{"id":n,"generics":args}}) {
        return None;
    }
    let sig = |r: &Value, ty: &Value, item: &Value| {
        signature(&[&borrow(r, ty, "Mut")], &nominal(option, item))
    };
    params["outlives"] =
        json!([{"regions":[],"outlives":[],"skip_binder":[{"Llo":variable(0)},bound(1,0)]}]);
    let required_sig = sig(&bound(0, 0), &variable(0), &variable(1));
    (*required==json!({"kind":slot,"params":params,"skip_binder":{
        "name":"next_back","item_meta":raw,"signature":required_sig,"default":null}})
        && prefix==imp["item_meta"]["name"].as_array()?.as_slice()
        && f.src==json!({"TraitImpl":{"impl_ref":{"id":imp["def_id"],"generics":bindings(&variable(0),&free(0),None)},
            "trait_ref":imp["impl_trait"],"item_id":0,"reuses_default":false}})
        && json!(f.generics)==generics(false,false,true)
        && f.signature==sig(&free(1),&iter(plan.iter,&free(0),&variable(0)),&shared(&free(0),&variable(0))))
        .then_some(())
}

impl Bounds {
    pub(super) fn resolve(
        plan: &Plan<'_>,
        site: &Value,
        iterator: usize,
        iter_impl: usize,
    ) -> Option<Self> {
        let t = &plan.source.translated;
        let check = |index: usize, name: &str, diag: Option<&str>| {
            let proof = &site["generics"]["trait_refs"][index]["skip_binder"]["Untagged"];
            let n = id(&proof["trait_decl_ref"]["id"])?;
            let k = id(&proof["kind"]["TraitImpl"]["id"])?;
            let decl = t.trait_decls.get(n)?.as_ref()?;
            let path = foreign(&decl.item_meta, name, None, diag)?;
            indexed(t, json!({"TraitDecl":n}), &path)?;
            let mut params = empty();
            params["types"] = json!([
                type_param(0, "Self", "Unknown"),
                type_param(1, "Self_Clause0_Item", "Invariant")
            ]);
            let [parent] = decl.details.get("implied_clauses")?.as_array()?.as_slice() else {
                return None;
            };
            let mut expected = clause(0, &reference(iterator, &[&variable(0), &variable(1)]));
            expected["origin"] = json!("WhereClauseOnTrait");
            let mut actual = parent.clone();
            actual.as_object_mut()?.remove("span");
            if n != decl.def_id
                || t.trait_decls
                    .iter()
                    .flatten()
                    .filter(|d| d.def_id == n)
                    .count()
                    != 1
                || decl.details.get("src")? != "Normal"
                || decl.details.get("is_auto")? != false
                || decl.details.get("is_unsafe")? != false
                || decl.details.get("generics")? != &params
                || actual != expected
            {
                return None;
            }
            let applied = |owner, r: &Value, ty: &Value| {
                reference(owner, &[&iter(plan.iter, r, ty), &erased_item(ty)])
            };
            let binding = applied(n, &free(0), &variable(0));
            let imp = implementation(t, k, &binding)?;
            let mut params = generics(false, false, false);
            if index == 1 {
                // ExactSizeIterator uses Iter<'_, T> instead of a named lifetime.
                params["regions"][0]["name"] = Value::Null;
            }
            impl_parameters(imp, params)?;
            let [a, b, m, block] = imp["item_meta"]["name"].as_array()?.as_slice() else {
                return None;
            };
            let base = witness(
                json!({"TraitImpl":{"id":iter_impl,"generics":bindings(&variable(0),&json!("Erased"),None)}}),
                &applied(iterator, &free(0), &variable(0)),
            );
            if *a != json!({"Ident":["core",0]})
                || *b != json!({"Ident":["slice",0]})
                || *m != json!({"Ident":["iter",0]})
                || block["Impl"]["Trait"]["impl_trait"]["Untagged"]["skip_binder"]
                    != applied(n, &bound(0, 0), &variable_at(0, 0))
                || imp["implied_trait_refs"] != json!([base])
            {
                return None;
            }
            if index == 2 {
                next_back(plan, decl, imp)?;
            }
            Some(Evidence {
                owner: n,
                implementation: k,
            })
        };
        Some(Self([
            check(1, "core::iter::traits::exact_size::ExactSizeIterator", None)?,
            check(
                2,
                "core::iter::traits::double_ended::DoubleEndedIterator",
                Some("DoubleEndedIterator"),
            )?,
        ]))
    }

    pub(super) fn instantiate(
        &self,
        slice: usize,
        region: &Value,
        types: &mut Vec<Value>,
        refs: &mut Vec<Value>,
    ) {
        let item = erased_item(&byte());
        for e in &self.0 {
            types.push(item.clone());
            refs.push(witness(
                json!({"TraitImpl":{"id":e.implementation,"generics":bindings(&byte(),region,None)}}),
                &reference(e.owner,&[&iter(slice,region,&byte()),&item]),
            ));
        }
    }

    pub(super) fn substitutions(
        &self,
        plan: &Plan<'_>,
        f: &l::Declaration,
        required: &Value,
        target: &Value,
        receiver: &Value,
    ) -> Option<Value> {
        let constraints = |subject: &Value, item: &Value, v: fn(usize) -> Value| {
            [
                reference(
                    plan.callable,
                    &[&v(0), &tuple(plan.tuple, &[item]), &boolean()],
                ),
                reference(self.0[0].owner, &[subject, &v(1)]),
                reference(self.0[1].owner, &[subject, &v(2)]),
            ]
        };
        let check =
            |actual: Value, mut expected: Value, variance: &str, requirements: &[Value; 3]| {
                let types = expected["types"].as_array_mut()?;
                let start = types.len();
                types.extend([
                    type_param(start, "P", variance),
                    type_param(start + 1, "Clause1_Clause0_Item", "Invariant"),
                    type_param(start + 2, "Clause2_Clause0_Item", "Invariant"),
                ]);
                expected["trait_clauses"] = Value::Array(
                    requirements
                        .iter()
                        .enumerate()
                        .map(|(i, r)| clause(i, r))
                        .collect(),
                );
                parameters(actual, expected)
            };
        let mut slot = empty();
        slot["regions"] = json!([lifetime(0, "Covariant", true)]);
        let mut original = slot.clone();
        original["outlives"] =
            json!([{"regions":[],"outlives":[],"skip_binder":[{"Llo":variable(0)},bound(1,0)]}]);
        let requirements = constraints(receiver, &variable_at(1, 1), |i| variable_at(1, i));
        check(
            required["params"].clone(),
            original,
            "Contravariant",
            &constraints(&variable(0), &variable(1), |i| variable_at(1, i)),
        )?;
        check(target["params"].clone(), slot, "Unknown", &requirements)?;
        check(
            json!(f.generics),
            generics(false, false, true),
            "Contravariant",
            &constraints(receiver, &variable(2), |i| variable(i + 1)),
        )?;
        let sig = |r: &Value, subject: &Value, op: &Value| {
            signature(
                &[&borrow(r, subject, "Mut"), op],
                &plan.consumer.short_output(),
            )
        };
        if required["skip_binder"]["signature"]
            != sig(&bound(0, 0), &variable(0), &variable_at(0, 0))
            || f.signature != sig(&free(1), receiver, &variable(1))
        {
            return None;
        }
        let refs = requirements
            .iter()
            .enumerate()
            .map(|(i, r)| witness(json!({"Clause":[{"Bound":[1,i]},{"regions":[]}]}), r))
            .collect::<Vec<_>>();
        let mut args = arguments(
            &[
                &variable(0),
                &variable_at(0, 0),
                &variable_at(0, 1),
                &variable_at(0, 2),
            ],
            &refs.iter().collect::<Vec<_>>(),
        );
        args["regions"] = json!([free(0), bound(0, 0)]);
        Some(args)
    }
}
