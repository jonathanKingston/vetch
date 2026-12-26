//! The only admitted FromIterator implementation is the standard Vec<T>
//! implementation at the same T as the mapper. Check both declaration binders
//! and the actual, non-default implementation before erasing the call.
use super::*;
use defaults::{bound_clause, params, slot_meta};

fn collection_trait<'a>(
    t: &'a l::Translated,
    n: usize,
    path: &str,
    name: &str,
    types: &[(&str, &str)],
) -> Option<&'a l::TraitDeclaration> {
    let d = checked_trait(t, n, path, None, name)?;
    (d.details.get("src")? == "Normal"
        && d.details.get("is_auto")? == false
        && d.details.get("is_unsafe")? == false
        && *d.details.get("generics")? == params(types, "", &[]))
    .then_some(d)
}

fn vector_type(t: &l::Translated, n: usize) -> Option<()> {
    let d = t.type_decls.get(n)?.as_ref()?;
    let path = foreign(&d.item_meta, "alloc::vec::Vec", None, Some("Vec"))?;
    indexed(t, json!({"Type":n}), &path)?;
    (d.def_id == n
        && d.kind == "Opaque"
        && d.ptr_metadata == "None"
        && d.src == "Normal"
        && t.type_decls
            .iter()
            .flatten()
            .filter(|row| row.def_id == n)
            .count()
            == 1
        && json!(d.generics) == params(&[("T", "Covariant")], "", &[]))
    .then_some(())
}

impl Chain {
    fn check_into_iterator(&self, t: &l::Translated, n: usize) -> Option<()> {
        let d = collection_trait(
            t,
            n,
            "core::iter::traits::collect::IntoIterator",
            "IntoIterator",
            &[
                ("Self", "Unknown"),
                ("Self_Item", "Invariant"),
                ("Self_IntoIter", "Invariant"),
            ],
        )?;
        let [clause] = d.details.get("implied_clauses")?.as_array()?.as_slice() else {
            return None;
        };
        let [slot] = d.details.get("methods")?.as_array()?.as_slice() else {
            return None;
        };
        let binding = reference(self.iterator, &[&variable(2), &variable(1)]);
        let meta: l::ItemMeta =
            serde_json::from_value(slot["skip_binder"]["item_meta"].clone()).ok()?;
        foreign(
            &meta,
            "core::iter::traits::collect::IntoIterator::into_iter",
            Some("IntoIterIntoIter"),
            None,
        )?;
        (clause["clause_id"] == 0
            && clause["origin"] == json!({"TraitItem":1})
            && clause["trait_"] == json!({"regions":[],"outlives":[],"skip_binder":binding})
            && slot["kind"] == json!({"TraitMethod":[n,0]})
            && slot["params"] == empty()
            && slot["skip_binder"]
                == json!({"name":"into_iter","item_meta":slot["skip_binder"]["item_meta"],
             "signature":signature(&[&variable(0)],&variable(2)),"default":null}))
        .then_some(())
    }

    pub(super) fn vector_collect(&self, source: &l::Source, vector: usize) -> Option<()> {
        let t = &source.translated;
        vector_type(t, vector)?;
        let owner = collection_trait(
            t,
            self.result_trait,
            "core::iter::traits::collect::FromIterator",
            "FromIterator",
            &[("Self", "Unknown"), ("T", "Unknown")],
        )?;
        let from = |item: &Value| reference(self.result_trait, &[&nominal(vector, item), item]);
        let binding = from(&variable(0));
        let imp = implementation(t, self.result_impl, &binding)?;
        impl_parameters(imp, params(&[("T", "Unknown")], "", &[]))?;
        let [required] = owner.details.get("methods")?.as_array()?.as_slice() else {
            return None;
        };
        let [target] = imp["methods"].as_array()?.as_slice() else {
            return None;
        };
        let n = id(&target["skip_binder"]["id"])?;
        let f = nominals::function(source, n).ok()?;
        let path = foreign(&f.item_meta, "alloc::vec::impl::from_iter", None, None)?;
        indexed(t, json!({"Fun":n}), &path)?;
        let (_, prefix) = path.as_array()?.split_last()?;
        let into = id(&f.generics.get("trait_clauses")?.first()?["trait_"]["skip_binder"]["id"])?;
        self.check_into_iterator(t, into)?;
        let needed = reference(into, &[&variable(1), &variable(0), &variable(2)]);
        let expected = params(
            &[
                ("T", "Unknown"),
                ("I", "Contravariant"),
                ("Clause0_IntoIter", "Invariant"),
            ],
            "WhereClauseOnFn",
            &[&needed],
        );
        authority::parameters(json!(f.generics), expected)?;
        if !std::ptr::eq(f, t.fun_decls.get(n)?.as_ref()?)
            || prefix != imp["item_meta"]["name"].as_array()?.as_slice()
            || prefix.last()?["Impl"]["Trait"]["impl_trait"]["Untagged"]["skip_binder"]
                != from(&variable_at(0, 0))
            || f.src
                != json!({"TraitImpl":{"impl_ref":{"id":self.result_impl,"generics":arguments(&[&variable(0)],&[])},
                "trait_ref":binding,"item_id":0,"reuses_default":false}})
            || f.body != "Opaque"
            || f.signature != signature(&[&variable(1)], &nominal(vector, &variable(0)))
        {
            return None;
        }

        let arg = variable_at(0, 0);
        slot_meta(
            required,
            "core::iter::traits::collect::FromIterator::from_iter",
            Some("from_iter_fn"),
        )?;
        let condition = |item| reference(into, &[&variable_at(1, 0), &item, &variable_at(1, 1)]);
        for (entry, item, variance) in [
            (required, variable(1), "Contravariant"),
            (target, variable(0), "Invariant"),
        ] {
            authority::parameters(
                entry["params"].clone(),
                params(
                    &[("I", variance), ("Clause0_IntoIter", "Invariant")],
                    "WhereClauseOnFn",
                    &[&condition(item)],
                ),
            )?;
            if entry["kind"] != json!({"TraitMethod":[self.result_trait,0]}) {
                return None;
            }
        }
        let proof = bound_clause(&condition(variable(0)));
        (required["skip_binder"] == json!({"name":"from_iter","item_meta":required["skip_binder"]["item_meta"],
            "signature":signature(&[&arg],&variable(0)),"default":null})
            && target["skip_binder"] == json!({"id":n,"generics":arguments(&[&variable(0),&arg,&variable_at(0,1)],&[&proof])}))
        .then_some(())
    }
}
