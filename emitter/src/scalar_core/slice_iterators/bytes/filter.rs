//! Validate Iterator::filter with for<'item> FnMut(&'item &u8) -> bool
//! and Filter's Iterator::count implementation before fusing traversal.
mod slots;
use super::*;

pub(super) fn filtered(n: usize, base: &Value, closure: &Value) -> Value {
    json!({"Untagged":{"Adt":{"id":n,"generics":arguments(&[base,closure],&[]),"builtin":null}}})
}

impl Plan<'_> {
    fn bound_predicate(&self, kind: usize, p: &Value, outer: &Value, item: &Value) -> Value {
        reference(
            kind,
            &[p, &tuple(self.tuple, &[&shared(outer, item)]), &boolean()],
        )
    }
    pub(super) fn filter_method(&self, kind: usize, regions: &[Value], outer: &Value) -> Value {
        self.bound_predicate(
            kind,
            &closure(self.env, regions),
            outer,
            &shared(&regions[1], &byte()),
        )
    }
}

pub(super) fn lower(
    source: &l::Source,
    d: &l::Declaration,
    path: &[Value],
    iter: usize,
    [start, filter, count]: [&Value; 3],
) -> Result<core_ir::Function> {
    let args = &filter["generics"];
    let proof = &args["trait_refs"][1]["skip_binder"]["Untagged"];
    let plan = Plan {
        source,
        consumer: Consumer::FilterCount,
        capture: Capture::None,
        text: None,
        iter,
        tuple: id(&proof["trait_decl_ref"]["generics"]["types"][1]["Untagged"]["Adt"]["id"])
            .ok_or(BAD)?,
        env: id(&args["types"][1]["Untagged"]["Adt"]["id"]).ok_or(BAD)?,
        callable: id(&proof["trait_decl_ref"]["id"]).ok_or(BAD)?,
        implementation: id(&proof["kind"]["TraitImpl"]["id"]).ok_or(BAD)?,
    };
    plan.check_signature(d)?;
    nominals::unit(source, &tuple(plan.tuple, &[]))?;
    let adapter = plan.filtered_dispatch(filter, count).ok_or(METHOD)?;
    let body = plan.closure_body(path).ok_or(CLOSURE)?;
    plan.filter_root(d, start, filter, count, adapter)?;
    Ok(lower::filtered_count(plan.filter_predicate(body)?))
}

fn predicate_region() -> Value {
    environment::anonymous(0, "Unknown")
}
fn predicate_witness(kind: Value, base: &Value) -> Value {
    let mut w = witness(kind, base);
    w["regions"] = json!([predicate_region()]);
    w
}
fn clause(index: usize, origin: &str, base: &Value, predicate: bool) -> Value {
    let regions = if predicate {
        vec![predicate_region()]
    } else {
        vec![]
    };
    json!({"clause_id":index,"origin":origin,"trait_":{"regions":regions,"outlives":[],"skip_binder":base}})
}
fn type_param(index: usize, name: &str, variance: &str) -> Value {
    json!({"index":index,"name":name,"variance":variance})
}
fn nominal_filter(t: &l::Translated, n: usize) -> Option<()> {
    let d = t.type_decls.get(n)?.as_ref()?;
    let path = foreign(
        &d.item_meta,
        "core::iter::adapters::filter::Filter",
        None,
        None,
    )?;
    indexed(t, json!({"Type":n}), &path)?;
    let mut params = empty();
    params["types"] = json!([
        type_param(0, "I", "Covariant"),
        type_param(1, "P", "Covariant")
    ]);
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
        && json!(d.generics) == params)
        .then_some(())
}

struct Chain {
    iterator: usize,
    slice_impl: usize,
    filter: usize,
}

impl Plan<'_> {
    fn filtered_dispatch(&self, filter: &Value, count: &Value) -> Option<usize> {
        let t = &self.source.translated;
        let n = id(&filter["kind"]["Fun"])?;
        let f = nominals::function(self.source, n).ok()?;
        let name = foreign(
            &f.item_meta,
            self.consumer.path(),
            None,
            Some("iter_filter"),
        )?;
        indexed(t, json!({"Fun":n}), &name)?;
        let chain = Chain {
            iterator: id(&f.src["TraitDefault"]["trait_ref"]["id"])?,
            slice_impl: id(
                &filter["generics"]["trait_refs"][0]["skip_binder"]["Untagged"]["kind"]["TraitImpl"]
                    ["id"],
            )?,
            filter: id(&f.signature["output"]["Untagged"]["Adt"]["id"])?,
        };
        if f.body != "Opaque" || !std::ptr::eq(f, t.fun_decls.get(n)?.as_ref()?) {
            return None;
        }
        nominal_filter(t, chain.filter)?;
        let owner = checked_trait(
            t,
            chain.iterator,
            "core::iter::traits::iterator::Iterator",
            Some("Iterator"),
            "Iterator",
        )?;
        self.filter_slot(f, &chain, owner)?;
        self.count_slot(count, &chain, owner)?;
        self.concrete_call(filter, &chain)?;
        self.concrete_call(count, &chain)?;
        Some(chain.filter)
    }

    fn concrete_call(&self, site: &Value, chain: &Chain) -> Option<()> {
        let g = &site["generics"];
        let regions = g["types"][1]["Untagged"]["Adt"]["generics"]["regions"].as_array()?;
        let [env, item] = regions.as_slice() else {
            return None;
        };
        let outer = &g["trait_refs"][1]["skip_binder"]["Untagged"]["kind"]["TraitImpl"]["generics"]
            ["regions"][2];
        for r in [env, item, outer] {
            if r.as_object()?.len() != 1 || id(&r["Body"]).is_none() {
                return None;
            }
        }
        let iterator = iter(self.iter, item, &byte());
        let element = shared(item, &byte());
        let binding = reference(chain.iterator, &[&iterator, &element]);
        let base = witness(
            json!({"TraitImpl":{"id":chain.slice_impl,"generics":bindings(&byte(),item,None)}}),
            &binding,
        );
        let late = predicate_witness(
            json!({"TraitImpl":{"id":self.implementation,"generics":lifetimes(&[env.clone(),item.clone(),outer.clone()])}}),
            &self.filter_method(self.callable, regions, &bound(0, 0)),
        );
        let arguments = arguments(
            &[&iterator, &closure(self.env, regions), &element],
            &[&base, &late],
        );
        let n = id(&site["kind"]["Fun"])?;
        (*site == json!({"kind":{"Fun":n},"generics":arguments})).then_some(())
    }
}
