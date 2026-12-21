//! Resolve both inherited Iterator methods, the Map iterator implementation,
//! and the primitive Sum implementation. A type name or method spelling alone
//! never determines whether an iterator may be fused into a checked loop.
mod slots;
use super::*;

pub(super) const MAP: &str = "core::iter::traits::iterator::Iterator::map";
pub(super) const SUM: &str = "core::iter::traits::iterator::Iterator::sum";

pub(super) fn lower(
    source: &l::Source,
    d: &l::Declaration,
    path: &[Value],
    iter: usize,
    [start, map, sum]: [&Value; 3],
) -> Result<core_ir::Function> {
    // Primitive Sum inherits this flag from its caller. There is no explicit
    // BinaryOp in the opaque library body to infer checked addition from.
    if source.translated.runtime_checks["overflow_checks"] != true {
        return Err("byte sum requires explicit overflow checks".into());
    }
    let width = match &d.signature["output"] {
        ty if *ty == usize_type() => UInt::Usize,
        ty if *ty == word() => UInt::U32,
        ty if *ty == byte() => UInt::U8,
        _ => return Err(BAD.into()),
    };
    let args = &map["generics"];
    let proof = &args["trait_refs"][1]["skip_binder"]["Untagged"];
    let plan = Plan {
        source,
        consumer: Consumer::MapSum(width),
        capture: Capture::None,
        text: None,
        iter,
        tuple: id(&proof["trait_decl_ref"]["generics"]["types"][1]["Untagged"]["Adt"]["id"])
            .ok_or(BAD)?,
        env: id(&args["types"][2]["Untagged"]["Adt"]["id"]).ok_or(BAD)?,
        callable: id(&proof["trait_decl_ref"]["id"]).ok_or(BAD)?,
        implementation: id(&proof["kind"]["TraitImpl"]["id"]).ok_or(BAD)?,
    };
    plan.check_signature(d)?;
    nominals::unit(source, &tuple(plan.tuple, &[]))?;
    let adapter = plan.mapped_dispatch(map, sum).ok_or(METHOD)?;
    let body = plan.closure_body(path).ok_or(CLOSURE)?;
    plan.adapter_root(d, start, map, sum, adapter)?;
    plan.map_byte(body)?;
    Ok(lower::mapped_sum(width))
}

fn proof(site: &Value, n: usize) -> &Value {
    &site["generics"]["trait_refs"][n]["skip_binder"]["Untagged"]
}
fn applied(id: usize, args: Value) -> Value {
    json!({"TraitImpl":{"id":id,"generics":args}})
}

struct Chain {
    iterator: usize,
    slice_impl: usize,
    adapter: usize,
    map_impl: usize,
    sum_trait: usize,
    sum_impl: usize,
}

impl Plan<'_> {
    fn mapped_dispatch(&self, map: &Value, sum: &Value) -> Option<usize> {
        let t = &self.source.translated;
        let get = |site: &Value| nominals::function(self.source, id(&site["kind"]["Fun"])?).ok();
        let first = get(map)?;
        let second = get(sum)?;
        let chain = Chain {
            iterator: id(&first.src["TraitDefault"]["trait_ref"]["id"])?,
            slice_impl: id(&proof(map, 0)["kind"]["TraitImpl"]["id"])?,
            adapter: id(&first.signature["output"]["Untagged"]["Adt"]["id"])?,
            map_impl: id(&proof(sum, 0)["kind"]["TraitImpl"]["id"])?,
            sum_trait: id(&proof(sum, 1)["trait_decl_ref"]["id"])?,
            sum_impl: id(&proof(sum, 1)["kind"]["TraitImpl"]["id"])?,
        };
        nominal_adapter(t, chain.adapter, "core::iter::adapters::map::Map", "F")?;
        let owner = checked_trait(
            t,
            chain.iterator,
            "core::iter::traits::iterator::Iterator",
            Some("Iterator"),
            "Iterator",
        )?;
        if owner.details.get("src")? != "Normal"
            || owner.details.get("is_auto")? != false
            || owner.details.get("is_unsafe")? != false
        {
            return None;
        }
        self.map_slots(&chain, owner, first, second)?;
        chain.primitive_sum(self.source, &self.consumer.result())?;
        self.check_instantiation(map, &chain, false)?;
        self.check_instantiation(sum, &chain, true)?;
        Some(chain.adapter)
    }

    // Each call binds fresh body regions. The repeated slice, closure and
    // tuple arguments must agree within the call, before alpha-renaming.
    fn check_instantiation(&self, site: &Value, c: &Chain, sum: bool) -> Option<()> {
        let types = &site["generics"]["types"];
        let callback = if sum {
            &types[0]["Untagged"]["Adt"]["generics"]["types"][1]
        } else {
            &types[2]
        };
        let regions = callback["Untagged"]["Adt"]["generics"]["regions"].as_array()?;
        let [env, item] = regions.as_slice() else {
            return None;
        };
        for r in [env, item] {
            if r.as_object()?.len() != 1 || id(&r["Body"]).is_none() {
                return None;
            }
        }
        let base = iter(self.iter, item, &byte());
        let element = shared(item, &byte());
        let owner = closure(self.env, regions);
        let output = self.consumer.result();
        let slice_proof = witness(
            applied(c.slice_impl, bindings(&byte(), item, None)),
            &reference(c.iterator, &[&base, &element]),
        );
        let callback_proof = witness(
            applied(self.implementation, lifetimes(regions)),
            &self.method(self.callable, regions),
        );
        let refs = [&slice_proof, &callback_proof];
        let args = if sum {
            let adapter = adapted(c.adapter, &base, &owner);
            let map_proof = witness(
                applied(
                    c.map_impl,
                    arguments(&[&output, &base, &owner, &element], &refs),
                ),
                &reference(c.iterator, &[&adapter, &output]),
            );
            let sum_proof = witness(
                applied(c.sum_impl, arguments(&[], &[])),
                &reference(c.sum_trait, &[&output, &output]),
            );
            arguments(&[&adapter, &output, &output], &[&map_proof, &sum_proof])
        } else {
            arguments(&[&base, &output, &owner, &element], &refs)
        };
        let n = id(&site["kind"]["Fun"])?;
        (*site == json!({"kind":{"Fun":n},"generics":args})).then_some(())
    }
}
