//! Fuse Copied<slice::Iter<u8>> only after resolving both inherited
//! Iterator methods and the exact Copy implementation for the byte.
//! The callback gets a u8, never a reference into the borrowed input.
mod slots;
use super::*;
use defaults::params;

const COPIED: &str = "core::iter::traits::iterator::Iterator::copied";

const ANY: &str = "core::iter::traits::iterator::Iterator::any";
const ALL: &str = "core::iter::traits::iterator::Iterator::all";

pub(super) fn terminal(d: &l::Declaration) -> bool {
    [ANY, ALL].iter().any(|path| {
        d.item_meta
            .name
            .iter()
            .map(l::PathPart::ident)
            .eq(path.split("::").map(Some))
    })
}

struct Chain {
    iterator: usize,
    slice_impl: usize,
    adapter: usize,
    copied_impl: usize,
    copy: usize,
    destruct: Option<usize>,
}

fn args(r: &Value, types: &[&Value], refs: &[&Value]) -> Value {
    let mut result = arguments(types, refs);
    result["regions"] = json!([r]);
    result
}

fn applied(id: usize, generics: Value) -> Value {
    json!({"TraitImpl":{"id":id,"generics":generics}})
}

fn proof(call: &Value, index: usize) -> &Value {
    &call["generics"]["trait_refs"][index]["skip_binder"]["Untagged"]
}

impl Plan<'_> {
    pub(super) fn copied_dispatch(&self, start: &Value, end: &Value) -> Option<()> {
        let t = &self.source.translated;
        let get = |call: &Value| nominals::function(self.source, id(&call["kind"]["Fun"])?).ok();
        let first = get(start)?;
        let last = get(end)?;
        let destruct = match self.consumer {
            Consumer::Any => None,
            Consumer::All => {
                let n = id(&proof(end, 2)["trait_decl_ref"]["id"])?;
                authority::language_trait(t, n, "core::marker::Destruct", "Destruct")?;
                Some(n)
            }
            _ => return None,
        };
        let c = Chain {
            iterator: id(&first.src["TraitDefault"]["trait_ref"]["id"])?,
            slice_impl: id(&proof(start, 0)["kind"]["TraitImpl"]["id"])?,
            adapter: self.copied?,
            copied_impl: id(&proof(end, 0)["kind"]["TraitImpl"]["id"])?,
            copy: id(&proof(start, 1)["trait_decl_ref"]["id"])?,
            destruct,
        };
        nominal_adapter(t, c.adapter, "core::iter::adapters::copied::Copied", &["I"])?;
        let owner = checked_trait(
            t,
            c.iterator,
            "core::iter::traits::iterator::Iterator",
            Some("Iterator"),
            "Iterator",
        )?;
        if owner.details.get("src")? != "Normal"
            || owner.details.get("is_auto")? != false
            || owner.details.get("is_unsafe")? != false
            || owner.details.get("implied_clauses")? != &json!([])
            || *owner.details.get("generics")?
                != params(&[("Self", "Unknown"), ("Self_Item", "Invariant")], "", &[])
        {
            return None;
        }
        let copy = c.byte_copy(self.source)?;
        c.slots(self, owner, first, last)?;
        self.copied_args(&c, start, &copy, false)?;
        self.copied_args(&c, end, &copy, true)
    }

    // Check repeated regions before alpha-renaming in the caller body.
    // The mutable receiver, slice and capture have independent lifetimes.
    fn copied_args(&self, c: &Chain, site: &Value, copy: &Value, end: bool) -> Option<()> {
        let r = &site["generics"]["regions"][0];
        let types = &site["generics"]["types"];
        let item = if end {
            &types[0]["Untagged"]["Adt"]["generics"]["types"][0]["Untagged"]["Adt"]["generics"]["regions"]
                [0]
        } else {
            r
        };
        let body_region = |r: &Value| {
            r.as_object()
                .is_some_and(|o| o.len() == 1 && id(&r["Body"]).is_some())
        };
        if !body_region(r) || !body_region(item) {
            return None;
        }
        let base = iter(self.iter, item, &byte());
        let elem = shared(item, &byte());
        let slice = witness(
            applied(c.slice_impl, bindings(&byte(), item, None)),
            &reference(c.iterator, &[&base, &elem]),
        );
        let generics = if end {
            let regions = types[1]["Untagged"]["Adt"]["generics"]["regions"].as_array()?;
            if regions.len() != self.region_count() || !regions.iter().all(body_region) {
                return None;
            }
            let receiver = nominal(c.adapter, &base);
            let callback = closure(self.env, regions);
            let mut refs = vec![
                witness(
                    applied(
                        c.copied_impl,
                        args(item, &[&base, &byte()], &[&slice, copy]),
                    ),
                    &reference(c.iterator, &[&receiver, &byte()]),
                ),
                witness(
                    applied(self.implementation, lifetimes(regions)),
                    &self.method(self.callable, regions),
                ),
            ];
            if let Some(destruct) = c.destruct {
                refs.push(witness(json!({"BuiltinOrAuto":{"builtin_data":"NoopDestruct","parent_trait_refs":[],"types":[],"vtable":null}}),
                    &reference(destruct, &[&callback])));
            }
            args(
                r,
                &[&receiver, &callback, &byte()],
                &refs.iter().collect::<Vec<_>>(),
            )
        } else {
            args(r, &[&base, &byte(), &elem], &[&slice, copy, &slice])
        };
        let n = id(&site["kind"]["Fun"])?;
        (*site == json!({"kind":{"Fun":n},"generics":generics})).then_some(())
    }
}

impl Chain {
    fn byte_copy(&self, source: &l::Source) -> Option<Value> {
        let t = &source.translated;
        let evidence = readonly_host_leaf::copy_u8(source).ok()?;
        let imp = id(&evidence["Untagged"]["kind"]["TraitImpl"]["id"])?;
        checked_trait(t, self.copy, "core::marker::Copy", Some("Copy"), "Copy")?;
        let binding = reference(self.copy, &[&byte()]);
        let entry = implementation(t, imp, &binding)?;
        impl_parameters(entry, empty())?;
        let [a, b, block] = entry["item_meta"]["name"].as_array()?.as_slice() else {
            return None;
        };
        if *a != json!({"Ident":["core",0]})
            || *b != json!({"Ident":["marker",0]})
            || block["Impl"]["Trait"]["impl_trait"]["Untagged"]["skip_binder"] != binding
        {
            return None;
        }
        Some(witness(applied(imp, arguments(&[], &[])), &binding))
    }
}
