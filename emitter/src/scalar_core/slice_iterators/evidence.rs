//! Join the concrete call substitutions to Charon's independent method,
//! implementation and trait tables before replacing standard iterator calls.
use super::*;
use ranges::evidence::{
    adapter_call, checked_trait, foreign, function, implementation, indexed, into_iterator,
    next_method, reference, variable, witness,
};

pub(super) fn free(i: usize) -> Value {
    json!({"Var":{"Free":i}})
}
pub(super) fn lifetime(i: usize, variance: &str, late: bool) -> Value {
    json!({"index":i,"name":if late {None}else{Some("'a")},"variance":variance,"mutability":"Unknown","late_bound":late})
}
fn length_var(var: &Value) -> Value {
    json!({"Untagged":{"kind":{"Var":var},"ty":usize_type()}})
}
fn parameters(array: bool) -> Value {
    let mut p = empty();
    p["types"] = json!([{"index":0,"name":"T","variance":"Unknown"}]);
    if array {
        p["const_generics"] = json!([{"index":0,"name":"N","ty":usize_type()}]);
    }
    p
}
pub(super) fn generics(array: bool, inherent: bool, next: bool) -> Value {
    let mut p = parameters(array);
    let mut regions = vec![lifetime(
        0,
        if inherent { "Invariant" } else { "Unknown" },
        inherent,
    )];
    let llo = json!({"Llo":variable(0)});
    let bound = |lhs: Value, i| json!({"regions":[],"outlives":[],"skip_binder":[lhs,free(i)]});
    let mut bounds = vec![bound(llo.clone(), 0)];
    if next {
        regions.push(lifetime(1, "Covariant", true));
        bounds.extend([bound(free(0), 1), bound(llo, 1)]);
    }
    p["regions"] = Value::Array(regions);
    p["outlives"] = Value::Array(bounds);
    p
}

pub(super) fn iterator_type(t: &l::Translated) -> Option<usize> {
    let mut candidates = t
        .type_decls
        .iter()
        .flatten()
        .filter(|v| v.item_meta.diagnostic_item == "SliceIter");
    let d = candidates.next()?;
    let path = foreign(
        &d.item_meta,
        "core::slice::iter::Iter",
        None,
        Some("SliceIter"),
    )?;
    indexed(t, json!({"Type":d.def_id}), &path)?;
    let mut params = generics(false, false, false);
    params["regions"][0]["variance"] = json!("Covariant");
    params["regions"][0]["mutability"] = json!("Shared");
    params["types"][0]["variance"] = json!("Covariant");
    params["outlives"] = json!([params["outlives"][0], params["outlives"][0]]);
    (candidates.next().is_none()
        && t.type_decls.get(d.def_id)?.as_ref()?.def_id == d.def_id
        && d.src == "Normal"
        && d.ptr_metadata == "None"
        && d.kind == "Opaque"
        && json!(d.generics) == params)
        .then_some(d.def_id)
}

pub(super) fn private_slice(f: &l::Declaration) -> bool {
    let mut params = empty();
    params["regions"] = json!([lifetime(0, "Covariant", true)]);
    let input = borrow(&free(0), &slice(&word()), "Shared");
    f.item_meta.is_local
        && !f.item_meta.is_extern
        && !f.item_meta.attr_info.public
        && f.item_meta.opacity == "Transparent"
        && f.src == "Normal"
        && f.signature == signature(&[&input], &word())
        && json!(f.generics) == params
}

pub(super) fn bindings(elem: &Value, r: &Value, len: Option<Value>) -> Value {
    let mut args = arguments(&[elem], &[]);
    args["regions"] = json!([r]);
    if let Some(length) = len {
        args["const_generics"] = json!([length]);
    }
    args
}

pub(super) fn impl_parameters(d: &Value, mut params: Value) -> Option<()> {
    if d["generics"] != params {
        return None;
    }
    if params["outlives"] != json!([]) {
        params["outlives"][0]["skip_binder"] = json!([
            {"Llo":{"Untagged":{"TypeVar":{"Bound":[1,0]}}}}, {"Var":{"Bound":[1,0]}}
        ]);
    }
    let path = d["item_meta"]["name"].as_array()?;
    (path.last()?["Impl"]["Trait"]["impl_trait"]["Untagged"]["params"] == params).then_some(())
}

impl Context<'_> {
    /// Copy is erased only for the projected u32, usize and shared references.
    pub(super) fn copy_witness(&self, ty: &Value, proof: &Value) -> Option<()> {
        let ty = self.normalized(ty)?;
        let evidence = self.normalized(proof)?;
        let copy = &evidence["Untagged"];
        let owner = id(&copy["trait_decl_ref"]["id"])?;
        let implementation_id = id(&copy["kind"]["TraitImpl"]["id"])?;
        checked_trait(self.t, owner, "core::marker::Copy", Some("Copy"), "Copy")?;
        let (args, generic, bound, params) = if ty == word() || ty == usize_type() {
            (arguments(&[], &[]), ty.clone(), ty.clone(), empty())
        } else {
            let elem = &ty["Untagged"]["Ref"][1];
            if (elem != &word() && elem != &slice(&word()))
                || ty != borrow(&region(), elem, "Shared")
            {
                return None;
            }
            let mut params = generics(false, false, false);
            params["regions"][0]["name"] = Value::Null;
            let bound = json!({"Bound":[0,0]});
            (
                bindings(elem, &region(), None),
                borrow(&free(0), &variable(0), "Shared"),
                borrow(
                    &json!({"Var":bound}),
                    &json!({"Untagged":{"TypeVar":bound}}),
                    "Shared",
                ),
                params,
            )
        };
        let d = implementation(self.t, implementation_id, &reference(owner, &[&generic]))?;
        impl_parameters(d, params)?;
        let path = d["item_meta"]["name"].as_array()?;
        (path.len() == 3
            && path[0] == json!({"Ident":["core",0]})
            && path[1] == json!({"Ident":["marker",0]})
            && path[2]["Impl"]["Trait"]["impl_trait"]["Untagged"]["skip_binder"]
                == reference(owner, &[&bound])
            && *copy
                == json!({"kind":{"TraitImpl":{"id":implementation_id,"generics":args}},
            "trait_decl_ref": reference(owner, &[&ty])}))
        .then_some(())
    }

    /// Inherent [T; N]::as_slice or [T]::iter.
    pub(super) fn inherent(&self, call: &Value, array_owner: bool) -> Option<()> {
        self.inherent_for(call, array_owner, &word())
    }

    pub(super) fn inherent_for(&self, call: &Value, array_owner: bool, elem: &Value) -> Option<()> {
        let path = if array_owner {
            "core::array::impl::as_slice"
        } else {
            "core::slice::impl::iter"
        };
        let (f, path) = function(self.t, call, path, None)?;
        let owner = |index: Value| {
            let elem = json!({"Untagged":{"TypeVar":index}});
            if array_owner {
                array(&elem, &length_var(&index))
            } else {
                slice(&elem)
            }
        };
        let generic = owner(json!({"Free":0}));
        let bound = owner(json!({"Bound":[0,0]}));
        let input = borrow(&free(0), &generic, "Shared");
        let output = if array_owner {
            borrow(&free(0), &slice(&variable(0)), "Shared")
        } else {
            iter(self.iter, &free(0), &variable(0))
        };
        let (r, len) = if array_owner {
            (json!("Erased"), Some(int("Usize", self.elements.len())))
        } else {
            (region(), None)
        };
        (path[2]==json!({"Impl":{"Ty":{"params":parameters(array_owner),"skip_binder":bound,"kind":"InherentImplBlock"}}})
            && f.src==json!({"InherentImpl":{"self_ty":generic}})
            && json!(f.generics)==generics(array_owner,true,false)
            && f.signature==signature(&[&input],&output)
            && self.normalized(&call["generics"])?==bindings(elem,&r,len)).then_some(())
    }

    /// IntoIterator for &[T; N] / &[T], or Iterator::next on slice::Iter.
    pub(super) fn direct(&self, call: &Value, next: bool) -> Option<usize> {
        let array_owner = !next && !self.input;
        let path = if next {
            "core::slice::iter::impl::next"
        } else if array_owner {
            "core::array::impl::into_iter"
        } else {
            "core::slice::iter::impl::into_iter"
        };
        let (f, path) = function(self.t, call, path, None)?;
        let source = &f.src["TraitImpl"];
        let trait_id = id(&source["trait_ref"]["id"])?;
        let impl_id = id(&source["impl_ref"]["id"])?;
        let (owner, method, slot_signature) = if next {
            let owner = checked_trait(
                self.t,
                trait_id,
                "core::iter::traits::iterator::Iterator",
                Some("Iterator"),
                "Iterator",
            )?;
            let arg = borrow(&json!({"Var":{"Bound":[0,0]}}), &variable(0), "Mut");
            (
                owner,
                "next",
                signature(&[&arg], &nominal(self.option, &variable(1))),
            )
        } else {
            (
                checked_trait(
                    self.t,
                    trait_id,
                    "core::iter::traits::collect::IntoIterator",
                    None,
                    "IntoIterator",
                )?,
                "into_iter",
                signature(&[&variable(0)], &variable(2)),
            )
        };
        let template = |index: Value| {
            let elem = json!({"Untagged":{"TypeVar":index}});
            let r = json!({"Var":index});
            let item = borrow(&r, &elem, "Shared");
            let iterator = iter(self.iter, &r, &elem);
            let base = if array_owner {
                array(&elem, &length_var(&index))
            } else {
                slice(&elem)
            };
            let shared = borrow(&r, &base, "Shared");
            if next {
                reference(trait_id, &[&iterator, &item])
            } else {
                reference(trait_id, &[&shared, &item, &iterator])
            }
        };
        let binding = template(json!({"Free":0}));
        let d = implementation(self.t, impl_id, &binding)?;
        impl_parameters(d, generics(array_owner, false, false))?;
        let (owner_path, prefix) = path.as_array()?.split_last()?;
        let slot = json!({"TraitMethod":[trait_id,0]});
        let required = &owner.details.get("methods")?[0];
        let target = &d["methods"][0];
        let len = array_owner.then(|| length_var(&json!({"Free":0})));
        let mut args = bindings(&variable(0), &free(0), len);
        let mut concrete = bindings(
            &word(),
            &region(),
            array_owner.then(|| int("Usize", self.elements.len())),
        );
        if f.src
            != json!({"TraitImpl":{"impl_ref":{"id":impl_id,"generics":args},"trait_ref":binding,"item_id":0,"reuses_default":false}})
        {
            return None;
        }
        let types = &binding["generics"]["types"];
        let sig = if next {
            args["regions"] = json!([free(0),{"Var":{"Bound":[0,0]}}]);
            concrete["regions"] = json!([region(), region()]);
            signature(
                &[&borrow(&free(1), &types[0], "Mut")],
                &nominal(self.option, &types[1]),
            )
        } else {
            signature(&[&types[0]], &types[2])
        };
        (owner_path == &json!({"Ident":[method,0]})
            && prefix == d["item_meta"]["name"].as_array()?.as_slice()
            && prefix.last()?["Impl"]["Trait"]["impl_trait"]["Untagged"]["skip_binder"]
                == template(json!({"Bound":[0,0]}))
            && required["kind"] == slot
            && required["skip_binder"]["name"] == method
            && required["skip_binder"]["signature"] == slot_signature
            && target["kind"] == slot
            && target["skip_binder"] == json!({"id":f.def_id,"generics":args})
            && f.signature == sig
            && json!(f.generics) == generics(array_owner, false, next)
            && self.normalized(&call["generics"])? == concrete)
            .then_some(impl_id)
    }

    pub(super) fn enumeration(
        &self,
        adapter: usize,
        enumerate: &Value,
        into: &Value,
        next: &Value,
    ) -> Option<()> {
        let iterator = into_iterator(self.t, into)?;
        adapter_call(self.t, enumerate, iterator, "enumerate", adapter)?;
        let proof = |call: &Value| {
            id(
                &call["generics"]["trait_refs"][0]["skip_binder"]["Untagged"]["kind"]["TraitImpl"]
                    ["id"],
            )
        };
        let slices = proof(enumerate)?;
        let adapter_impl = proof(into)?;
        let target = &self.t.trait_impls.as_ref()?.get(slices)?["methods"][0]["skip_binder"]["id"];
        let slice_method = json!({"kind":{"Fun":target},"generics":{"regions":[region(),region()],"types":[word()],"const_generics":[],"trait_refs":[]}});
        if self.direct(&slice_method, true)? != slices
            || id(&next["kind"]["Fun"])?
                != next_method(
                    self.t,
                    iterator,
                    adapter_impl,
                    self.option,
                    adapter,
                    "enumerate",
                    iterator.def_id,
                )?
        {
            return None;
        }
        for (call, convert, advance) in [
            (enumerate, false, false),
            (into, true, false),
            (next, false, true),
        ] {
            let g = &call["generics"];
            let ty = if convert {
                &g["types"][0]["Untagged"]["Adt"]["generics"]["types"][0]
            } else {
                &g["types"][0]
            };
            let r = &ty["Untagged"]["Adt"]["generics"]["regions"][0];
            if self.normalized(r)? != region() {
                return None;
            }
            let item = borrow(r, &word(), "Shared");
            let it = iter(self.iter, r, &word());
            let tr = reference(iterator.def_id, &[&it, &item]);
            let w = witness(
                json!({"TraitImpl":{"id":slices,"generics":bindings(&word(),r,None)}}),
                &tr,
            );
            let mut args = arguments(&[&it, &item], &[&w]);
            if convert {
                let wrapped = nominal(adapter, &it);
                let pair = enumerated(&item);
                let proof = witness(
                    json!({"TraitImpl":{"id":adapter_impl,"generics":args}}),
                    &reference(iterator.def_id, &[&wrapped, &pair]),
                );
                args = arguments(&[&wrapped, &pair], &[&proof]);
            } else if advance {
                let loan = &g["regions"][0];
                if self.normalized(loan)? != region() {
                    return None;
                }
                args["regions"] = json!([loan]);
            }
            if *g != args {
                return None;
            }
        }
        Some(())
    }
}
