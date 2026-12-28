//! Resolve the selected standard implementations including their call-site
//! substitutions. The iterator and its destructor must have no user code.
use super::*;

fn implementation(call: &Value) -> Result<usize> {
    id(&call["generics"]["trait_refs"][0]["skip_binder"]["Untagged"]["kind"]["TraitImpl"]["id"])
}

fn exact(call: &Value, n: usize, generics: &Value) -> bool {
    *call == json!({"kind":{"Fun":n},"generics":generics})
}

fn chars_binders() -> Value {
    let mut params = nominals::binders(false);
    params["regions"] = json!([{"index":0,"name":"'a","variance":"Unknown","mutability":"Unknown","late_bound":false}]);
    params
}

fn step_binders() -> Value {
    let mut params = chars_binders();
    params["regions"] = json!([params["regions"][0],{"index":1,"name":null,"variance":"Covariant","mutability":"Unknown","late_bound":true}]);
    params["outlives"] = json!([{"regions":[],"outlives":[],"skip_binder":[free(0),free(1)]}]);
    params
}

fn check_iterator(owner: &l::TraitDeclaration, witness: &Value, back: bool) -> Result<()> {
    let item = if back {
        "Self_Clause0_Item"
    } else {
        "Self_Item"
    };
    let mut params = nominals::binders(false);
    params["types"] = json!([
        {"index":0,"name":"Self","variance":"Unknown"},
        {"index":1,"name":item,"variance":"Invariant"}
    ]);
    let t = &owner.details;
    if t.get("src") != Some(&json!("Normal"))
        || t.get("is_auto") != Some(&json!(false))
        || t.get("is_unsafe") != Some(&json!(false))
        || t.get("generics") != Some(&params)
        || witness["generics"] != chars_binders()
        || (!back
            && (t.get("implied_clauses") != Some(&json!([]))
                || witness["implied_trait_refs"] != json!([])))
    {
        return Err(DISPATCH.into());
    }
    Ok(())
}

impl Frame<'_> {
    fn inherent(&self, call: &Value, name: &str, owner: &Value, signature: Value) -> Result<()> {
        let (path, diag, mut params) = match name {
            "new" => (
                "alloc::string::impl::new",
                Some("string_new"),
                nominals::binders(false),
            ),
            "push" => ("alloc::string::impl::push", None, nominals::binders(true)),
            "chars" => (
                "core::str::impl::chars",
                Some("str_chars"),
                nominals::binders(true),
            ),
            _ => return Err(DISPATCH.into()),
        };
        if name == "chars" {
            params["regions"][0]["variance"] = json!("Invariant")
        }
        let n = id(&call["kind"]["Fun"])?;
        let t = &self.source.translated;
        let d = t
            .fun_decls
            .get(n)
            .and_then(Option::as_ref)
            .ok_or(DISPATCH)?;
        let path = e::foreign(&d.item_meta, path, None, diag).ok_or(DISPATCH)?;
        e::indexed(t, json!({"Fun":n}), &path).ok_or(DISPATCH)?;
        let formal = nominals::binders(false);
        let generics = if name == "new" {
            args(json!([]))
        } else {
            args(json!([body()]))
        };
        if d.def_id != n
            || d.body != "Opaque"
            || d.signature != signature
            || json!(d.generics) != params
            || d.src != json!({"InherentImpl":{"self_ty":owner}})
            || !exact(call, n, &generics)
            || path[2]
                != json!({"Impl":{"Ty":{"params":formal,"skip_binder":owner,"kind":"InherentImplBlock"}}})
        {
            return Err(DISPATCH.into());
        }
        Ok(())
    }

    pub(super) fn collection(&self, call: &Value, init: bool) -> Result<()> {
        if self.output == VEC {
            let statement: l::CallStatement =
                serde_json::from_value(call.clone()).map_err(|_| ACTION)?;
            let ok = if init {
                self.vectors.matches_new_call(&statement)?
            } else {
                self.vectors.validate_push_call(&statement)?
            };
            return ok.then_some(()).ok_or_else(|| DISPATCH.into());
        }
        let ty = self.ty(self.owner);
        self.check(self.output == Type::String)?;
        if init {
            self.inherent(func(call), "new", ty, e::signature(&[], ty))
        } else {
            self.inherent(
                func(call),
                "push",
                ty,
                e::signature(&[&borrow(ty, free(0), "Mut"), &char_ty()], &unit()),
            )
        }
    }

    // DoubleEndedIterator inherits Iterator. Resolve the concrete forward
    // implementation and its next slot too, even for a reverse-only root.
    fn check_forward_step(
        &self,
        owner: &l::TraitDeclaration,
        witness: &Value,
        adt: usize,
        opt: usize,
    ) -> Result<()> {
        let clauses = owner
            .details
            .get("implied_clauses")
            .and_then(Value::as_array)
            .ok_or(DISPATCH)?;
        let [clause] = clauses.as_slice() else {
            return Err(DISPATCH.into());
        };
        let forward = id(&clause["trait_"]["skip_binder"]["id"]).map_err(|_| DISPATCH)?;
        let iterator = e::checked_trait(
            &self.source.translated,
            forward,
            "core::iter::traits::iterator::Iterator",
            Some("Iterator"),
            "Iterator",
        )
        .ok_or(DISPATCH)?;
        let required = e::reference(forward, &[&e::variable(0), &e::variable(1)]);
        let refs = &witness["implied_trait_refs"];
        let imp = id(&refs[0]["skip_binder"]["Untagged"]["kind"]["TraitImpl"]["id"])
            .map_err(|_| DISPATCH)?;
        let actual = e::reference(forward, &[&char_type(adt, free(0)), &char_ty()]);
        let proof = e::witness(
            json!({"TraitImpl":{"id":imp,"generics":args(json!(["Erased"]))}}),
            &actual,
        );
        if clause["clause_id"] != 0
            || clause["origin"] != "WhereClauseOnTrait"
            || clause["trait_"] != json!({"regions":[],"outlives":[],"skip_binder":required})
            || *refs != json!([proof])
        {
            return Err(DISPATCH.into());
        }
        self.chars_next(iterator, imp, adt, opt, false)?;
        Ok(())
    }

    fn chars_next(
        &self,
        iterator: &l::TraitDeclaration,
        impl_id: usize,
        adt: usize,
        opt: usize,
        back: bool,
    ) -> Result<usize> {
        let t = &self.source.translated;
        let formal = char_type(adt, free(0));
        let binding = e::reference(iterator.def_id, &[&formal, &char_ty()]);
        let witness = e::implementation(t, impl_id, &binding).ok_or(DISPATCH)?;
        check_iterator(iterator, witness, back)?;
        if back {
            self.check_forward_step(iterator, witness, adt, opt)?;
        }
        let method = &witness["methods"][0];
        let target = &method["skip_binder"];
        let n = id(&target["id"])?;
        let (d, path) = e::function(
            t,
            &json!({"kind":{"Fun":n}}),
            if back {
                "core::str::iter::impl::next_back"
            } else {
                "core::str::iter::impl::next"
            },
            None,
        )
        .ok_or(DISPATCH)?;
        let slot = iterator
            .details
            .get("methods")
            .and_then(|s| s.get(0))
            .ok_or(DISPATCH)?;
        let mut slot_binders = nominals::binders(true);
        slot_binders["outlives"] = json!([{"regions":[],"outlives":[],"skip_binder":[{"Llo":e::variable(0)},{"Var":{"Bound":[1,0]}}]}]);
        let meta = serde_json::from_value(slot["skip_binder"]["item_meta"].clone())
            .map_err(|_| DISPATCH)?;
        let (slot_name, lang) = if back {
            (
                "core::iter::traits::double_ended::DoubleEndedIterator::next_back",
                None,
            )
        } else {
            (
                "core::iter::traits::iterator::Iterator::next",
                Some("IteratorNext"),
            )
        };
        e::foreign(&meta, slot_name, lang, None).ok_or(DISPATCH)?;
        let key = json!({"TraitMethod":[iterator.def_id,0]});
        let late = json!({"Var":{"Bound":[0,0]}});
        let method_sig = e::signature(
            &[&borrow(&e::variable(0), late.clone(), "Mut")],
            &e::nominal(opt, &e::variable(1)),
        );
        let imp = json!({"id":impl_id,"generics":args(json!([free(0)]))});
        if method["kind"] != key
            || method["params"] != nominals::binders(true)
            || slot["params"] != slot_binders
            || slot["skip_binder"].get("default") != Some(&Value::Null)
            || json!(d.generics) != step_binders()
            || slot["kind"] != key
            || slot["skip_binder"]["name"] != if back { "next_back" } else { "next" }
            || slot["skip_binder"]["signature"] != method_sig
            || target["generics"] != args(json!([free(0), late]))
            || path[3] != witness["item_meta"]["name"][3]
            || d.signature
                != e::signature(
                    &[&borrow(&formal, free(1), "Mut")],
                    &e::nominal(opt, &char_ty()),
                )
            || d.src
                != json!({"TraitImpl":{"impl_ref":imp,"trait_ref":binding,"item_id":0,"reuses_default":false}})
        {
            return Err(DISPATCH.into());
        }
        Ok(n)
    }

    fn chars(&self, ty: &Value, chars: &Value) -> Result<usize> {
        let t = &self.source.translated;
        let adt = id(&ty["Untagged"]["Adt"]["id"])?;
        let d = t
            .type_decls
            .get(adt)
            .and_then(Option::as_ref)
            .ok_or(DISPATCH)?;
        let path =
            e::foreign(&d.item_meta, "core::str::iter::Chars", None, None).ok_or(DISPATCH)?;
        e::indexed(t, json!({"Type":adt}), &path).ok_or(DISPATCH)?;
        let mut params = nominals::binders(false);
        params["regions"] = json!([{"index":0,"name":"'a","variance":"Covariant","mutability":"Shared","late_bound":false}]);
        if d.def_id != adt
            || d.ptr_metadata != "None"
            || d.src != "Normal"
            || d.kind != "Opaque"
            || json!(d.generics) != params
            || *ty != char_type(adt, body())
        {
            return Err(DISPATCH.into());
        }
        let view = &self.ty(1)["Untagged"]["Ref"][1];
        self.inherent(
            chars,
            "chars",
            view,
            e::signature(
                &[&borrow(view, free(0), "Shared")],
                &char_type(adt, free(0)),
            ),
        )?;
        Ok(adt)
    }

    pub(super) fn peek_cursor(
        &self,
        cursor: usize,
        option: usize,
        chars: &Value,
        step: &Value,
    ) -> Result<bool> {
        let t = &self.source.translated;
        let adt = self.chars(self.ty(cursor), chars)?;
        let opt = l::option_schema::identify(self.source)?.ok_or(DISPATCH)?;
        self.check(self.ty(option) == &e::nominal(opt, &char_ty()))?;
        let n = id(&step["kind"]["Fun"])?;
        let d = t
            .fun_decls
            .get(n)
            .and_then(Option::as_ref)
            .ok_or(DISPATCH)?;
        let data = &d.src["TraitImpl"];
        let owner = id(&data["trait_ref"]["id"])?;
        let imp = id(&data["impl_ref"]["id"])?;
        let back = d.item_meta.name.last().and_then(l::PathPart::ident) == Some("next_back");
        let iterator = if back {
            e::checked_trait(
                t,
                owner,
                "core::iter::traits::double_ended::DoubleEndedIterator",
                None,
                "DoubleEndedIterator",
            )
        } else {
            e::checked_trait(
                t,
                owner,
                "core::iter::traits::iterator::Iterator",
                Some("Iterator"),
                "Iterator",
            )
        }
        .ok_or(DISPATCH)?;
        if self.chars_next(iterator, imp, adt, opt, back)? != n
            || !exact(step, n, &args(json!([body(), body()])))
        {
            return Err(DISPATCH.into());
        }
        Ok(back)
    }

    pub(super) fn peek_predicate(&self, target: &Value) -> Result<bool> {
        let opt = l::option_schema::identify(self.source)?.ok_or(DISPATCH)?;
        let n = id(&target["kind"]["Fun"])?;
        let mut substitutions = args(json!([body()]));
        substitutions["types"] = json!([char_ty()]);
        self.check(exact(target, n, &substitutions))?;
        crate::scalar_core::sum_methods::predicate(&self.source.translated, n, opt)?
            .ok_or_else(|| DISPATCH.into())
    }

    pub(super) fn peek_unwrap(&self, target: &Value, arg: usize, fallback: bool) -> Result<()> {
        let adt = serde_json::from_value(self.ty(arg)["Untagged"]["Adt"].clone())
            .map_err(|_| DISPATCH)?;
        let method = serde_json::from_value(target.clone()).map_err(|_| DISPATCH)?;
        if !crate::scalar_core::sum_methods::option_extract(
            &self.source.translated,
            &method,
            &adt,
            fallback,
        ) {
            return Err(DISPATCH.into());
        }
        Ok(())
    }

    pub(super) fn count(&self, cursor: usize, chars: &Value, call: &Value) -> Result<()> {
        let t = &self.source.translated;
        let adt = self.chars(self.ty(cursor), chars)?;
        let (d, path) =
            e::function(t, call, "core::str::iter::impl::count", None).ok_or(DISPATCH)?;
        let data = &d.src["TraitImpl"];
        let owner = id(&data["trait_ref"]["id"])?;
        let imp = id(&data["impl_ref"]["id"])?;
        let i = id(&data["item_id"])?;
        let iterator = e::checked_trait(
            t,
            owner,
            "core::iter::traits::iterator::Iterator",
            Some("Iterator"),
            "Iterator",
        )
        .ok_or(DISPATCH)?;
        let formal = char_type(adt, free(0));
        let binding = e::reference(owner, &[&formal, &char_ty()]);
        let witness = e::implementation(t, imp, &binding).ok_or(DISPATCH)?;
        check_iterator(iterator, witness, false)?;
        let method = &witness["methods"][i];
        let slot = iterator
            .details
            .get("methods")
            .and_then(|s| s.get(i))
            .ok_or(DISPATCH)?;
        let key = json!({"TraitMethod":[owner,i]});
        let params = chars_binders();
        if method["kind"] != key
            || slot["kind"] != key
            || slot["skip_binder"]["name"] != "count"
            || slot["skip_binder"]["signature"]
                != e::signature(&[&e::variable(0)], &e::usize_type())
            || method["skip_binder"] != json!({"id":d.def_id,"generics":args(json!([free(0)]))})
            || path[3] != witness["item_meta"]["name"][3]
            || json!(d.generics) != params
            || d.signature != e::signature(&[&formal], &e::usize_type())
            || d.src
                != json!({"TraitImpl":{"impl_ref":{"id":imp,"generics":args(json!([free(0)]))},"trait_ref":binding,"item_id":i,"reuses_default":false}})
            || !exact(call, d.def_id, &args(json!([body()])))
        {
            return Err(DISPATCH.into());
        }
        Ok(())
    }

    pub(super) fn iterator(
        &self,
        iter: usize,
        item: usize,
        chars: &Value,
        adapter: Option<&Value>,
        into: &Value,
        next: &Value,
    ) -> Result<()> {
        let t = &self.source.translated;
        let ty = self.ty(iter - 2);
        let adt = self.chars(ty, chars)?;
        let opt = l::option_schema::identify(self.source)?.ok_or(DISPATCH)?;
        let iterator = e::into_iterator(t, into).ok_or(DISPATCH)?;
        let owner = iterator.def_id;
        let raw = implementation(adapter.unwrap_or(into))?;
        let next_id = self.chars_next(iterator, raw, adt, opt, false)?;
        let proof = e::witness(
            json!({"TraitImpl":{"id":raw,"generics":args(json!([body()]))}}),
            &e::reference(owner, &[ty, &char_ty()]),
        );
        let mut base = e::arguments(&[ty, &char_ty()], &[&proof]);
        let (substitutions, expected, regions, payload) = if let Some(adapter) = adapter {
            let cursor = self.ty(iter);
            let adt = e::adapter_type(t, cursor, "enumerate").ok_or(DISPATCH)?;
            e::adapter_call(t, adapter, iterator, "enumerate", adt).ok_or(DISPATCH)?;
            self.check(
                exact(adapter, id(&adapter["kind"]["Fun"])?, &base)
                    && cursor == &e::nominal(adt, ty),
            )?;
            let imp = implementation(into)?;
            let target =
                e::next_method(t, iterator, imp, opt, adt, "enumerate", owner).ok_or(DISPATCH)?;
            let item = e::enumerated(&char_ty());
            let proof = e::witness(
                json!({"TraitImpl":{"id":imp,"generics":base}}),
                &e::reference(owner, &[cursor, &item]),
            );
            base["regions"] = json!([body()]);
            (
                e::arguments(&[cursor, &item], &[&proof]),
                target,
                base,
                item,
            )
        } else {
            (base, next_id, args(json!([body(), body()])), char_ty())
        };
        if !exact(into, id(&into["kind"]["Fun"])?, &substitutions)
            || !exact(next, expected, &regions)
            || self.ty(item) != &e::nominal(opt, &payload)
        {
            return Err(DISPATCH.into());
        }
        Ok(())
    }

    pub(super) fn release(&self, k: &Value, nested: bool) -> Result<()> {
        let drop = &k["Drop"];
        let ptr = &drop["fn_ptr"];
        let ok = match self.output {
            Type::String => {
                *ptr == json!({"kind":{"Fun":self.text.standard_destructor(self.source)?},"generics":args(json!([body()]))})
            }
            VEC => self.vectors.validate_drop_metadata(
                &serde_json::from_value(self.place(self.owner)).map_err(|_| CLEANUP)?,
                ptr,
                &drop["kind"],
            )?,
            _ => false,
        };
        if !ok
            || *k
                != json!({"Drop":{"place":self.place(self.owner),"kind":"Conditional","fn_ptr":ptr,"on_unwind":drop["on_unwind"]}})
        {
            return Err(CLEANUP.into());
        }
        self.tail(&block(&drop["on_unwind"])?, nested)
    }

    fn tail(&self, steps: &[&Value], nested: bool) -> Result<()> {
        let (end, rest) = steps.split_last().ok_or(CLEANUP)?;
        let term = if nested {
            let panic = l::generated_destruct::panic_in_cleanup(self.source)?.ok_or(CLEANUP)?;
            json!({"UnwindTerminate":["InCleanup",{"id":panic,"generics":args(json!([]))}]})
        } else {
            json!("UnwindResume")
        };
        if **end != term
            || rest.len() != self.scratch.len() + self.owner - 1
            || !rest
                .iter()
                .zip(
                    self.scratch
                        .iter()
                        .rev()
                        .copied()
                        .chain((1..self.owner).rev()),
                )
                .all(|(k, i)| **k == json!({"StorageDead":i}))
        {
            return Err(CLEANUP.into());
        }
        Ok(())
    }

    pub(super) fn cleanup(&self, b: &Value, initialized: bool) -> Result<()> {
        let steps = block(b)?;
        let mut tail = steps.as_slice();
        if initialized && matches!(self.output, Type::String | VEC) {
            let (drop, rest) = tail.split_first().ok_or(CLEANUP)?;
            self.release(drop, true)?;
            tail = rest;
        }
        self.tail(tail, false)
    }
}
