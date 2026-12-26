//! The borrowed environment may only be used through its built-in FnMut
//! implementation. The trait, implementation slot and actual RustCall body
//! all have to name this same closure and the same argument tuple.
use super::*;

fn call_signature(receiver: &Value, args: &Value, result: &Value) -> Value {
    let mut sig = signature(&[receiver, args], result);
    sig["abi"] = json!("RustCall");
    sig
}
fn region_parameters(n: usize) -> Value {
    let mut params = empty();
    let regions = (0..n)
        .map(|i| anonymous(i, if i == 0 { "Covariant" } else { "Unknown" }))
        .collect::<Vec<_>>();
    params["regions"] = json!(regions);
    params
}
fn outlives(long: Value, short: Value) -> Value {
    json!({"regions":[],"outlives":[],"skip_binder":[long,short]})
}

pub(super) fn anonymous(index: usize, variance: &str) -> Value {
    let mut r = lifetime(index, variance, false);
    r["name"] = Value::Null;
    r
}

fn link<'a>(t: &'a l::Translated, id: usize, params: &Value) -> Option<&'a Value> {
    let table = t.trait_impls.as_ref()?;
    let imp = table.get(id)?;
    indexed(t, json!({"TraitImpl":id}), &imp["item_meta"]["name"])?;
    (table.iter().filter(|d| d["def_id"] == id).count() == 1
        && imp["def_id"] == id
        && imp["src"] == "Builtin"
        && imp["is_negative"] == false
        && imp["is_unsafe"] == false
        && imp["item_meta"]["is_local"] == true
        && imp["item_meta"]["is_extern"] == false
        && imp["item_meta"]["opacity"] == "Transparent"
        && &imp["generics"] == params)
        .then_some(imp)
}
fn path_matches(meta: &l::ItemMeta, path: &[Value]) -> bool {
    meta.name.len() == path.len()
        && meta.name.iter().zip(path).all(|(n, want)| match n {
            l::PathPart::Ident { ident: (name, i) } => *want == json!({"Ident":[name,i]}),
            l::PathPart::Other(part) => part == want,
            _ => n.closure() && *want == json!({"Builtin":["Closure",0]}),
        })
}

impl<'a> Plan<'a> {
    fn check_trait(&self) -> Option<()> {
        let t = &self.source.translated;
        let d = authority::language_trait(t, self.callable, "core::ops::function::FnMut", "FnMut")?;
        let [slot] = d.details.get("methods")?.as_array()?.as_slice() else {
            return None;
        };
        let mut params = empty();
        params["regions"] = json!([lifetime(0, "Covariant", true)]);
        params["outlives"] =
            json!([{"regions":[],"outlives":[],"skip_binder":[{"Llo":variable(0)},bound(1,0)]}]);
        let receiver = borrow(&bound(0, 0), &variable(0), "Mut");
        (slot["params"] == params
            && slot["kind"] == json!({"TraitMethod":[self.callable,0]})
            && slot["skip_binder"]["name"] == "call_mut"
            && slot["skip_binder"].get("default") == Some(&Value::Null)
            && slot["skip_binder"]["signature"]
                == call_signature(&receiver, &variable(1), &variable(2)))
        .then_some(())
    }

    // Filter borrows the item again. Its additional lifetime is bound on
    // the closure signature, then instantiated separately for each call.
    fn closure_source(&self, method: usize, once: usize) -> Value {
        let mut args = (0..self.region_count()).map(free).collect::<Vec<_>>();
        let mut body = args.clone();
        let mut binders = vec![];
        let inputs = if self.consumer == Consumer::FilterCount {
            args.push(bound(0, 0));
            body.push(json!("Erased"));
            binders.push(anonymous(0, "Covariant"));
            vec![shared(&bound(0, 0), &shared(&free(1), &byte()))]
        } else {
            self.inputs(&free(1))
        };
        body.push(json!("Erased"));
        let bind = |id| json!({"regions":binders,"outlives":[],"skip_binder":{"id":id,"generics":lifetimes(&args)}});
        let sig = signature(&inputs.iter().collect::<Vec<_>>(), &self.consumer.result());
        json!({"Closure":{"info":{"kind":"FnMut","closure_body":{"id":method,"generics":lifetimes(&body)},
            "fn_once_impl":bind(once),"fn_mut_impl":bind(self.implementation),"fn_impl":null,
            "signature":{"regions":binders,"outlives":[],"skip_binder":sig}}}})
    }

    fn impl_binders(&self, in_path: bool) -> Option<Value> {
        let n = self.region_count();
        let mut params = region_parameters(n);
        if self.consumer == Consumer::FilterCount {
            params["regions"]
                .as_array_mut()?
                .push(lifetime(n, "Covariant", true));
            let region = |i| if in_path { bound(1, i) } else { free(i) };
            params["outlives"] = json!([outlives(region(1), region(n))]);
        }
        Some(params)
    }

    // In the RustCall body, the extra lifetime is free. The inner byte
    // reference must outlive it. The mutable receiver is bound last.
    fn callback_binders(&self, receiver: usize) -> Option<(Value, Value)> {
        let n = self.region_count();
        let mut params = region_parameters(n);
        let mut required = (0..n)
            .map(|i| outlives(free(i), free(receiver)))
            .collect::<Vec<_>>();
        let inputs = if self.consumer == Consumer::FilterCount {
            params["regions"]
                .as_array_mut()?
                .push(anonymous(n, "Covariant"));
            required.push(outlives(free(1), free(n)));
            tuple(self.tuple, &[&shared(&free(n), &shared(&free(1), &byte()))])
        } else {
            self.bundle(&free(1))
        };
        params["regions"]
            .as_array_mut()?
            .push(lifetime(receiver, "Covariant", true));
        params["outlives"] = json!(required);
        Some((params, inputs))
    }

    pub(super) fn closure_body(&self, root: &[Value]) -> Option<&'a l::Declaration> {
        let t = &self.source.translated;
        self.check_trait()?;
        let n = self.region_count();
        let ty = t.type_decls.get(self.env)?.as_ref()?;
        let mut path = root.to_vec();
        path.push(json!({"Builtin":["Closure",0]}));
        indexed(t, json!({"Type":self.env}), &json!(path))?;
        let fields = ty.kind["Struct"].as_array()?;
        if fields.len() != self.capture.count() {
            return None;
        }
        for (i, field) in fields.iter().enumerate() {
            if field["name"] != format!("_{i}")
                || field["is_positional"] != true
                || field["ty"] != shared(&free(n - fields.len() + i), &self.capture.ty()?)
            {
                return None;
            }
        }
        let info = &ty.src["Closure"]["info"];
        let method = id(&info["closure_body"]["id"])?;
        let once = id(&info["fn_once_impl"]["skip_binder"]["id"])?;
        let filter = self.consumer == Consumer::FilterCount;
        let receiver_index = n + usize::from(filter);
        let free_args = (0..receiver_index).map(free).collect::<Vec<_>>();
        let bound_args = (0..receiver_index).map(|i| bound(0, i)).collect::<Vec<_>>();
        let args = lifetimes(&free_args);
        let body_args = |r| {
            let mut inputs = free_args.clone();
            inputs.push(r);
            lifetimes(&inputs)
        };
        if ty.def_id != self.env
            || t.type_decls
                .iter()
                .flatten()
                .filter(|d| d.def_id == self.env)
                .count()
                != 1
            || !ty.item_meta.is_local
            || ty.item_meta.is_extern
            || ty.item_meta.opacity != "Transparent"
            || !path_matches(&ty.item_meta, &path)
            || json!(ty.generics) != region_parameters(n)
            || ty.ptr_metadata != "None"
            || ty.kind != json!({"Struct":fields})
            || ty.src != self.closure_source(method, once)
        {
            return None;
        }
        let impl_params = self.impl_binders(false)?;
        let path_params = self.impl_binders(true)?;
        let imp = link(t, self.implementation, &impl_params)?;
        let supertrait = link(t, once, &impl_params)?;
        let once_id = id(&supertrait["impl_trait"]["id"])?;
        authority::language_trait(t, once_id, "core::ops::function::FnOnce", "FnOnce")?;
        let mut method_params = empty();
        method_params["regions"] = json!([lifetime(0, "Covariant", true)]);
        let method_ref = |kind, regions: &[Value]| {
            if filter {
                self.filter_method(kind, &regions[..n], &regions[n])
            } else {
                self.method(kind, regions)
            }
        };
        let trait_ref = method_ref(self.callable, &free_args);
        let once_ref = method_ref(once_id, &free_args);
        let mut prefix = root.to_vec();
        prefix.push(json!({"Impl":{"Trait":{"impl_id":self.implementation,"is_negative":false,"impl_trait":{"Untagged":{
            "params":path_params,"skip_binder":method_ref(self.callable,&bound_args),"kind":"TraitImplBlock"}}}}}));
        if imp["item_meta"]["name"] != json!(prefix)
            || imp["impl_trait"] != trait_ref
            || supertrait["impl_trait"] != once_ref
            || imp["implied_trait_refs"]
                != json!([witness(
                    json!({"TraitImpl":{"id":once,"generics":args}}),
                    &once_ref
                )])
            || imp["methods"]
                != json!([{"params":method_params,"skip_binder":{"id":method,"generics":body_args(bound(0,0))},
            "kind":{"TraitMethod":[self.callable,0]}}])
        {
            return None;
        }
        let body = t.fun_decls.get(method)?.as_ref()?;
        prefix.push(json!({"Ident":["call_mut",0]}));
        indexed(t, json!({"Fun":method}), &json!(prefix))?;
        let (params, tuple_input) = self.callback_binders(receiver_index)?;
        let receiver = borrow(
            &free(receiver_index),
            &closure(self.env, &free_args[..n]),
            "Mut",
        );
        (body.def_id == method
            && std::ptr::eq(nominals::function(self.source, method).ok()?, body)
            && nominals::closed_local(body)
            && !body.item_meta.attr_info.public
            && path_matches(&body.item_meta, &prefix)
            && body.src
                == json!({"TraitImpl":{"impl_ref":{"id":self.implementation,"generics":args},
                "trait_ref":trait_ref,"item_id":0,"reuses_default":false}})
            && json!(body.generics) == params
            && body.signature == call_signature(&receiver, &tuple_input, &self.consumer.result()))
        .then_some(body)
    }
}
