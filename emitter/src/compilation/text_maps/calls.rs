//! Bind inherent calls to their source declaration and the instantiated
//! allocator, Borrow and Ord implementations. Do not admit by method name.
use super::*;
use crate::scalar_core::cleanup_free_call;

pub(super) fn args(types: Vec<Value>) -> Value {
    json!({"regions":[],"types":types,"const_generics":[],"trait_refs":[]})
}
pub(super) fn adt(id: usize, types: Vec<Value>) -> Value {
    json!({"Untagged":{"Adt":{"id":id,"generics":args(types),"builtin":null}}})
}
pub(super) fn word() -> Value {
    json!({"Untagged":{"Scalar":{"Integer":{"Unsigned":"U32"}}}})
}
fn variable(i: usize, bound: bool) -> Value {
    let slot = if bound {
        json!({"Bound":[0,i]})
    } else {
        json!({"Free":i})
    };
    json!({"Untagged":{"TypeVar":slot}})
}
fn borrow(i: usize, ty: Value, kind: &str) -> Value {
    json!({"Untagged":{"Ref":[{"Var":{"Free":i}},ty,kind]}})
}

const BAD: &str = "invalid BTreeMap method or generic arguments";
#[derive(Clone, Copy, PartialEq, Eq)]
pub(super) enum Method {
    New,
    Contains,
    Length,
    Insert,
    Own,
}

fn foreign(m: &l::ItemMeta) -> bool {
    !m.is_local && !m.is_extern && m.opacity == "Foreign"
}

impl Types<'_> {
    fn implementation(
        &self,
        item: &Value,
        clause: &Value,
        index: usize,
        role: &[&str],
        types: Vec<Value>,
    ) -> Result<()> {
        let reference = &item["skip_binder"]["Untagged"];
        let id = reference["kind"]["TraitImpl"]["id"].as_u64().ok_or(BAD)? as usize;
        let trait_id = reference["trait_decl_ref"]["id"].as_u64().ok_or(BAD)? as usize;
        let t = &self.source.translated;
        let implementation = t
            .trait_impls
            .as_ref()
            .and_then(|items| items.get(id))
            .ok_or(BAD)?;
        let decl = t
            .trait_decls
            .get(trait_id)
            .and_then(Option::as_ref)
            .ok_or(BAD)?;
        let expected = json!({"id":trait_id,"generics":args(types)});
        if !foreign(&decl.item_meta)
            || !path(&decl.item_meta.name, role)
            || implementation["def_id"] != id
            || implementation["src"] != "Normal"
            || implementation["item_meta"]["is_local"] != false
            || implementation["item_meta"]["is_extern"] != false
            || implementation["impl_trait"] != expected
            || clause["clause_id"] != index
            || clause["trait_"]["skip_binder"]["id"] != trait_id
            || item
                != &json!({"regions":[],"outlives":[],"skip_binder":{"Untagged":{
                "kind":{"TraitImpl":{"id":id,"generics":args(vec![])}},"trait_decl_ref":expected}}})
        {
            return Err(BAD.into());
        }
        Ok(())
    }

    pub(super) fn method(&self, call: &l::CallStatement, regions: u64) -> Result<Method> {
        use Method::*;
        let l::Function::Regular(target) = &call.call.func;
        let l::FunctionKind::Fun(id) = target.kind;
        let d = nominals::function(self.source, id)?;
        let name = d
            .item_meta
            .name
            .last()
            .and_then(l::PathPart::ident)
            .ok_or(BAD)?;
        if name == "to_owned" && self.text.validate_from_str_call(call, false)? {
            return Ok(Own);
        }
        let [prefix @ .., l::PathPart::Other(implementation), last] = d.item_meta.name.as_slice()
        else {
            return Err(BAD.into());
        };
        if !path(prefix, &PATH[..4])
            || !path(std::slice::from_ref(last), &[name])
            || !foreign(&d.item_meta)
            || d.body != "Opaque"
            || call.call.safety != "Inherit"
        {
            return Err(BAD.into());
        }
        let method = match name {
            "new" => New,
            "contains_key" => Contains,
            "len" => Length,
            "insert" => Insert,
            _ => return Err(format!("foreign Rust call \"{name}\"")),
        };
        let diagnostic = match method {
            Contains => json!("btreemap_contains_key"),
            Insert => json!("btreemap_insert"),
            _ => Value::Null,
        };
        if d.item_meta.diagnostic_item != diagnostic || d.item_meta.lang_item.is_some() {
            return Err(BAD.into());
        }
        let global = adt(self.allocator, vec![]);
        let string = adt(self.string, vec![]);
        let mut keys = vec![string.clone(), word()];
        let mut traits: Vec<(&[&str], Vec<Value>)> = vec![];
        if method != New {
            keys.push(global.clone());
            traits.push((&["core", "alloc", "AllocatorClone"], vec![global.clone()]));
        }
        let view = if method == Contains {
            let mut view = adt(self.view.ok_or(BAD)?, vec![]);
            view["Untagged"]["Adt"]["builtin"] = json!("Str");
            keys.push(view.clone());
            traits.push((
                &["core", "borrow", "Borrow"],
                vec![string.clone(), view.clone()],
            ));
            Some(view)
        } else {
            None
        };
        if matches!(method, Contains | Insert) {
            traits.push((&["core", "cmp", "Ord"], vec![string]));
        }
        if let Some(view) = view {
            traits.push((&["core", "cmp", "Ord"], vec![view]));
        }
        let receiver = |bound| {
            adt(
                self.map,
                vec![
                    variable(0, bound),
                    variable(1, bound),
                    if method == New {
                        global.clone()
                    } else {
                        variable(2, bound)
                    },
                ],
            )
        };
        let map = receiver(false);
        let (inputs, output, arity) = match method {
            New => (vec![], map.clone(), 0),
            Length => (
                vec![borrow(0, map.clone(), "Shared")],
                json!({"Untagged":{"Scalar":{"Integer":{"Unsigned":"Usize"}}}}),
                1,
            ),
            Contains => (
                vec![
                    borrow(0, map.clone(), "Shared"),
                    borrow(1, variable(3, false), "Shared"),
                ],
                json!({"Untagged":{"Scalar":"Bool"}}),
                2,
            ),
            Insert => (
                vec![
                    borrow(0, map.clone(), "Mut"),
                    variable(0, false),
                    variable(1, false),
                ],
                adt(self.option.ok_or(BAD)?, vec![variable(1, false)]),
                1,
            ),
            Own => unreachable!(),
        };
        let g = &target.generics;
        let clauses = d.generics.get("trait_clauses").ok_or(BAD)?;
        let references = g.get("trait_refs").ok_or(BAD)?;
        let body = g.get("regions").ok_or(BAD)?;
        if d.src != json!({"InherentImpl":{"self_ty":map}})
            || implementation["Impl"]["Ty"]["skip_binder"] != receiver(true)
            || implementation["Impl"]["Ty"]["kind"] != "InherentImplBlock"
            || d.signature
                != json!({"is_unsafe":false,"abi":"Rust","is_variadic":false,"inputs":inputs,"output":output})
            || d.generics
                .get("types")
                .is_none_or(|v| v.len() != keys.len())
            || d.generics.get("regions").is_none_or(|v| v.len() != arity)
            || g.len() != 4
            || g.get("types") != Some(&keys)
            || g.get("const_generics").is_none_or(|v| !v.is_empty())
            || body.len() != arity
            || body.iter().any(|x| {
                x["Body"].as_u64().is_none_or(|i| i >= regions)
                    || x.as_object().is_none_or(|o| o.len() != 1)
            })
            || clauses.len() != traits.len()
            || references.len() != traits.len()
        {
            return Err(BAD.into());
        }
        for (i, (role, types)) in traits.into_iter().enumerate() {
            self.implementation(&references[i], &clauses[i], i, role, types)?;
        }
        if method == Insert {
            self.insert_cleanup(call, regions)?;
        } else {
            cleanup_free_call(call)?;
        }
        Ok(method)
    }

    // The only conditional drop on the unwind edge is the exact String
    // moved into insert. No observable destructor or catch can run here.
    fn insert_cleanup(&self, call: &l::CallStatement, regions: u64) -> Result<()> {
        use l::StatementKind as S;
        let [_, l::Operand::Move(key), _] = call.call.args.as_slice() else {
            return Err(BAD.into());
        };
        let l::PlaceKind::Local(slot) = key.kind else {
            return Err(BAD.into());
        };
        let [head, tail @ ..] = call.on_unwind.statements.as_slice() else {
            return Err(BAD.into());
        };
        let S::Drop {
            place,
            fn_ptr,
            kind,
            on_unwind,
        } = &head.kind
        else {
            return Err(BAD.into());
        };
        let body = fn_ptr["generics"]["regions"][0]["Body"]
            .as_u64()
            .ok_or(BAD)?;
        let glue = self.text.standard_destructor(self.source)?;
        let panic = l::generated_destruct::panic_in_cleanup(self.source)?.ok_or(BAD)?;
        let nested: l::Block = serde_json::from_value(on_unwind.clone()).map_err(|_| BAD)?;
        let ends = |a: &[l::Statement]| a.iter().all(|s| matches!(s.kind, S::StorageDead(_)));
        let [prefix @ .., last] = nested.statements.as_slice() else {
            return Err(BAD.into());
        };
        let [rest @ .., resume] = tail else {
            return Err(BAD.into());
        };
        if kind != "Conditional"
            || !matches!(place.kind,l::PlaceKind::Local(id) if id==slot)
            || !self.text.is_string(place.ty.get())
            || body >= regions
            || fn_ptr
                != &json!({"kind":{"Fun":glue},"generics":{"regions":[{"Body":body}],"types":[],"const_generics":[],"trait_refs":[]}})
            || !ends(prefix)
            || !ends(rest)
            || !matches!(resume.kind, S::UnwindResume)
            || !matches!(last.kind, S::UnwindTerminate(_))
            || on_unwind["statements"][prefix.len()]["kind"]["UnwindTerminate"]
                != json!(["InCleanup",{"id":panic,"generics":args(vec![])}])
        {
            return Err(BAD.into());
        }
        Ok(())
    }
}
