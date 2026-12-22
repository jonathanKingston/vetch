//! Check the nominal types, dispatch slots and concrete Step evidence. A
//! call named `next` need not have the semantics of a standard integer range.
use super::{Range, id, l};
use serde_json::{Value, json};

pub(crate) fn arguments(types: &[&Value], refs: &[&Value]) -> Value {
    json!({"regions":[], "types":types, "const_generics":[], "trait_refs":refs})
}

pub(crate) fn reference(id: usize, types: &[&Value]) -> Value {
    json!({"id":id, "generics":arguments(types,&[])})
}

pub(crate) fn witness(kind: Value, decl: &Value) -> Value {
    json!({"regions":[], "outlives":[], "skip_binder":{"Untagged":{
        "kind":kind, "trait_decl_ref":decl
    }}})
}

pub(crate) fn nominal(id: usize, elem: &Value) -> Value {
    json!({"Untagged":{"Adt":{"id":id, "generics":arguments(&[elem],&[]), "builtin":null}}})
}

pub(crate) fn variable(i: usize) -> Value {
    json!({"Untagged":{"TypeVar":{"Free":i}}})
}

pub(crate) fn signature(inputs: &[&Value], result: &Value) -> Value {
    json!({"is_unsafe":false,"is_variadic":false,"abi":"Rust","inputs":inputs,"output":result})
}

pub(crate) fn foreign(
    meta: &l::ItemMeta,
    path: &str,
    lang: Option<&str>,
    diag: Option<&str>,
) -> Option<Value> {
    if meta.is_local
        || meta.is_extern
        || !meta.attr_info.public
        || meta.opacity != "Foreign"
        || meta.lang_item.as_deref() != lang
        || meta.diagnostic_item != json!(diag)
        || meta.name.len() != path.split("::").count()
    {
        return None;
    }
    let parts = meta
        .name
        .iter()
        .zip(path.split("::"))
        .map(|(p, n)| match p {
            l::PathPart::Ident { ident: (name, i) } if name == n && i == 0 => {
                Some(json!({"Ident":[n,0]}))
            }
            l::PathPart::Other(binder) if n == "impl" => Some(binder.clone()),
            _ => None,
        })
        .collect::<Option<Vec<_>>>()?;
    Some(Value::Array(parts))
}

pub(crate) fn indexed(t: &l::Translated, key: Value, path: &Value) -> Option<()> {
    let mut names = t
        .item_names
        .as_array()?
        .iter()
        .filter(|e| e["key"] == key || &e["value"] == path);
    let entry = names.next()?;
    (entry["key"] == key && &entry["value"] == path && names.next().is_none()).then_some(())
}

fn type_parameters(name: &str, variance: &str) -> Value {
    json!({"regions":[], "types":[{"index":0,"name":name,"variance":variance}],
        "trait_clauses":[], "outlives":[], "const_generics":[], "trait_type_constraints":[]})
}

impl Range {
    pub(super) fn identify(source: &l::Source, ty: &Value) -> Option<Self> {
        let t = &source.translated;
        let adt = &ty["Untagged"]["Adt"];
        let range_id = id(&adt["id"])?;
        let elem = &adt["generics"]["types"][0];
        let integer = &elem["Untagged"]["Scalar"]["Integer"];
        let one = match integer["Unsigned"].as_str() {
            Some(width @ ("U8" | "U32" | "U64" | "Usize"))
                if integer == &json!({"Unsigned":width}) =>
            {
                json!({"Unsigned":[width,"1"]})
            }
            _ if integer == &json!({"Signed":"I32"}) => json!({"Signed":["I32","1"]}),
            _ => return None,
        };
        if elem != &json!({"Untagged":{"Scalar":{"Integer":integer}}})
            || ty != &nominal(range_id, elem)
        {
            return None;
        }
        let decl = t.type_decls.get(range_id)?.as_ref()?;
        let (inclusive, name, lang) = match decl.item_meta.lang_item.as_deref()? {
            "Range" => (false, "core::ops::range::Range", "Range"),
            "RangeInclusiveStruct" => (
                true,
                "core::ops::range::RangeInclusive",
                "RangeInclusiveStruct",
            ),
            _ => return None,
        };
        let path = foreign(&decl.item_meta, name, Some(lang), None)?;
        indexed(t, json!({"Type":range_id}), &path)?;
        if decl.def_id != range_id
            || decl.src != "Normal"
            || decl.ptr_metadata != "None"
            || json!(decl.generics) != type_parameters("Idx", "Covariant")
        {
            return None;
        }
        if inclusive {
            (decl.kind == "Opaque").then_some(())?;
        } else {
            let fields = decl.kind["Struct"].as_array()?;
            (fields.len() == 2
                && fields.iter().zip(["start", "end"]).all(|(field, n)| {
                    field["name"] == n
                        && field["is_positional"] == false
                        && field["ty"] == variable(0)
                }))
            .then_some(())?;
        }
        let option_id = l::option_schema::identify(source).ok()??;
        let option = t.type_decls.get(option_id)?.as_ref()?;
        let path = foreign(
            &option.item_meta,
            "core::option::Option",
            Some("Option"),
            Some("Option"),
        )?;
        indexed(t, json!({"Type":option_id}), &path)?;
        (option.def_id == option_id).then_some(Self {
            range_id,
            option_id,
            inclusive,
            one,
            ty: ty.clone(),
            elem: elem.clone(),
        })
    }

    pub(super) fn constructor(&self, t: &l::Translated, call: &Value) -> Option<()> {
        let (decl, path) = function(
            t,
            call,
            "core::ops::range::impl::new",
            Some("RangeInclusiveNew"),
        )?;
        let var = variable(0);
        let generic = nominal(self.range_id, &var);
        let bound = nominal(
            self.range_id,
            &json!({"Untagged":{"TypeVar":{"Bound":[0,0]}}}),
        );
        let params = type_parameters("Idx", "Unknown");
        (call["generics"]==arguments(&[&self.elem],&[]) && json!(decl.generics)==params
            && path[3]==json!({"Impl":{"Ty":{"params":params,"skip_binder":bound,"kind":"InherentImplBlock"}}})
            && decl.src==json!({"InherentImpl":{"self_ty":generic}})
            && decl.signature==signature(&[&var,&var],&generic)).then_some(())
    }

    // Walk the evidence from the concrete Step impl outward, checking both
    // the type and the implementation selected at every adapter boundary.
    pub(super) fn iterator(
        &self,
        t: &l::Translated,
        adapters: &[super::Adapter],
        into: &Value,
        next: &Value,
        region: &Value,
    ) -> Option<()> {
        let iterator = into_iterator(t, into)?;
        let owner = iterator.def_id;
        let incoming = |index: usize| -> &Value {
            let call = adapters.get(index).map_or(into, |a| &a.call);
            &call["generics"]["trait_refs"][0]
        };
        let mut proof = incoming(0);
        let step = &implementation_data(proof)["generics"]["trait_refs"][0];
        let step_trait = id(&step["skip_binder"]["Untagged"]["trait_decl_ref"]["id"])?;
        let step_impl = id(&implementation_data(step)["id"])?;
        checked_trait(t, step_trait, "core::iter::range::Step", None, "range_step")?;
        let binding = reference(step_trait, &[&self.elem]);
        let d = implementation(t, step_impl, &binding)?;
        let path = &d["item_meta"]["name"];
        (path.as_array()?.len() == 4
            && path[0] == json!({"Ident":["core",0]})
            && path[1] == json!({"Ident":["iter",0]})
            && path[2] == json!({"Ident":["range",0]})
            && path[3]["Impl"]["Trait"]["impl_trait"]["Untagged"]["skip_binder"] == binding
            && *step == witness(json!({"TraitImpl":reference(step_impl,&[])}), &binding))
        .then_some(())?;
        let mut generics = arguments(&[&self.elem], &[step]);
        let mut ty = &self.ty;
        let mut item = self.elem.clone();
        let mut method = next_method(
            t,
            iterator,
            concrete(proof, &generics, owner, ty, &item)?,
            self.option_id,
            self.range_id,
            "range",
            step_trait,
        )?;
        for (i, stage) in adapters.iter().enumerate() {
            adapter_call(t, &stage.call, iterator, stage.name, stage.id)?;
            let expects = &stage.call["generics"];
            let (required, inner) = if stage.name == "rev" {
                let back = &expects["trait_refs"][1];
                let n = id(&back["skip_binder"]["Untagged"]["trait_decl_ref"]["id"])?;
                let double = checked_trait(
                    t,
                    n,
                    "core::iter::traits::double_ended::DoubleEndedIterator",
                    None,
                    "DoubleEndedIterator",
                )?;
                let impl_id = concrete(back, &generics, n, ty, &item)?;
                next_method(
                    t,
                    double,
                    impl_id,
                    self.option_id,
                    self.range_id,
                    "back",
                    step_trait,
                )?;
                (*expects == arguments(&[ty, &item, &item], &[proof, back])).then_some(())?;
                (n, back)
            } else {
                (*expects == arguments(&[ty, &item], &[proof])).then_some(())?;
                (owner, proof)
            };
            generics = arguments(&[ty, &item], &[inner]);
            ty = &stage.ty;
            if stage.name == "enumerate" {
                item = enumerated(&item);
            }
            proof = incoming(i + 1);
            let impl_id = concrete(proof, &generics, owner, ty, &item)?;
            method = next_method(
                t,
                iterator,
                impl_id,
                self.option_id,
                stage.id,
                stage.name,
                required,
            )?;
        }
        generics["regions"] = json!([region]);
        (next["kind"]["Fun"] == method
            && next["generics"] == generics
            && into["generics"] == arguments(&[ty, &item], &[proof]))
        .then_some(())
    }
}

fn implementation_data(proof: &Value) -> &Value {
    &proof["skip_binder"]["Untagged"]["kind"]["TraitImpl"]
}

fn concrete(
    proof: &Value,
    generics: &Value,
    owner: usize,
    ty: &Value,
    item: &Value,
) -> Option<usize> {
    let n = id(&implementation_data(proof)["id"])?;
    let expected = witness(
        json!({"TraitImpl":{"id":n,"generics":generics}}),
        &reference(owner, &[ty, item]),
    );
    (proof == &expected).then_some(n)
}

pub(crate) fn function<'a>(
    t: &'a l::Translated,
    call: &Value,
    path: &str,
    lang: Option<&str>,
) -> Option<(&'a l::Declaration, Value)> {
    let n = id(&call["kind"]["Fun"])?;
    let f = t.fun_decls.get(n)?.as_ref()?;
    let diag = match path {
        "core::slice::impl::iter" => Some("slice_iter"),
        "core::iter::traits::iterator::Iterator::enumerate" => Some("enumerate_method"),
        "core::iter::traits::iterator::Iterator::step_by" => Some("iter_step_by"),
        _ => None,
    };
    let path = foreign(&f.item_meta, path, lang, diag)?;
    indexed(t, json!({"Fun":n}), &path)?;
    (n == f.def_id && f.body == "Opaque").then_some((f, path))
}

pub(crate) fn checked_trait<'a>(
    t: &'a l::Translated,
    n: usize,
    path: &str,
    lang: Option<&str>,
    diag: &str,
) -> Option<&'a l::TraitDeclaration> {
    let d = t.trait_decls.get(n)?.as_ref()?;
    let path = foreign(&d.item_meta, path, lang, Some(diag))?;
    indexed(t, json!({"TraitDecl":n}), &path)?;
    (d.def_id == n
        && t.trait_decls
            .iter()
            .flatten()
            .filter(|f| f.def_id == n)
            .count()
            == 1)
        .then_some(d)
}

pub(crate) fn implementation<'a>(
    t: &'a l::Translated,
    n: usize,
    binding: &Value,
) -> Option<&'a Value> {
    let impls = t.trait_impls.as_ref()?;
    let d = impls.get(n)?;
    (impls.iter().filter(|e| e["def_id"] == n).count() == 1).then_some(())?;
    let meta = &d["item_meta"];
    let path = &meta["name"];
    let owner = &path.as_array()?.last()?["Impl"]["Trait"];
    indexed(t, json!({"TraitImpl":n}), path)?;
    (d["def_id"] == n
        && d["src"] == "Normal"
        && d["is_negative"] == false
        && d["is_unsafe"] == false
        && &d["impl_trait"] == binding
        && meta["is_local"] == false
        && meta["is_extern"] == false
        && meta["opacity"] == "Foreign"
        && owner["impl_id"] == n
        && owner["is_negative"] == false
        && owner["impl_trait"]["Untagged"]["kind"] == "TraitImplBlock")
        .then_some(d)
}

#[allow(clippy::too_many_arguments)]
pub(crate) fn dispatch(
    t: &l::Translated,
    f: &l::Declaration,
    path: &Value,
    owner: &l::TraitDeclaration,
    name: &str,
    sig: &Value,
    binding: &Value,
    constraint: &Value,
) -> Option<usize> {
    let n = id(&f.src["TraitImpl"]["impl_ref"]["id"])?;
    let d = implementation(t, n, binding)?;
    let method = &owner.details.get("methods")?[0];
    let target = &d["methods"][0];
    let slot = json!({"TraitMethod":[owner.def_id,0]});
    let proof = witness(json!({"Clause":[{"Free":0},{"regions":[]}]}), constraint);
    let variables = constraint["generics"]["types"]
        .as_array()?
        .iter()
        .collect::<Vec<_>>();
    let mut args = arguments(&variables, &[&proof]);
    if f.src
        != json!({"TraitImpl":{"impl_ref":{"id":n,"generics":args},"trait_ref":binding,"item_id":0,"reuses_default":false}})
    {
        return None;
    }
    if matches!(name, "next" | "next_back") {
        args["regions"] = json!([{"Var":{"Bound":[0,0]}}]);
    }
    // The trait witness must instantiate the same type parameters and
    // clauses as the selected concrete method. No hidden const parameters.
    let mut params = d["generics"].clone();
    let clauses = f.generics.get("trait_clauses")?;
    if params["types"].as_array()?.len() != variables.len()
        || params["regions"] != json!([])
        || params["outlives"] != json!([])
        || params["const_generics"] != json!([])
        || params["trait_type_constraints"] != json!([])
        || params["trait_clauses"] != json!(clauses)
    {
        return None;
    }
    if matches!(name, "next" | "next_back") {
        params["regions"] = json!([{"index":0,"name":null,"variance":"Covariant","mutability":"Unknown","late_bound":true}]);
        params["outlives"] = json!([{"regions":[],"outlives":[],"skip_binder":[{"Lub":variable(0)},{"Var":{"Free":0}}]}]);
    }
    (params == json!(f.generics)
        && target["params"]["regions"] == params["regions"]
        && path.as_array()?.split_last()?.1 == d["item_meta"]["name"].as_array()?.as_slice()
        && clauses.len() == 1
        && clauses[0]["origin"] == "WhereClauseOnImpl"
        && clauses[0]["clause_id"] == 0
        && &clauses[0]["trait_"]["skip_binder"] == constraint
        && method["kind"] == slot
        && method["skip_binder"]["name"] == name
        && &method["skip_binder"]["signature"] == sig
        && target["kind"] == slot
        && target["skip_binder"] == json!({"id":f.def_id,"generics":args}))
    .then_some(n)
}

pub(crate) fn usize_type() -> Value {
    json!({"Untagged":{"Scalar":{"Integer":{"Unsigned":"Usize"}}}})
}

pub(crate) fn enumerated(elem: &Value) -> Value {
    json!({"Untagged":{"Adt":{
        "id":0,"builtin":"Tuple","generics":arguments(&[&usize_type(),elem],&[])
    }}})
}

pub(crate) fn adapter_type(t: &l::Translated, ty: &Value, name: &str) -> Option<usize> {
    let (suffix, param, diag) = match name {
        "rev" => ("Rev", "T", None),
        "step_by" => ("StepBy", "I", None),
        "enumerate" => ("Enumerate", "I", Some("Enumerate")),
        _ => return None,
    };
    let adt = &ty["Untagged"]["Adt"];
    let n = id(&adt["id"])?;
    let decl = t.type_decls.get(n)?.as_ref()?;
    let path = foreign(
        &decl.item_meta,
        &format!("core::iter::adapters::{name}::{suffix}"),
        None,
        diag,
    )?;
    indexed(t, json!({"Type":n}), &path)?;
    (decl.def_id == n
        && decl.src == "Normal"
        && decl.ptr_metadata == "None"
        && decl.kind == "Opaque"
        && json!(decl.generics) == type_parameters(param, "Covariant")
        && ty == &nominal(n, adt["generics"]["types"].get(0)?))
        .then_some(n)
}

/// Verify the standard trait default implementation and slot. Callers must
/// additionally check the concrete arguments and per-call trait evidence.
pub(crate) fn adapter_call(
    t: &l::Translated,
    call: &Value,
    iterator: &l::TraitDeclaration,
    name: &str,
    adapter_id: usize,
) -> Option<()> {
    let (f, _) = function(
        t,
        call,
        &format!("core::iter::traits::iterator::Iterator::{name}"),
        None,
    )?;
    let trait_id = iterator.def_id;
    let a = variable(0);
    let b = variable(1);
    let result = nominal(adapter_id, &a);
    let sig = match name {
        "rev" | "enumerate" => signature(&[&a], &result),
        "step_by" => signature(&[&a, &usize_type()], &result),
        _ => return None,
    };
    let binding = reference(trait_id, &[&a, &b]);
    let slot = id(&f.src["TraitDefault"]["item_id"])?;
    let method = iterator.details.get("methods")?.get(slot)?;
    let target = &method["skip_binder"];
    let clauses = f.generics.get("trait_clauses")?;
    let arity = if name == "rev" { 3 } else { 2 };
    if f.generics.get("types")?.len() != arity
        || [
            "regions",
            "outlives",
            "const_generics",
            "trait_type_constraints",
        ]
        .iter()
        .any(|k| f.generics.get(*k).is_none_or(|v| !v.is_empty()))
    {
        return None;
    }
    let self_ref = witness(json!("SelfId"), &binding);
    let expected = if name == "rev" {
        let bound = json!({"Untagged":{"TypeVar":{"Bound":[0,0]}}});
        let nested = json!({"Untagged":{"TypeVar":{"Bound":[1,0]}}});
        let double = id(
            &call["generics"]["trait_refs"][1]["skip_binder"]["Untagged"]["trait_decl_ref"]["id"],
        )?;
        let clause = clauses.get(1)?;
        if clause["origin"] != "WhereClauseOnFn"
            || clause["clause_id"] != 1
            || clause["trait_"]["skip_binder"] != reference(double, &[&a, &variable(2)])
        {
            return None;
        }
        let back = witness(
            json!({"Clause":[{"Bound":[1,0]},{"regions":[]}]}),
            &reference(double, &[&a, &nested]),
        );
        arguments(&[&a, &b, &bound], &[&self_ref, &back])
    } else {
        arguments(&[&a, &b], &[&self_ref])
    };
    (target["default"]["generics"] == expected
        && f.src == json!({"TraitDefault":{"trait_ref":binding,"item_id":slot}})
        && f.signature == sig
        && method["kind"] == json!({"TraitMethod":[trait_id,slot]})
        && target["name"] == name
        && target["signature"] == sig
        && target["default"]["id"] == f.def_id
        && clauses.len() == if name == "rev" { 2 } else { 1 }
        && clauses[0]["origin"] == "TraitSelf"
        && clauses[0]["trait_"]["skip_binder"] == binding)
        .then_some(())
}

/// Resolve the core identity impl of IntoIterator for an Iterator. The call
/// itself must separately supply the exact concrete iterator witness.
pub(crate) fn into_iterator<'a>(
    t: &'a l::Translated,
    into: &Value,
) -> Option<&'a l::TraitDeclaration> {
    let (convert, path) = function(
        t,
        into,
        "core::iter::traits::collect::impl::into_iter",
        None,
    )?;
    let collect_id = id(&convert.src["TraitImpl"]["trait_ref"]["id"])?;
    let iter_id =
        id(&convert.generics.get("trait_clauses")?.first()?["trait_"]["skip_binder"]["id"])?;
    let collect = checked_trait(
        t,
        collect_id,
        "core::iter::traits::collect::IntoIterator",
        None,
        "IntoIterator",
    )?;
    let iterator = checked_trait(
        t,
        iter_id,
        "core::iter::traits::iterator::Iterator",
        Some("Iterator"),
        "Iterator",
    )?;
    let a = variable(0);
    let b = variable(1);
    (convert.signature == signature(&[&a], &a)).then_some(())?;
    dispatch(
        t,
        convert,
        &path,
        collect,
        "into_iter",
        &signature(&[&a], &variable(2)),
        &reference(collect_id, &[&a, &b, &a]),
        &reference(iter_id, &[&a, &b]),
    )?;
    Some(iterator)
}

/// Bind next/next_back via both the impl method table and the trait slot.
/// The concrete type and trait arguments are checked by the caller.
pub(crate) fn next_method(
    t: &l::Translated,
    owner: &l::TraitDeclaration,
    impl_id: usize,
    option_id: usize,
    adt_id: usize,
    adapter: &str,
    constraint_id: usize,
) -> Option<usize> {
    let target = &t.trait_impls.as_ref()?.get(impl_id)?["methods"][0]["skip_binder"];
    let f_id = id(&target["id"])?;
    let a = variable(0);
    let b = variable(1);
    let (path, method, payload, constraint) = match adapter {
        "range" | "back" => {
            let method = if adapter == "back" {
                "next_back"
            } else {
                "next"
            };
            (
                format!("core::iter::range::impl::{method}"),
                method,
                a.clone(),
                reference(constraint_id, &[&a]),
            )
        }
        "rev" | "step_by" | "enumerate" => {
            let payload = if adapter == "enumerate" {
                enumerated(&b)
            } else {
                b.clone()
            };
            (
                format!("core::iter::adapters::{adapter}::impl::next"),
                "next",
                payload,
                reference(constraint_id, &[&a, &b]),
            )
        }
        _ => return None,
    };
    let (f, path) = function(t, &json!({"kind":{"Fun":f_id}}), &path, None)?;
    let generic = nominal(adt_id, &a);
    let input = json!({"Untagged":{"Ref":[{"Var":{"Free":0}},generic,"Mut"]}});
    let trait_input = json!({"Untagged":{"Ref":[{"Var":{"Bound":[0,0]}},a,"Mut"]}});
    (f.signature == signature(&[&input], &nominal(option_id, &payload))).then_some(())?;
    let actual = dispatch(
        t,
        f,
        &path,
        owner,
        method,
        &signature(&[&trait_input], &nominal(option_id, &b)),
        &reference(owner.def_id, &[&generic, &payload]),
        &constraint,
    )?;
    (actual == impl_id).then_some(f_id)
}
