//! A guarded ASCII bitmap followed by a two-level immutable byte table.
//! This is one closed operation. The unchecked dependency call has no
//! standalone lowering. Its only use is a shared byte read at the offset
//! proved in tables::validate, with the same two static receivers.
use super::*;
use crate::scalar_core::{byte_slices, vectors::index::fixed_array};
use evidence::{arguments, nominal, reference, variable, witness};

const CLEANUP: &[usize] = &[34, 29, 28, 1, 47, 46];

// Routing only. Neither the crate nor the names of its exports are special.
pub(super) fn candidate(d: &l::Declaration) -> bool {
    d.signature["inputs"] == json!([character()])
        && d.signature["output"] == boolean()
        && d.body["Structured"]["locals"]["locals"]
            .as_array()
            .is_some_and(|s| s.len() == 48 && s[4]["ty"] == bitmap::wide())
}

fn unsigned(tag: &str) -> Value {
    json!({"Untagged":{"Scalar":{"Integer":{"Unsigned":tag}}}})
}
fn byte() -> Value {
    unsigned("U8")
}
fn size() -> Value {
    unsigned("Usize")
}
fn literal(tag: &str, n: usize) -> Value {
    json!({"Untagged":{"kind":{"Integer":{"Unsigned":[tag,n.to_string()]}},"ty":unsigned(tag)}})
}
fn constant(tag: &str, n: usize) -> Value {
    json!({"Const":literal(tag,n)})
}
fn slice(t: &Value) -> Value {
    json!({"Untagged":{"Slice":[t,null]}})
}
fn shared(r: &Value, t: &Value) -> Value {
    json!({"Untagged":{"Ref":[r,t,"Shared"]}})
}
fn bound() -> Value {
    json!({"Untagged":{"TypeVar":{"Bound":[0,0]}}})
}
fn region() -> Value {
    json!({"Var":{"Free":0}})
}
fn binders() -> Value {
    let mut p = nominals::binders(false);
    p["types"] = json!([{"index":0,"name":"T","variance":"Unknown"}]);
    p
}
fn with_receiver(mut p: Value, indices: &[usize], r: Value) -> Value {
    p["regions"] = json!([{"index":0,"name":null,"variance":"Invariant",
        "mutability":"Unknown","late_bound":true}]);
    p["outlives"] = Value::Array(
        indices
            .iter()
            .map(|&i| json!({"regions":[],"outlives":[],"skip_binder":[{"Llo":variable(i)},r]}))
            .collect(),
    );
    p
}
fn requirement(decl: &Value) -> Value {
    json!([{"clause_id":0,"origin":"WhereClauseOnFn",
        "trait_":{"regions":[],"outlives":[],"skip_binder":decl}}])
}
fn method(source: &l::Source, n: usize, path: &str) -> Result<Value> {
    let d = nominals::function(source, n)?;
    let t = &source.translated;
    let name = evidence::foreign(&d.item_meta, path, None, None).ok_or(BAD)?;
    evidence::indexed(t, json!({"Fun":n}), &name).ok_or(BAD)?;
    check(
        d.item_meta.has_errors == Some(false)
            && d.body == "Opaque"
            && t.fun_decls
                .get(n)
                .and_then(Option::as_ref)
                .is_some_and(|x| std::ptr::eq(d, x)),
    )?;
    Ok(name)
}

fn inherent(
    source: &l::Source,
    site: &Value,
    path: &str,
    owner: Value,
    signature: Value,
    params: Value,
    actual: Value,
) -> Result<Value> {
    let n = id(&site["Call"]["call"]["func"]["Regular"]["kind"]["Fun"])?;
    let name = method(source, n, path)?;
    let d = nominals::function(source, n)?;
    let mut declared = json!(d.generics);
    if let Some(clause) = declared
        .pointer_mut("/trait_clauses/0")
        .and_then(Value::as_object_mut)
    {
        clause.remove("span");
    }
    let mut parent = binders();
    let (bound_ty, free_ty) = if owner == byte() {
        parent = nominals::binders(false);
        (byte(), byte())
    } else if owner == slice(&variable(0)) {
        (slice(&bound()), owner)
    } else if owner["Untagged"].get("Adt").is_some() {
        (
            nominal(id(&owner["Untagged"]["Adt"]["id"])?, &bound()),
            owner,
        )
    } else {
        parent["const_generics"] = json!([{"index":0,"name":"N","ty":size()}]);
        (generic_array(bound(), json!({"Bound":[0,0]})), owner)
    };
    check(
        name[2]
            == json!({"Impl":{"Ty":{"params":parent,"skip_binder":bound_ty,
            "kind":"InherentImplBlock"}}})
            && d.src == json!({"InherentImpl":{"self_ty":free_ty}})
            && d.signature == signature
            && declared == params,
    )?;
    Ok(json!({"Regular":{"kind":{"Fun":n},"generics":actual}}))
}

fn generic_array(ty: Value, var: Value) -> Value {
    let n = json!({"Untagged":{"kind":{"Var":var},"ty":size()}});
    json!({"Untagged":{"Array":[ty,n,null]}})
}

fn as_slice(source: &l::Source, site: &Value, extent: &Value) -> Result<Value> {
    let array = generic_array(variable(0), json!({"Free":0}));
    let mut params = with_receiver(binders(), &[0], region());
    params["const_generics"] = json!([{"index":0,"name":"N","ty":size()}]);
    let mut actual = arguments(&[&byte()], &[]);
    actual["regions"] = json!(["Erased"]);
    actual["const_generics"] = json!([extent]);
    let signature = nominals::signature(
        &[&shared(&region(), &array)],
        &shared(&region(), &slice(&variable(0))),
    );
    inherent(
        source,
        site,
        "core::array::impl::as_slice",
        array,
        signature,
        params,
        actual,
    )
}

fn get(source: &l::Source, site: &Value, proof: &Value, option: Option<usize>) -> Result<Value> {
    let trait_id = id(&proof["skip_binder"]["Untagged"]["trait_decl_ref"]["id"])?;
    let ty = slice(&variable(0));
    let mut params = with_receiver(binders(), &[0, 2], region());
    params["types"] = json!([
        {"index":0,"name":"T","variance":"Unknown"},
        {"index":1,"name":"I","variance":"Invariant"},
        {"index":2,"name":"Clause0_Output","variance":"Invariant"}
    ]);
    params["trait_clauses"] = requirement(&reference(trait_id, &[&variable(1), &ty, &variable(2)]));
    let out = shared(&region(), &variable(2));
    let (path, result) = match option {
        Some(id) => ("core::slice::impl::get", nominal(id, &out)),
        None => ("core::slice::impl::get_unchecked", out),
    };
    let mut sig = nominals::signature(&[&shared(&region(), &ty), &variable(1)], &result);
    sig["is_unsafe"] = json!(option.is_none());
    let mut actual = arguments(&[&byte(), &size(), &byte()], &[proof]);
    actual["regions"] = json!([site["Call"]["call"]["func"]["Regular"]["generics"]["regions"][0]]);
    inherent(source, site, path, ty, sig, params, actual)
}

fn trait_decl<'a>(
    source: &'a l::Source,
    n: usize,
    path: &str,
    lang: Option<&str>,
    diag: Option<&str>,
) -> Result<&'a l::TraitDeclaration> {
    let t = &source.translated;
    let d = t.trait_decls.get(n).and_then(Option::as_ref).ok_or(BAD)?;
    let name = evidence::foreign(&d.item_meta, path, lang, diag).ok_or(BAD)?;
    evidence::indexed(t, json!({"TraitDecl":n}), &name).ok_or(BAD)?;
    check(
        d.def_id == n
            && d.item_meta.has_errors == Some(false)
            && t.trait_decls
                .iter()
                .flatten()
                .filter(|x| x.def_id == n)
                .count()
                == 1
            && d.details.get("src") == Some(&json!("Normal"))
            && d.details.get("is_auto") == Some(&json!(false)),
    )?;
    Ok(d)
}

fn unwrap_or(source: &l::Source, site: &Value, option: usize) -> Result<Value> {
    let actual = &site["Call"]["call"]["func"]["Regular"]["generics"];
    let n = id(&actual["trait_refs"][0]["skip_binder"]["Untagged"]["trait_decl_ref"]["id"])?;
    let destruct = trait_decl(source, n, "core::marker::Destruct", Some("Destruct"), None)?;
    let mut p = binders();
    p["types"][0]["name"] = json!("Self");
    check(
        destruct.details.get("generics") == Some(&p)
            && destruct.details.get("is_unsafe") == Some(&json!(false)),
    )?;
    let ty = shared(&actual["types"][0]["Untagged"]["Ref"][0], &byte());
    let proof = witness(
        json!({"BuiltinOrAuto":{"builtin_data":"NoopDestruct","parent_trait_refs":[],
        "types":[],"vtable":null}}),
        &reference(n, &[&ty]),
    );
    let mut params = binders();
    params["trait_clauses"] = requirement(&reference(n, &[&variable(0)]));
    let owner = nominal(option, &variable(0));
    let sig = nominals::signature(&[&owner, &variable(0)], &variable(0));
    inherent(
        source,
        site,
        "core::option::impl::unwrap_or",
        owner,
        sig,
        params,
        arguments(&[&ty], &[&proof]),
    )
}

// Follow array Index, slice Index and the terminal usize SliceIndex impl
// through the independent name index. fixed_array::target authenticates
// the entire eager call including both nested concrete witnesses.
fn index_method<'a>(
    source: &'a l::Source,
    owner: usize,
    n: usize,
    path: &str,
) -> Result<&'a Value> {
    let t = &source.translated;
    let row = t
        .trait_impls
        .as_ref()
        .and_then(|rows| rows.get(owner))
        .ok_or(BAD)?;
    let meta = &row["item_meta"];
    let name = method(source, n, path)?;
    let prefix = &meta["name"];
    evidence::indexed(t, json!({"TraitImpl":owner}), prefix).ok_or(BAD)?;
    check(
        row["def_id"] == owner
            && meta["has_errors"] == false
            && meta["opacity"] == "Foreign"
            && meta["is_local"] == false
            && meta["is_extern"] == false
            && meta["attr_info"]["public"] == false
            && prefix.as_array().is_some_and(|parts| {
                Some(parts.as_slice())
                    == name.as_array().and_then(|v| v.split_last().map(|(_, p)| p))
            }),
    )?;
    Ok(row)
}

// get and get_unchecked are inherent methods, with separate dispatch
// through the same usize implementation. Check the trait slot, the impl's
// backlink, and both signatures. The unchecked trait method takes a raw
// pointer. This is type evidence only and never admits a raw LLBC operand.
fn slice_methods(source: &l::Source, proof: &Value, option: usize) -> Result<()> {
    let claim = &proof["skip_binder"]["Untagged"];
    let trait_id = id(&claim["trait_decl_ref"]["id"])?;
    let owner = id(&claim["kind"]["TraitImpl"]["id"])?;
    let d = trait_decl(
        source,
        trait_id,
        "core::slice::index::SliceIndex",
        None,
        Some("SliceIndex"),
    )?;
    let declared = d
        .details
        .get("methods")
        .and_then(Value::as_array)
        .ok_or(BAD)?;
    let row = source
        .translated
        .trait_impls
        .as_ref()
        .and_then(|rows| rows.get(owner))
        .ok_or(BAD)?;
    let methods = row["methods"].as_array().ok_or(BAD)?;
    check(
        declared.len() == 6
            && methods.len() == 6
            && d.details.get("impl_restriction")
                == Some(
                    &json!({"Restricted":{"Untagged":{"parent":null,"elem":{"Ident":["core",0]}}}}),
                )
            && row["types"] == json!([null])
            && row["consts"] == json!([])
            && row["implied_trait_refs"] == json!([]),
    )?;
    for (i, (a, b)) in declared.iter().zip(methods).enumerate() {
        let kind = json!({"TraitMethod":[trait_id,i]});
        check(a["kind"] == kind && b["kind"] == kind)?;
    }
    for (i, name) in [(0, "get"), (2, "get_unchecked"), (4, "index")] {
        let unsafe_call = i == 2;
        let n = id(&methods[i]["skip_binder"]["id"])?;
        let path = format!("core::slice::index::impl::{name}");
        index_method(source, owner, n, &path)?;
        let f = nominals::function(source, n)?;
        let t = &declared[i]["skip_binder"];
        let meta: l::ItemMeta = serde_json::from_value(t["item_meta"].clone()).map_err(|_| BAD)?;
        evidence::foreign(
            &meta,
            &format!("core::slice::index::SliceIndex::{name}"),
            None,
            None,
        )
        .ok_or(BAD)?;
        let ptr = |r: &Value, ty: &Value| {
            if unsafe_call {
                json!({"Untagged":{"RawPtr":[ty,"Shared"]}})
            } else {
                shared(r, ty)
            }
        };
        let sig = |k: &Value, s: &Value, o: &Value, r: &Value| {
            let result = ptr(r, o);
            let output = if i == 0 {
                nominal(option, &result)
            } else {
                result
            };
            let mut signature = nominals::signature(&[k, &ptr(r, s)], &output);
            signature["is_unsafe"] = json!(unsafe_call);
            signature
        };
        let mut actual = arguments(&[&variable(0)], &[]);
        let src = json!({"TraitImpl":{"impl_ref":{"id":owner,"generics":actual},
            "trait_ref":row["impl_trait"],"item_id":i,"reuses_default":false}});
        let mut params = nominals::binders(false);
        let mut trait_params = params.clone();
        let mut func_params = binders();
        if !unsafe_call {
            actual["regions"] = json!([{"Var":{"Bound":[0,0]}}]);
            params = with_receiver(params, &[], region());
            trait_params = with_receiver(trait_params, &[1, 2], json!({"Var":{"Bound":[1,0]}}));
            func_params = with_receiver(func_params, &[0], region());
        }
        check(
            meta.has_errors == Some(false)
                && t["name"] == name
                && t.get("default") == Some(&Value::Null)
                && declared[i]["params"] == trait_params
                && t["signature"]
                    == sig(
                        &variable(0),
                        &variable(1),
                        &variable(2),
                        &json!({"Var":{"Bound":[0,0]}}),
                    )
                && methods[i]
                    == json!({"kind":{"TraitMethod":[trait_id,i]},"params":params,
                "skip_binder":{"id":n,"generics":actual}})
                && f.src == src
                && json!(f.generics) == func_params
                && f.signature == sig(&size(), &slice(&variable(0)), &variable(0), &region()),
        )?;
    }
    Ok(())
}

fn fallback_index(source: &l::Source, extent: &Value, option: usize) -> Result<(Value, Value)> {
    let entries = byte_slices::identify(source)?;
    let target = fixed_array::target(source, &entries, &byte(), extent)?;
    let array_id = id(&target["Regular"]["kind"]["Fun"])?;
    let array = nominals::function(source, array_id)?;
    let owner = id(&array.src["TraitImpl"]["impl_ref"]["id"])?;
    index_method(source, owner, array_id, "core::array::impl::index")?;
    let indexed = &target["Regular"]["generics"]["trait_refs"][0]["skip_binder"]["Untagged"];
    let index = id(&indexed["trait_decl_ref"]["id"])?;
    trait_decl(
        source,
        index,
        "core::ops::index::Index",
        Some("Index"),
        None,
    )?;
    let slice = &indexed["kind"]["TraitImpl"];
    let owner = id(&slice["id"])?;
    let imp = source
        .translated
        .trait_impls
        .as_ref()
        .and_then(|rows| rows.get(owner))
        .ok_or(BAD)?;
    let n = id(&imp["methods"][0]["skip_binder"]["id"])?;
    index_method(source, owner, n, "core::slice::index::impl::index")?;
    let proof = slice["generics"]["trait_refs"][0].clone();
    slice_methods(source, &proof, option)?;
    Ok((target, proof))
}

fn option(source: &l::Source) -> Result<usize> {
    let n = l::option_schema::identify(source)?.ok_or(BAD)?;
    let t = &source.translated;
    let d = t.type_decls.get(n).and_then(Option::as_ref).ok_or(BAD)?;
    let path = evidence::foreign(
        &d.item_meta,
        "core::option::Option",
        Some("Option"),
        Some("Option"),
    )
    .ok_or(BAD)?;
    evidence::indexed(t, json!({"Type":n}), &path).ok_or(BAD)?;
    check(
        d.def_id == n
            && d.item_meta.has_errors == Some(false)
            && t.type_decls
                .iter()
                .flatten()
                .filter(|d| d.def_id == n)
                .count()
                == 1,
    )?;
    Ok(n)
}

fn payload(place: &Value) -> &Value {
    &place["ty"]["Untagged"]["Adt"]["generics"]["types"][0]
}
fn generics(site: &Value) -> &Value {
    &site["Call"]["call"]["func"]["Regular"]["generics"]
}

// Borrow regions in this fragment have no external bindings or aliases.
// Allow a consistent renaming (Charon reserves unused body regions).
// Every occurrence in a place is later reconstructed from this local table.
fn locals(
    pass: &Erase<'_>,
    option: usize,
    top: &[&Value],
    steps: &[&Value],
    trie: &Value,
    leaf: &Value,
) -> Result<()> {
    let mut used = BTreeSet::new();
    let mut fresh = |r: &Value| -> Result<Value> {
        let n = id(&r["Body"])?;
        check(*r == json!({"Body":n}) && n < pass.regions && used.insert(n))?;
        Ok(r.clone())
    };
    let bytes = slice(&byte());
    for (i, local) in pass.slots.iter().enumerate() {
        let ty = &local["ty"];
        let expected = match i {
            0 | 2 => boolean(),
            1 | 7 | 17 | 33 | 45 => character(),
            4..=6 => bitmap::wide(),
            8 | 27 | 35..=37 => byte(),
            14..=16 | 21..=26 | 28..=32 | 34 | 42 => size(),
            43 | 44 => scalar(),
            10 => {
                let ty = &ty["Untagged"]["Adt"]["generics"]["types"][0];
                nominal(option, &shared(&fresh(&ty["Untagged"]["Ref"][0])?, &byte()))
            }
            46 => shared(&json!("Erased"), payload(trie)),
            47 => shared(&json!("Erased"), &byte()),
            _ => {
                let base = match i {
                    3 => &character(),
                    9 | 18 | 19 | 38 => &byte(),
                    11 | 39 => &bytes,
                    12 => payload(trie),
                    13 | 20 => &trie["ty"],
                    40 => payload(leaf),
                    41 => &leaf["ty"],
                    _ => return Err(BAD.into()),
                };
                shared(&fresh(&ty["Untagged"]["Ref"][0])?, base)
            }
        };
        check(
            *ty == expected
                && local["mutable"] == !matches!(i, 1 | 8 | 13 | 19 | 20 | 21 | 22 | 41),
        )?;
    }
    for call in [top[7], steps[23], steps[95]] {
        fresh(&generics(call)["regions"][0])?;
    }
    fresh(&generics(steps[39])["types"][0]["Untagged"]["Ref"][0])?;
    Ok(())
}

// Consume every statement in order, including the lexical storage edges,
// borrow-check records, and the nonlocal cleanup of the arithmetic temps.
struct Steps<'a> {
    rest: &'a [&'a Value],
}
impl Steps<'_> {
    fn one(&mut self, expected: Value) -> Result<()> {
        let (next, rest) = self.rest.split_first().ok_or(BAD)?;
        check(**next == expected)?;
        self.rest = rest;
        Ok(())
    }
    fn live(&mut self, ids: &[usize]) -> Result<()> {
        for n in ids {
            self.one(json!({"StorageLive":n}))?;
        }
        Ok(())
    }
    fn dead(&mut self, ids: &[usize]) -> Result<()> {
        for n in ids {
            self.one(json!({"StorageDead":n}))?;
        }
        Ok(())
    }
    fn finish(&mut self, end: &str) -> Result<()> {
        self.one(json!(end))?;
        check(self.rest.is_empty())
    }
    fn call(
        &mut self,
        seen: &mut bitmap::Seen,
        target: Value,
        dest: Value,
        args: Value,
        nounwind: bool,
    ) -> Result<()> {
        let cleanup = &self.rest.first().ok_or(BAD)?["Call"]["on_unwind"];
        let kinds = seen.kinds(cleanup, if nounwind { 1 } else { CLEANUP.len() + 1 })?;
        let mut exit = Steps { rest: &kinds };
        if nounwind {
            exit.finish("UndefinedBehavior")?;
        } else {
            exit.dead(CLEANUP)?;
            exit.finish("UnwindResume")?;
        }
        self.one(
            json!({"Call":{"call":{"func":target,"args":args,"safety":"Inherit"},
            "dest":dest,"on_unwind":cleanup}}),
        )
    }
}

pub(super) fn validate(pass: &mut Erase<'_>, block: &Value) -> Result<(u128, tables::Tables)> {
    let source = pass.source;
    let slots = pass.slots;
    let t = &source.translated;
    check(slots.len() == 48 && !source.has_errors && t.runtime_checks["overflow_checks"] == true)?;
    let mut seen = bitmap::Seen::default();
    let top = seen.kinds(block, 31)?;
    let place = |i: usize| slot(i, &slots[i]);
    let mov = |i| json!({"Move":place(i)});
    let mut prefix = Steps { rest: &top[..6] };
    prefix.live(&[0, 28, 29, 34, 2, 3])?;
    check(
        prefix.rest.is_empty() && pass.ascii_call_with_cleanup(top[6], top[7], CLEANUP)? == (3, 2),
    )?;
    let guard = nominals::function(
        source,
        id(&top[7]["Call"]["call"]["func"]["Regular"]["kind"]["Fun"])?,
    )?;
    check(guard.item_meta.has_errors == Some(false))?;
    seen.kinds(&top[7]["Call"]["on_unwind"], CLEANUP.len() + 1)?;
    let arms = &top[8]["Switch"]["branches"];
    let no = json!({"Untagged":{"kind":{"Bool":false},"ty":boolean()}});
    check(
        arms.as_array().is_some_and(|a| a.len() == 2)
            && *top[8]
                == json!({"Switch":{"data":{"scrutinee":{"Value":mov(2)},
            "branches":[[no,1]],"fallback":0},"branches":arms}}),
    )?;
    seen.kinds(&arms[0], 0)?;
    let s = seen.kinds(&arms[1], 125)?;
    let option = option(source)?;
    let trie = &s[8]["Assign"][1]["Ref"]["place"];
    let leaf = &s[89]["Assign"][1]["Ref"]["place"];
    let width = &s[21]["Assign"][1]["BinaryOp"][2]["Read"];
    let base = &s[63]["Assign"][1]["BinaryOp"][1]["Read"];
    let fallback = &s[31]["Assign"][1]["Use"][0]["Read"];
    locals(pass, option, &top, &s, trie, leaf)?;

    let copy_char = copy::copy_char(source)?;
    let copy_byte = copy::copy_u8(source)?;
    let copy_size = copy::copy_usize(source)?;
    let cpy = |p: Value, proof: &Value| json!({"Copy":[p,proof]});
    let copy_ch = || cpy(place(1), &copy_char);
    let copied = |i| cpy(place(i), &copy_size);
    let assign = |i, r: Value| json!({"Assign":[place(i),r]});
    let store = |i, v: Value| assign(i, json!({"Use":[v,"Yes"]}));
    let cast = |i, n, tag: &str| {
        assign(
            i,
            json!({"UnaryOp":[{"Cast":unsigned(tag)["Untagged"]},mov(n)]}),
        )
    };
    let binary = |i, op: Value, a: Value, b: Value| assign(i, json!({"BinaryOp":[op,a,b]}));
    let read = |p: &Value| json!({"Read":p});
    let mask = id(&top[19]["Assign"][1]["BinaryOp"][1]["Read"]["kind"]["Global"]["id"])?;
    let mask_place =
        json!({"kind":{"Global":{"id":mask,"generics":args(json!([]))}},"ty":bitmap::wide()});
    let mut yes = Steps { rest: &top[9..] };
    yes.dead(&[3])?;
    yes.live(&[4, 5, 6, 7])?;
    yes.one(store(7, copy_ch()))?;
    yes.one(cast(6, 7, "U128"))?;
    yes.dead(&[7])?;
    yes.one(binary(
        5,
        json!({"Shl":"Panic"}),
        constant("U128", 1),
        mov(6),
    ))?;
    yes.dead(&[6])?;
    yes.one(binary(4, json!("BitAnd"), read(&mask_place), mov(5)))?;
    yes.dead(&[5])?;
    yes.one(binary(0, json!("Ne"), mov(4), constant("U128", 0)))?;
    yes.dead(&[4, 2])?;
    yes.dead(CLEANUP)?;
    yes.finish("Return")?;
    let mask = bitmap::literal(source, mask)?;

    let metadata = &top[6]["Assign"][1]["Ref"]["ptr_metadata"];
    let loan = |i, p: &Value| {
        assign(
            i,
            json!({"Ref":{"place":p,"kind":"Shared","ptr_metadata":metadata}}),
        )
    };
    let deref = |i: usize| json!({"kind":{"Projection":[place(i),"Deref"]},"ty":slots[i]["ty"]["Untagged"]["Ref"][1]});
    let field =
        |i, p: &Value| json!({"kind":{"Projection":[deref(i),{"Field":[null,0]}]},"ty":payload(p)});
    let mention = |p: Value| json!({"Borrowck":{"FakeRead":p}});
    let length = &payload(trie)["Untagged"]["Array"][1];
    let leaf_len = &payload(leaf)["Untagged"]["Array"][1];
    let (index, proof) = fallback_index(source, length, option)?;
    let trie_view = as_slice(source, s[10], length)?;
    let leaf_view = as_slice(source, s[91], leaf_len)?;
    check(trie_view["Regular"]["kind"] == leaf_view["Regular"]["kind"])?;
    let mut no = Steps { rest: &s };
    no.dead(&[3, 2])?;
    no.live(&[8, 9, 10, 11, 12, 13])?;
    no.one(loan(13, trie))?;
    no.one(loan(12, &field(13, trie)))?;
    no.call(&mut seen, trie_view, place(11), json!([mov(12)]), true)?;
    no.dead(&[12])?;
    no.live(&[14, 15, 16, 17])?;
    no.one(store(17, copy_ch()))?;
    no.one(cast(16, 17, "Usize"))?;
    no.dead(&[17])?;
    no.one(binary(
        15,
        json!({"Div":"Panic"}),
        mov(16),
        constant("Usize", 8),
    ))?;
    no.dead(&[16])?;
    no.one(binary(14, json!({"Div":"Panic"}), mov(15), read(width)))?;
    no.dead(&[15])?;
    no.call(
        &mut seen,
        get(source, s[23], &proof, Some(option))?,
        place(10),
        json!([mov(11), mov(14)]),
        false,
    )?;

    // The second borrow must select the very same wrapper. Array indexing
    // is eager, so the bound on fallback is required even for a successful get.
    no.dead(&[14, 11])?;
    no.live(&[18, 19, 20])?;
    no.one(loan(20, trie))?;
    no.live(&[21])?;
    no.one(store(21, read(fallback)))?;
    no.one(mention(field(20, trie)))?;
    no.live(&[46])?;
    no.one(loan(46, &field(20, trie)))?;
    no.live(&[47])?;
    no.call(
        &mut seen,
        index,
        place(47),
        json!([mov(46), copied(21)]),
        true,
    )?;
    no.one(loan(19, &deref(47)))?;
    no.one(loan(18, &deref(19)))?;
    no.call(
        &mut seen,
        unwrap_or(source, s[39], option)?,
        place(9),
        json!([mov(10), mov(18)]),
        false,
    )?;
    no.dead(&[18, 10])?;
    no.one(store(8, cpy(deref(9), &copy_byte)))?;
    no.one(mention(place(8)))?;
    no.dead(&[21, 20, 19, 13, 9])?;

    // offset = base + (chunk * width) / 2 + (point / 8) % width.
    no.live(&[22, 23, 24, 25, 26, 27])?;
    no.one(store(27, cpy(place(8), &copy_byte)))?;
    no.one(cast(26, 27, "Usize"))?;
    no.dead(&[27])?;
    no.one(binary(28, json!({"Mul":"Panic"}), copied(26), read(width)))?;
    no.one(store(25, mov(28)))?;
    no.dead(&[26])?;
    no.one(binary(
        24,
        json!({"Div":"Panic"}),
        mov(25),
        constant("Usize", 2),
    ))?;
    no.dead(&[25])?;
    no.one(binary(29, json!({"Add":"Panic"}), read(base), copied(24)))?;
    no.one(store(23, mov(29)))?;
    no.dead(&[24])?;
    no.live(&[30, 31, 32, 33])?;
    no.one(store(33, copy_ch()))?;
    no.one(cast(32, 33, "Usize"))?;
    no.dead(&[33])?;
    no.one(binary(
        31,
        json!({"Div":"Panic"}),
        mov(32),
        constant("Usize", 8),
    ))?;
    no.dead(&[32])?;
    no.one(binary(30, json!({"Rem":"Panic"}), mov(31), read(width)))?;
    no.dead(&[31])?;
    no.one(binary(34, json!({"Add":"Panic"}), copied(23), copied(30)))?;
    no.one(store(22, mov(34)))?;
    no.dead(&[30, 23])?;
    no.one(mention(place(22)))?;

    // The exact same offset is consumed once, through the immutable leaf.
    no.live(&[35, 36, 37, 38, 39, 40, 41])?;
    no.one(loan(41, leaf))?;
    no.one(loan(40, &field(41, leaf)))?;
    no.call(&mut seen, leaf_view, place(39), json!([mov(40)]), true)?;
    no.dead(&[40])?;
    no.live(&[42])?;
    no.one(store(42, copied(22)))?;
    no.call(
        &mut seen,
        get(source, s[95], &proof, None)?,
        place(38),
        json!([mov(39), mov(42)]),
        false,
    )?;
    no.dead(&[42, 39])?;
    no.one(store(37, cpy(deref(38), &copy_byte)))?;
    no.live(&[43, 44, 45])?;
    no.one(store(45, copy_ch()))?;
    no.one(cast(44, 45, "U32"))?;
    no.dead(&[45])?;
    no.one(binary(
        43,
        json!({"Rem":"Panic"}),
        mov(44),
        constant("U32", 8),
    ))?;
    no.dead(&[44])?;
    let shift = inherent(
        source,
        s[107],
        "core::num::impl::wrapping_shr",
        byte(),
        nominals::signature(&[&byte(), &scalar()], &byte()),
        nominals::binders(false),
        arguments(&[], &[]),
    )?;
    no.call(
        &mut seen,
        shift,
        place(36),
        json!([mov(37), mov(43)]),
        false,
    )?;
    no.dead(&[43, 37])?;
    no.one(binary(35, json!("BitAnd"), mov(36), constant("U8", 1)))?;
    no.dead(&[36])?;
    no.one(binary(0, json!("Ne"), mov(35), constant("U8", 0)))?;
    no.dead(&[35, 22, 8, 41, 38])?;
    no.dead(CLEANUP)?;
    no.finish("Return")?;
    Ok((
        mask,
        tables::validate(source, trie, leaf, width, base, fallback)?,
    ))
}
