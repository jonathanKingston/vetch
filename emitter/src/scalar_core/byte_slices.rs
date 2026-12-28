//! Narrow readonly byte-slice source admission. References to elements never
//! become Core reference values: one producer and its adjacent read are planned
//! together before reachability filtering. No arbitrary dereference is admitted.
// The legacy binary shares scalar_core but never performs shared-unit foreign
// declaration discovery. These paths are exercised by the shared frontend.
#![allow(dead_code)]
use super::*;
use serde_json::{Value, json};
use std::collections::BTreeSet;
#[derive(Clone, Copy, PartialEq, Eq)]
pub(crate) enum Intrinsic {
    Length,
    Empty,
    AsBytes(l::Id),
    Index,
}
// Retain failed candidate checks by identity, but only selected/original-body
// calls demand them. Unused foreign range intrinsics are outside this subset.
pub(crate) type Intrinsics = BTreeMap<l::Id, Result<Intrinsic>>;
pub(crate) fn byte(t: &l::Type) -> bool {
    matches!(t, l::Type::Scalar(l::Scalar::Integer(l::IntegerType::Unsigned(w))) if w == "U8")
}
pub(crate) fn slice(t: &l::Type) -> bool {
    matches!(t, l::Type::Ref(_, t, l::Mutability::Shared) if matches!(t.get(),l::Type::Slice(t,None) if byte(t.get())))
}
fn byte_ref(t: &l::Type) -> bool {
    matches!(t,l::Type::Ref(_,t,l::Mutability::Shared) if byte(t.get()))
}
fn tagged(v: Value) -> Value {
    json!({"Untagged":v})
}
fn variable() -> Value {
    tagged(json!({"TypeVar":{"Free":0}}))
}
fn uint(w: &str) -> Value {
    tagged(json!({"Scalar":{"Integer":{"Unsigned":w}}}))
}
fn sliced(t: Value) -> Value {
    tagged(json!({"Slice":[t,null]}))
}
fn reference(t: Value) -> Value {
    tagged(json!({"Ref":[{"Var":{"Free":0}},t,"Shared"]}))
}
fn type_params() -> Value {
    json!([{"index":0,"name":"T","variance":"Unknown"}])
}
fn params(regions: Value) -> Value {
    json!({"regions":regions,"types":type_params(),"const_generics":[],"trait_clauses":[],"outlives":[],"trait_type_constraints":[]})
}
fn generic_args(types: Value) -> Value {
    json!({"regions":[],"types":types,"const_generics":[],"trait_refs":[]})
}
fn signature(inputs: Value, output: Value) -> Value {
    json!({"is_unsafe":false,"abi":"Rust","is_variadic":false,"inputs":inputs,"output":output})
}
fn named(meta: &l::ItemMeta, names: &[&str]) -> bool {
    meta.name.len() == names.len()
        && meta
            .name
            .iter()
            .zip(names)
            .all(|(a, b)| a.ident() == Some(b))
}
/// Erased source lifetimes are admitted only when every declared region is
/// used by an exact readonly byte-slice signature position. This does not
/// admit type/const/trait polymorphism or loosen ordinary call instantiation.
pub(crate) fn source_regions(d: &l::Declaration) -> Result<()> {
    if d.generics.values().all(Vec::is_empty) {
        return Ok(());
    }
    if d.generics.keys().any(|k| {
        ![
            "regions",
            "types",
            "const_generics",
            "trait_clauses",
            "outlives",
            "trait_type_constraints",
        ]
        .contains(&k.as_str())
    }) || d
        .generics
        .iter()
        .any(|(k, v)| k != "regions" && !v.is_empty())
    {
        return Err("byte slice source refuses non-region generics".into());
    }
    let regions = d
        .generics
        .get("regions")
        .ok_or("missing byte slice source regions")?;
    let signature: l::Signature =
        serde_json::from_value(d.signature.clone()).map_err(|e| e.to_string())?;
    let mut used = BTreeSet::new();
    let raw_inputs = d
        .signature
        .get("inputs")
        .and_then(Value::as_array)
        .ok_or("missing byte slice source inputs")?;
    for (t, raw) in signature
        .inputs
        .iter()
        .zip(raw_inputs)
        .chain(std::iter::once((&signature.output, &d.signature["output"])))
    {
        if slice(t.get()) {
            let region = raw
                .pointer("/Untagged/Ref/0")
                .ok_or("missing byte slice source region")?;
            let id = region
                .pointer("/Var/Free")
                .and_then(Value::as_u64)
                .ok_or("byte slice signature requires a declared region")?;
            if region != &json!({"Var":{"Free":id}}) || id >= regions.len() as u64 {
                return Err("unknown byte slice source region".into());
            }
            used.insert(id);
        }
    }
    for (index, region) in regions.iter().enumerate() {
        if !used.contains(&(index as u64))
            || region
                != &json!({"index":index,"name":null,"variance":"Covariant","mutability":"Unknown","late_bound":true})
        {
            return Err("unsupported or unused byte slice source region".into());
        }
    }
    Ok(())
}
pub(crate) fn function_id(call: &l::CallStatement) -> l::Id {
    let l::Function::Regular(r) = &call.call.func;
    let l::FunctionKind::Fun(id) = r.kind;
    id
}

pub(super) fn ident(part: &l::PathPart, expected: &str) -> bool {
    matches!(part, l::PathPart::Ident { ident: (name, id) } if name == expected && id == 0)
}

/// Routing only. Neither path can authorize a call without its declaration,
/// lifetime and use-site witnesses.
pub(crate) fn text_view_candidate(d: &l::Declaration) -> bool {
    matches!(d.item_meta.name.as_slice(), [a,b,l::PathPart::Other(_),e]
        if ident(e, "as_bytes") && (ident(a, "core") && ident(b, "str")
            || ident(a, "alloc") && ident(b, "string")))
}

/// Link the borrowed receiver to Charon's unique builtin str declaration.
/// Receiver and returned slice must share a lifetime and neither may be mutable.
fn str_as_bytes(
    source: &l::Source,
    d: &l::Declaration,
    implementation: &Value,
) -> Result<Intrinsic> {
    let mut views = source.translated.type_decls.iter().flatten().filter(|ty| {
        matches!(ty.item_meta.name.as_slice(), [l::PathPart::Builtin { builtin: (name, _) }] if name == "Str")
    });
    let view = views.next().ok_or("missing builtin str for as_bytes")?;
    owned_text::Intrinsics::check_builtin_view(view)?;
    let mut empty = params(json!([]));
    empty["types"] = json!([]);
    let mut scope = empty.clone();
    scope["regions"] = json!([{"index":0,"name":null,"variance":"Invariant",
        "mutability":"Unknown","late_bound":true}]);
    let text = tagged(
        json!({"Adt":{"id":view.def_id,"builtin":"Str","generics":generic_args(json!([]))}}),
    );
    let exact =
        json!({"Impl":{"Ty":{"params":empty,"skip_binder":text,"kind":"InherentImplBlock"}}});
    if views.next().is_some()
        || view.item_meta.is_local
        || view.item_meta.is_extern
        || !source
            .translated
            .type_decls
            .get(view.def_id)
            .and_then(Option::as_ref)
            .is_some_and(|decl| std::ptr::eq(decl, view))
        || *implementation != exact
        || d.src != json!({"InherentImpl":{"self_ty":text}})
        || serde_json::to_value(&d.generics).ok() != Some(scope)
        || d.signature != signature(json!([reference(text)]), reference(sliced(uint("U8"))))
    {
        return Err("str::as_bytes declaration mismatch".into());
    }
    Ok(Intrinsic::AsBytes(view.def_id))
}

/// Validate foreign declaration provenance, generic signature and the indexed
/// trait/implementation identity. IDs are resolved in this input, never pinned
/// to the scanner fixture's numeric declaration ordering.
pub(crate) fn identify(source: &l::Source) -> Result<Intrinsics> {
    identify_index(source, None)
}

/// Keep range evidence separate from ordinary single-element reads.
pub(crate) fn identify_index(source: &l::Source, range: Option<&Value>) -> Result<Intrinsics> {
    let index_ty = range.cloned().unwrap_or_else(|| uint("Usize"));
    let output = |ty| if range.is_some() { sliced(ty) } else { ty };
    let mut out = Intrinsics::new();
    for d in source.translated.fun_decls.iter().flatten() {
        let is_len = d.item_meta.lang_item.as_deref() == Some("SliceLen");
        let is_empty = matches!(d.item_meta.name.as_slice(), [a,b,l::PathPart::Other(_),e]
            if ident(a, "core") && ident(b, "slice") && ident(e, "is_empty"));
        let as_bytes = match d.item_meta.name.as_slice() {
            [a, b, l::PathPart::Other(implementation), e]
                if ident(a, "core") && ident(b, "str") && ident(e, "as_bytes") =>
            {
                Some(implementation)
            }
            _ => None,
        };
        let is_index = matches!(d.item_meta.name.as_slice(),[a,b,c,l::PathPart::Other(_),e] if a.ident()==Some("core") && b.ident()==Some("slice") && c.ident()==Some("index") && e.ident()==Some("index"));
        if !is_len && !is_index && !is_empty && as_bytes.is_none() {
            continue;
        }
        let candidate = (|| -> Result<Intrinsic> {
            if d.item_meta.is_local || d.item_meta.is_extern || d.body != json!("Opaque") {
                return Err("byte slice intrinsic must be foreign opaque".into());
            }
            if (is_empty || as_bytes.is_some())
                && (!d.item_meta.attr_info.public
                    || d.item_meta.opacity != "Foreign"
                    || d.item_meta.lang_item.is_some()
                    || !d.item_meta.diagnostic_item.is_null())
            {
                return Err("unexpected readonly byte method metadata".into());
            }
            if let Some(implementation) = as_bytes {
                return str_as_bytes(source, d, implementation);
            }
            let mut generics = params(
                json!([{"index":0,"name":null,"variance":if is_index {"Invariant"} else {"Covariant"},"mutability":"Unknown","late_bound":true}]),
            );
            generics["outlives"] = json!([{"regions":[],"outlives":[],"skip_binder":[{"Llo":variable()},{"Var":{"Free":0}}]}]);
            if serde_json::to_value(&d.generics).map_err(|e| e.to_string())? != generics {
                return Err("byte slice intrinsic generic signature mismatch".into());
            }
            let kind = if is_len || is_empty {
                let expected_impl = json!({"Impl":{"Ty":{"params":params(json!([])),"skip_binder":sliced(tagged(json!({"TypeVar":{"Bound":[0,0]}}))),"kind":"InherentImplBlock"}}});
                let (name, output, kind) = if is_empty {
                    (
                        "is_empty",
                        tagged(json!({"Scalar":"Bool"})),
                        Intrinsic::Empty,
                    )
                } else {
                    ("len", uint("Usize"), Intrinsic::Length)
                };
                if !matches!(d.item_meta.name.as_slice(),[a,b,l::PathPart::Other(v),e] if a.ident()==Some("core") && b.ident()==Some("slice") && e.ident()==Some(name) && v==&expected_impl)
                    || d.src != json!({"InherentImpl":{"self_ty":sliced(variable())}})
                    || d.signature != signature(json!([reference(sliced(variable()))]), output)
                {
                    return Err(if is_empty {
                        "byte slice is_empty declaration mismatch"
                    } else {
                        "byte slice length declaration mismatch"
                    }
                    .into());
                }
                kind
            } else {
                let src = d
                    .src
                    .get("TraitImpl")
                    .ok_or("byte slice index requires trait implementation")?;
                let imp = src
                    .pointer("/impl_ref/id")
                    .and_then(Value::as_u64)
                    .ok_or("missing byte slice implementation")?;
                let trait_id = src
                    .pointer("/trait_ref/id")
                    .and_then(Value::as_u64)
                    .ok_or("missing byte slice trait")?;
                let args = generic_args(json!([index_ty, sliced(variable()), output(variable())]));
                let expected_src = json!({"TraitImpl":{"impl_ref":{"id":imp,"generics":generic_args(json!([variable()]))},"trait_ref":{"id":trait_id,"generics":args},"item_id":4,"reuses_default":false}});
                let bound = tagged(json!({"TypeVar":{"Bound":[0,0]}}));
                let expected_impl = json!({"Impl":{"Trait":{"impl_id":imp,"impl_trait":{"Untagged":{"params":params(json!([])),"skip_binder":{"id":trait_id,"generics":generic_args(json!([index_ty,sliced(bound.clone()),output(bound)]))},"kind":"TraitImplBlock"}},"is_negative":false}}});
                let l::PathPart::Other(path_impl) = &d.item_meta.name[3] else {
                    unreachable!()
                };
                if path_impl != &expected_impl
                    || d.src != expected_src
                    || d.signature
                        != signature(
                            json!([index_ty, reference(sliced(variable()))]),
                            reference(output(variable())),
                        )
                {
                    return Err("byte slice index declaration mismatch".into());
                }
                let traits: Vec<_> = source
                    .translated
                    .trait_decls
                    .iter()
                    .flatten()
                    .filter(|t| t.def_id as u64 == trait_id)
                    .collect();
                if traits.len() != 1
                    || traits[0].item_meta.is_local
                    || traits[0].item_meta.is_extern
                    || !named(
                        &traits[0].item_meta,
                        &["core", "slice", "index", "SliceIndex"],
                    )
                {
                    return Err("byte slice trait identity mismatch".into());
                }
                let details = &traits[0].details;
                let mut trait_params = params(json!([]));
                trait_params["types"] = json!([{"index":0,"name":"Self","variance":"Unknown"},{"index":1,"name":"T","variance":"Unknown"},{"index":2,"name":"Self_Output","variance":"Invariant"}]);
                if details.get("src") != Some(&json!("Normal"))
                    || details.get("is_unsafe") != Some(&json!(true))
                    || details.get("is_auto") != Some(&json!(false))
                    || details.get("generics") != Some(&trait_params)
                {
                    return Err("byte slice trait definition mismatch".into());
                }
                let methods = details
                    .get("methods")
                    .and_then(Value::as_array)
                    .ok_or("missing byte slice trait methods")?;
                let index_methods = methods
                    .iter()
                    .filter(|m| m.get("kind") == Some(&json!({"TraitMethod":[trait_id,4]})))
                    .collect::<Vec<_>>();
                let tv = |id| tagged(json!({"TypeVar":{"Free":id}}));
                let rr = |id| tagged(json!({"Ref":[{"Var":{"Bound":[0,0]}},tv(id),"Shared"]}));
                let expected_sig = signature(json!([tv(0), rr(1)]), rr(2));
                if index_methods.len() != 1
                    || index_methods[0].pointer("/skip_binder/name") != Some(&json!("index"))
                    || index_methods[0].pointer("/skip_binder/signature") != Some(&expected_sig)
                    || index_methods[0].pointer("/skip_binder/default") != Some(&Value::Null)
                {
                    return Err("byte slice trait index signature mismatch".into());
                }
                let implementations = source
                    .translated
                    .trait_impls
                    .as_ref()
                    .ok_or("missing byte slice implementation table")?;
                let matching: Vec<_> = implementations
                    .iter()
                    .filter(|t| t.get("def_id") == Some(&json!(imp)))
                    .collect();
                if matching.len() != 1 {
                    return Err("byte slice implementation identity mismatch".into());
                }
                let i = matching[0];
                let meta: l::ItemMeta = serde_json::from_value(
                    i.get("item_meta")
                        .cloned()
                        .ok_or("missing slice implementation metadata")?,
                )
                .map_err(|e| e.to_string())?;
                let method = i
                    .get("methods")
                    .and_then(Value::as_array)
                    .ok_or("missing slice index methods")?
                    .iter()
                    .filter(|m| m.get("kind") == Some(&json!({"TraitMethod":[trait_id,4]})))
                    .collect::<Vec<_>>();
                let expected_method = json!({
                    "params":{"regions":[{"index":0,"name":null,"variance":"Invariant","mutability":"Unknown","late_bound":true}],"types":[],"const_generics":[],"trait_clauses":[],"outlives":[],"trait_type_constraints":[]},
                    "skip_binder":{"id":d.def_id,"generics":{"regions":[{"Var":{"Bound":[0,0]}}],"types":[variable()],"const_generics":[],"trait_refs":[]}},
                    "kind":{"TraitMethod":[trait_id,4]}
                });
                let valid_impl_path = matches!(meta.name.as_slice(),[a,b,c,l::PathPart::Other(v)] if a.ident()==Some("core") && b.ident()==Some("slice") && c.ident()==Some("index") && v==&expected_impl);
                if !valid_impl_path
                    || meta.is_local
                    || meta.is_extern
                    || i.get("src") != Some(&json!("Normal"))
                    || i.get("is_negative") != Some(&json!(false))
                    || i.get("is_unsafe") != Some(&json!(true))
                    || i.get("impl_trait") != Some(&json!({"id":trait_id,"generics":args}))
                    || i.get("generics") != Some(&params(json!([])))
                    || method.len() != 1
                    || method[0] != &expected_method
                {
                    return Err("byte slice index implementation mismatch".into());
                }
                Intrinsic::Index
            };
            Ok(kind)
        })();
        if out.insert(d.def_id, candidate).is_some() {
            return Err("duplicate byte slice intrinsic identity".into());
        }
    }
    Ok(out)
}
/// Identify a method for routing and structural plans. Actual calls additionally
/// require the cleanup proof checked by `validate_call`.
pub(crate) fn intrinsic(
    call: &l::CallStatement,
    entries: &Intrinsics,
) -> Result<Option<Intrinsic>> {
    let Some(candidate) = entries.get(&function_id(call)) else {
        return Ok(None);
    };
    let kind = *candidate.as_ref().map_err(Clone::clone)?;
    let l::Function::Regular(r) = &call.call.func;
    let types = if let Intrinsic::AsBytes(view) = kind {
        let [l::Operand::Move(receiver)] = call.call.args.as_slice() else {
            return Err("str::as_bytes requires one shared string view".into());
        };
        if !matches!(receiver.kind, l::PlaceKind::Local(_))
            || !promoted_str::shared_ref(receiver.ty.get())
            || !matches!(receiver.ty.get(), l::Type::Ref(_, base, _)
                if matches!(base.get(), l::Type::Adt(adt) if adt.id == view))
            || !matches!(call.dest.kind, l::PlaceKind::Local(_))
            || !slice(call.dest.ty.get())
        {
            return Err("str::as_bytes requires a shared local receiver and byte result".into());
        }
        vec![]
    } else {
        if kind == Intrinsic::Empty
            && (!matches!(call.call.args.as_slice(), [l::Operand::Move(p)]
                if matches!(p.kind, l::PlaceKind::Local(_)) && slice(p.ty.get()))
                || !matches!(call.dest.kind, l::PlaceKind::Local(_))
                || !matches!(call.dest.ty.get(), l::Type::Scalar(l::Scalar::Bool)))
        {
            return Err(
                "byte slice is_empty requires a shared local receiver and bool result".into(),
            );
        }
        vec![uint("U8")]
    };
    let valid_region = matches!(r.generics.get("regions").map(Vec::as_slice),Some([v]) if v=="Erased" || v.as_object().is_some_and(|o| o.len()==1 && o.get("Body").and_then(Value::as_u64).is_some()));
    if r.generics.len() != 4
        || !valid_region
        || r.generics.get("types") != Some(&types)
        || r.generics.get("const_generics") != Some(&vec![])
        || r.generics.get("trait_refs") != Some(&vec![])
        || call.call.safety != json!("Inherit")
    {
        return Err("byte slice intrinsic call metadata mismatch".into());
    }
    Ok(Some(kind))
}

pub(crate) fn validate_call(
    call: &l::CallStatement,
    entries: &Intrinsics,
    drops: &optional_drops::Plan,
) -> Result<Option<Intrinsic>> {
    let Some(kind) = intrinsic(call, entries)? else {
        return Ok(None);
    };
    let cleanup = &call.on_unwind.statements;
    let resume = cleanup.split_last().is_some_and(|(last, prefix)| {
        matches!(last.kind, l::StatementKind::UnwindResume)
            && prefix
                .iter()
                .all(|s| matches!(s.kind, l::StatementKind::StorageDead(_)))
    });
    let ub =
        matches!(cleanup.as_slice(),[s] if matches!(s.kind,l::StatementKind::UndefinedBehavior));
    if !(resume || kind == Intrinsic::Index && ub || drops.call_has_elidable_cleanup(call)) {
        return Err("byte slice intrinsic unwind mismatch".into());
    }
    Ok(Some(kind))
}
// Dispatch only slice-shaped borrows to the strict byte validator. Checking
// both annotations keeps malformed slice candidates on their existing refusal
// paths; unrelated references retain the original statement/effect refusal.
pub(crate) fn borrow_candidate(b: &l::Borrow) -> bool {
    matches!(b.place.ty.get(), l::Type::Slice(..))
        || matches!(&b.place.kind, l::PlaceKind::Projection(base, l::Projection::Deref)
            if matches!(base.ty.get(), l::Type::Ref(_, inner, _)
                if matches!(inner.get(), l::Type::Slice(..))))
}
/// Check the fat metadata read against the very same typed base place.
pub(crate) fn reborrow(b: &l::Borrow) -> Result<&l::Place> {
    let l::PlaceKind::Projection(base, l::Projection::Deref) = &b.place.kind else {
        return Err("byte slice requires shared dereference reborrow".into());
    };
    if !matches!(b.kind, l::BorrowKind::Shared)
        || !slice(base.ty.get())
        || !matches!(base.kind, l::PlaceKind::Local(_))
        || !matches!(b.place.ty.get(),l::Type::Slice(t,None) if byte(t.get()))
    {
        return Err("unsupported byte slice reborrow".into());
    }
    let metadata = b
        .ptr_metadata
        .get("Read")
        .filter(|_| b.ptr_metadata.as_object().is_some_and(|o| o.len() == 1))
        .ok_or("byte slice requires fat pointer metadata read")?;
    let p: l::Place = serde_json::from_value(metadata.clone())
        .map_err(|_| "malformed byte slice pointer metadata")?;
    let l::PlaceKind::Projection(meta_base, l::Projection::PtrMetadata) = &p.kind else {
        return Err("byte slice requires pointer metadata projection".into());
    };
    if !matches!(ty(p.ty.get()), Ok(c::Type::UInt(c::UInt::Usize)))
        || !slice(meta_base.ty.get())
        || !matches!((&base.kind,&meta_base.kind),(l::PlaceKind::Local(a),l::PlaceKind::Local(b)) if a==b)
    {
        return Err("byte slice pointer metadata base/type mismatch".into());
    }
    Ok(base)
}
#[derive(Default)]
pub(crate) struct Plan {
    pub locals: BTreeSet<l::Id>,
}
impl Plan {
    /// Raw occurrence counting includes original unreachable statements and
    /// unwind bodies. A reference local has exactly two place occurrences:
    /// producer destination, then the immediately following dereference read.
    pub fn build(body: &l::StructuredBody, raw: &Value, entries: &Intrinsics) -> Result<Self> {
        let mut plan = Self::default();
        fn visit(
            block: &l::Block,
            plan: &mut Plan,
            entries: &Intrinsics,
            bound: u64,
        ) -> Result<()> {
            for (n, s) in block.statements.iter().enumerate() {
                match &s.kind {
                    l::StatementKind::Call(call)
                        if matches!(
                            intrinsic(call, entries)?,
                            Some(Intrinsic::AsBytes(_) | Intrinsic::Empty)
                        ) =>
                    {
                        let l::Function::Regular(method) = &call.call.func;
                        let [l::Operand::Move(receiver)] = call.call.args.as_slice() else {
                            return Err("missing readonly byte method receiver".into());
                        };
                        if !wire_views::body_region(&method.generics["regions"][0], bound)
                            || [receiver, &call.dest].iter().any(|p| {
                                matches!(p.ty.get(), l::Type::Ref(region, _, _) if !wire_views::body_region(region, bound))
                            })
                        {
                            return Err("invalid readonly byte method region".into());
                        }
                    }
                    l::StatementKind::Call(call)
                        if intrinsic(call, entries)? == Some(Intrinsic::Index) =>
                    {
                        let l::PlaceKind::Local(id) = call.dest.kind else {
                            return Err("byte index reference destination must be local".into());
                        };
                        if !byte_ref(call.dest.ty.get()) || !plan.locals.insert(id) {
                            return Err("byte index requires a unique reference producer".into());
                        }
                        let Some(next) = block.statements.get(n + 1) else {
                            return Err("byte index reference must be immediately read".into());
                        };
                        let l::StatementKind::Assign(_, l::Rvalue::Use(l::Operand::Copy(p, _), _)) =
                            &next.kind
                        else {
                            return Err("byte index reference must be immediately copied through dereference".into());
                        };
                        let l::PlaceKind::Projection(base, l::Projection::Deref) = &p.kind else {
                            return Err("byte index reference read requires dereference".into());
                        };
                        if !byte(p.ty.get())
                            || !byte_ref(base.ty.get())
                            || !matches!(base.kind,l::PlaceKind::Local(i) if i==id)
                        {
                            return Err("byte index reference immediate read mismatch".into());
                        }
                    }
                    l::StatementKind::Loop(b) => visit(b, plan, entries, bound)?,
                    l::StatementKind::Switch(s) => {
                        for b in &s.branches {
                            visit(b, plan, entries, bound)?;
                        }
                    }
                    _ => {}
                }
            }
            Ok(())
        }
        let bound = raw["Structured"]["bound_body_regions"]
            .as_u64()
            .unwrap_or(0);
        visit(&body.body, &mut plan, entries, bound)?;
        for id in &plan.locals {
            if body
                .locals
                .locals
                .iter()
                .filter(|l| l.index == *id && byte_ref(l.ty.get()))
                .count()
                != 1
                || super::local_place_occurrences(raw, *id) != 2
            {
                return Err("byte index reference local/occurrence mismatch".into());
            }
        }
        for local in &body.locals.locals {
            if byte_ref(local.ty.get())
                && (!plan.locals.contains(&local.index)
                    || super::local_place_occurrences(raw, local.index) != 2)
            {
                return Err("byte reference escapes immediate index-read plan".into());
            }
        }
        Ok(plan)
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    fn fixture() -> Value {
        serde_json::from_str(include_str!("fixtures/byte-scanner.json")).unwrap()
    }
    fn decl(v: &mut Value, id: u64) -> &mut Value {
        v["translated"]["fun_decls"]
            .as_array_mut()
            .unwrap()
            .iter_mut()
            .filter_map(|slot| slot.get_mut("Ok"))
            .find(|d| d["def_id"] == id)
            .unwrap()
    }
    fn loop_body(v: &mut Value) -> &mut Vec<Value> {
        decl(v, 20)["body"]["Structured"]["body"]["statements"][6]["kind"]["Loop"]["statements"]
            .as_array_mut()
            .unwrap()
    }
    fn compile(v: &Value) -> Result<c::CompilationUnit> {
        llbc_emit_js::compilation::compile("llbc",&serde_json::to_vec(v).unwrap(),br#"{"roots":["scan"],"exports":[{"name":"scan","function":0}],"boundary":"checked_rust_scalars"}"#)
    }
    #[test]
    fn readonly_scanner_slice_operations_and_results() {
        let unit = compile(&fixture()).unwrap();
        let operations = unit.functions()[0]
            .ir()
            .blocks
            .iter()
            .flat_map(|b| &b.instructions)
            .map(|i| &i.operation)
            .collect::<Vec<_>>();
        assert!(
            operations
                .iter()
                .any(|o| matches!(o, c::Operation::ByteSliceLength(_)))
        );
        assert!(
            operations
                .iter()
                .any(|o| matches!(o, c::Operation::ByteSliceGet { .. }))
        );
        assert!(
            operations
                .iter()
                .any(|o| matches!(o, c::Operation::Copy(_)))
        );
        for (bytes, phase, headings, expected_phase, expected_headings) in [
            (b"".as_slice(), 0, 0, 0, 0),
            (b"# one\n## two\n# three\n".as_slice(), 0, 0, 0, 2),
            (b" ".as_slice(), 1, 4, 2, 5),
            (b"\xff\x00".as_slice(), 0, 2, 2, 2),
        ] {
            let result = unit
                .execute(
                    c::FunctionId(0),
                    &[
                        c::Value::bytes(bytes.to_vec()),
                        c::Value::UInt {
                            ty: c::UInt::U32,
                            value: phase,
                        },
                        c::Value::UInt {
                            ty: c::UInt::U32,
                            value: headings,
                        },
                    ],
                    100_000,
                )
                .unwrap();
            let c::Value::Record(record) = result else {
                panic!("scanner must return ScanState")
            };
            assert_eq!(
                record.fields(),
                &[
                    c::Value::UInt {
                        ty: c::UInt::U32,
                        value: expected_phase
                    },
                    c::Value::UInt {
                        ty: c::UInt::U32,
                        value: expected_headings
                    }
                ]
            );
        }
        assert!(matches!(
            unit.execute(
                c::FunctionId(0),
                &[
                    c::Value::bytes(b"# ".to_vec()),
                    c::Value::UInt {
                        ty: c::UInt::U32,
                        value: 0
                    },
                    c::Value::UInt {
                        ty: c::UInt::U32,
                        value: u32::MAX.into()
                    }
                ],
                100_000
            ),
            Err(c::ExecutionError::Trap(c::Trap::Overflow))
        ));
    }
    #[test]
    fn slice_intrinsic_and_reference_mutations_refuse() {
        for mutation in 0..26 {
            let mut v = fixture();
            match mutation {
                0 => decl(&mut v, 22)["signature"]["output"] = uint("U32"),
                1 => decl(&mut v, 8)["signature"]["inputs"][0] = uint("U32"),
                2 => decl(&mut v, 8)["src"]["TraitImpl"]["reuses_default"] = json!(true),
                3 => decl(&mut v, 8)["generics"]["trait_clauses"] = json!([{}]),
                4 => loop_body(&mut v)[24]["kind"]["Call"]["call"]["safety"] = json!("Unsafe"),
                5 => loop_body(&mut v)[24]["kind"]["Call"]["call"]["args"]
                    .as_array_mut()
                    .unwrap()
                    .swap(0, 1),
                6 => {
                    loop_body(&mut v)[24]["kind"]["Call"]["call"]["func"]["Regular"]["kind"]["Fun"] =
                        json!(999)
                }
                7 => {
                    loop_body(&mut v)[24]["kind"]["Call"]["call"]["func"]["Regular"]["generics"]["types"] =
                        json!([uint("U32")])
                }
                8 => loop_body(&mut v)[24]["kind"]["Call"]["on_unwind"]["statements"]
                    .as_array_mut()
                    .unwrap()
                    .insert(0, json!({"kind":{"StorageDead":1}})),
                9 => {
                    loop_body(&mut v)[9]["kind"]["Call"]["on_unwind"]["statements"][0]["kind"] =
                        json!({"StorageDead":999})
                }
                10 => {
                    loop_body(&mut v)[8]["kind"]["Assign"][1]["Ref"]["ptr_metadata"] = json!("Unit")
                }
                11 => {
                    loop_body(&mut v)[8]["kind"]["Assign"][1]["Ref"]["ptr_metadata"]["Read"]["kind"]
                        ["Projection"][0]["kind"]["Local"] = json!(2)
                }
                12 => loop_body(&mut v)[8]["kind"]["Assign"][1]["Ref"]["kind"] = json!("Mut"),
                13 => {
                    loop_body(&mut v)[24]["kind"]["Call"]["dest"]["ty"]["Untagged"]["Ref"][2] =
                        json!("Mut")
                }
                14 => {
                    let base=loop_body(&mut v)[25]["kind"]["Assign"][1]["Use"][0]["Copy"][0]["kind"]["Projection"][0].clone();
                    loop_body(&mut v).insert(26, json!({"kind":{"Borrowck":{"FakeRead":base}}}));
                }
                15 => loop_body(&mut v).insert(25, json!({"kind":{"StorageDead":21}})),
                16 => decl(&mut v, 22)["item_meta"]["is_local"] = json!(true),
                17 => {
                    v["translated"]["trait_impls"][0]["Ok"]["methods"][4]["skip_binder"]["id"] =
                        json!(999)
                }
                18 => {
                    v["translated"]["trait_decls"][0]["Ok"]["item_meta"]["name"]["Untagged"]["elem"] =
                        json!({"Ident":["OtherTrait",0]})
                }
                19 => {
                    loop_body(&mut v)[24]["kind"]["Call"]["call"]["args"][1]["Move"]["ty"]["Untagged"]
                        ["Ref"][1] = sliced(uint("U32"))
                }
                20 => decl(&mut v, 20)["generics"]["regions"][0]["late_bound"] = json!(false),
                21 => decl(&mut v, 20)["generics"]["outlives"] = json!([{}]),
                22 => {
                    decl(&mut v, 20)["signature"]["inputs"][0]["Untagged"]["Ref"][0] =
                        json!({"Var":{"Free":1}})
                }
                23 => decl(&mut v, 20)["generics"]["regions"][0]["index"] = json!(1),
                24 => {
                    v["translated"]["trait_decls"][0]["Ok"]["methods"][4]["skip_binder"]["signature"]
                        ["output"] = uint("U8")
                }
                _ => {
                    v["translated"]["trait_impls"][0]["Ok"]["methods"][4]["skip_binder"]["generics"]
                        ["types"] = json!([uint("U32")])
                }
            }
            assert!(
                compile(&v).is_err(),
                "mutation {mutation} unexpectedly admitted"
            );
        }
    }
    #[test]
    fn unused_unsupported_foreign_index_candidates_do_not_hide_selected_checks() {
        let mut v = fixture();
        let mut unused = decl(&mut v, 8).clone();
        unused["def_id"] = json!(999);
        unused["signature"]["inputs"][0] = uint("U32");
        v["translated"]["fun_decls"]
            .as_array_mut()
            .unwrap()
            .push(json!({"Ok":unused}));
        compile(&v).unwrap();
        loop_body(&mut v)[24]["kind"]["Call"]["call"]["func"]["Regular"]["kind"]["Fun"] =
            json!(999);
        assert!(compile(&v).is_err());
    }
    #[test]
    fn malformed_intrinsic_declaration_refuses_even_in_constant_dead_source() {
        let mut v = fixture();
        let mut length = loop_body(&mut v)[9]["kind"]["Call"].clone();
        length["call"]["args"][0]["Move"]["kind"]["Local"] = json!(1);
        let boolean = tagged(json!({"Scalar":"Bool"}));
        let constant = |value| tagged(json!({"kind":{"Bool":value},"ty":boolean}));
        let dead = json!({"kind":{"Switch":{
            "data":{"scrutinee":{"Value":{"Const":constant(false)}},"branches":[[constant(false),1]],"fallback":0},
            "branches":[{"statements":[{"kind":{"Call":length}}]},{"statements":[]}]
        }}});
        decl(&mut v, 20)["body"]["Structured"]["body"]["statements"]
            .as_array_mut()
            .unwrap()
            .insert(6, dead);
        compile(&v).unwrap();
        decl(&mut v, 22)["signature"]["output"] = uint("U32");
        assert!(
            compile(&v)
                .unwrap_err()
                .contains("byte slice length declaration mismatch")
        );
    }
    #[test]
    fn unrelated_reference_effects_keep_original_refusal_with_slice_intrinsics() {
        let entries = Intrinsics::from([(22, Ok(Intrinsic::Length))]);
        let str_type = tagged(json!({"Adt":{"id":9,"builtin":"Str","generics":{}}}));
        let array_type = tagged(json!({"Array":[uint("U8"),null,null]}));
        for ty in [uint("U32"), str_type, array_type] {
            let block: l::Block = serde_json::from_value(json!({"statements":[{"kind":{"Assign":[
                {"kind":{"Local":2},"ty":reference(ty.clone())},
                {"Ref":{"place":{"kind":{"Local":1},"ty":ty},"kind":"Shared","ptr_metadata":null}}
            ]}}]}))
            .unwrap();
            for byte_intrinsics in [entries.clone(), Intrinsics::new()] {
                let records = RecordContext {
                    shared_profile: Some(c::PointerWidth::Bits64),
                    byte_intrinsics,
                    ..RecordContext::default()
                };
                assert_eq!(
                    scan_with(
                        &block,
                        &records,
                        &optional_drops::Plan::default(),
                        false,
                        None
                    )
                    .unwrap_err(),
                    "scalar Core refuses statement/effect"
                );
            }
        }
    }
    #[test]
    fn malformed_slice_borrow_shapes_keep_specific_refusal_causes() {
        let mut non_deref = fixture();
        loop_body(&mut non_deref)[8]["kind"]["Assign"][1]["Ref"]["place"]["kind"] =
            json!({"Local":1});
        assert_eq!(
            compile(&non_deref).unwrap_err(),
            "byte slice requires shared dereference reborrow"
        );
        let mut wrong_pointee = fixture();
        loop_body(&mut wrong_pointee)[8]["kind"]["Assign"][1]["Ref"]["place"]["ty"] = uint("U32");
        assert_eq!(
            compile(&wrong_pointee).unwrap_err(),
            "unsupported byte slice reborrow"
        );
    }
    #[test]
    fn ordinary_calls_still_refuse_undefined_behavior_unwind() {
        let mut v = fixture();
        let raw = loop_body(&mut v)[24]["kind"]["Call"].clone();
        let mut call: l::CallStatement = serde_json::from_value(raw).unwrap();
        let l::Function::Regular(r) = &mut call.call.func;
        r.generics.values_mut().for_each(Vec::clear);
        assert!(
            direct_call(&call, false)
                .unwrap_err()
                .contains("unwind effects")
        );
    }
}
