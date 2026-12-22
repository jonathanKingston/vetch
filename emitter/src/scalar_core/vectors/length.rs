//! Exact total Vec::len intrinsic and lexically adjacent, nonescaping shared loans.
//! This models a captured immutable vector value, not a general Rust reference.
use super::{Intrinsics, Result, l, vector};
use crate::scalar_core::{RecordContext, local_place_occurrences};
use serde_json::{Value, json};
use std::collections::BTreeSet;

pub(super) fn candidate(d: &l::Declaration) -> bool {
    matches!(d.item_meta.name.as_slice(), [a,b,_,m] if a.ident()==Some("alloc") && b.ident()==Some("vec") && m.ident()==Some("len"))
}
fn parameters(regions: Value) -> Value {
    json!({"regions":regions,"types":[{"index":0,"name":"T","variance":"Unknown"},{"index":1,"name":"A","variance":"Unknown"}],"const_generics":[],"trait_clauses":[],"outlives":[],"trait_type_constraints":[]})
}
pub(super) fn check_declaration(id: l::Id, d: &l::Declaration) -> Result<()> {
    check_standard_vec_method(id, d, StandardVecMethod::Len)
}

#[derive(Clone, Copy)]
pub(super) enum StandardVecMethod {
    Len,
    Remove,
    Pop(l::Id),
}

pub(super) fn check_standard_vec_method(
    id: l::Id,
    d: &l::Declaration,
    method: StandardVecMethod,
) -> Result<()> {
    let var = json!({"Untagged":{"TypeVar":{"Free":0}}});
    let bound = json!({"Untagged":{"TypeVar":{"Bound":[0,0]}}});
    let usize_type = json!({"Untagged":{"Scalar":{"Integer":{"Unsigned":"Usize"}}}});
    let ty = vector(id, var.clone());
    let (name, inputs, output) = match method {
        StandardVecMethod::Len => (
            "len",
            json!([{"Untagged":{"Ref":[{"Var":{"Free":0}},ty,"Shared"]}}]),
            usize_type,
        ),
        StandardVecMethod::Pop(option) => (
            "pop",
            json!([{"Untagged":{"Ref":[{"Var":{"Free":0}},ty,"Mut"]}}]),
            json!({"Untagged":{"Adt":{"id":option,"generics":super::args(var),"builtin":null}}}),
        ),
        StandardVecMethod::Remove => (
            "remove",
            json!([{"Untagged":{"Ref":[{"Var":{"Free":0}},ty,"Mut"]}}, usize_type]),
            var,
        ),
    };
    let mut generics = parameters(
        json!([{"index":0,"name":null,"variance":"Covariant","mutability":"Unknown","late_bound":true}]),
    );
    generics["outlives"] = json!((0..2).map(|n| json!({"regions":[],"outlives":[],"skip_binder":[{"Lub":{"Untagged":{"TypeVar":{"Free":n}}}},{"Var":{"Free":0}}]})).collect::<Vec<_>>());
    let expected_impl = json!({"Impl":{"Ty":{"params":parameters(json!([])),"skip_binder":vector(id,bound),"kind":"InherentImplBlock"}}});
    if !matches!(d.item_meta.name.as_slice(), [a,b,l::PathPart::Other(value),m]
        if a.ident()==Some("alloc") && b.ident()==Some("vec") && m.ident()==Some(name)
            && value == &expected_impl)
        || d.item_meta.is_local
        || d.item_meta.is_extern
        || d.body != "Opaque"
        || d.src != json!({"InherentImpl":{"self_ty":ty}})
        || d.signature
            != json!({"is_unsafe":false,"abi":"Rust","is_variadic":false,"inputs":inputs,"output":output})
        || serde_json::to_value(&d.generics).ok() != Some(generics)
    {
        return Err(format!(
            "Vec::{name} declaration identity or signature mismatch"
        ));
    }
    Ok(())
}
pub(super) fn panic_in_cleanup(source: &l::Source) -> Result<Option<l::Id>> {
    let mut ids = source.translated.fun_decls.iter().flatten().filter(|d| {
        d.item_meta.lang_item.as_deref()==Some("PanicInCleanup") && !d.item_meta.is_local && !d.item_meta.is_extern
        && matches!(d.item_meta.name.as_slice(),[a,b,c] if a.ident()==Some("core") && b.ident()==Some("panicking") && c.ident()==Some("panic_in_cleanup"))
        && d.src=="Normal" && d.body=="Opaque" && d.generics.values().all(Vec::is_empty)
        && d.signature==json!({"is_unsafe":false,"abi":"Rust","is_variadic":false,"inputs":[],"output":{"Untagged":"Never"}})
    }).map(|d| d.def_id);
    let first = ids.next();
    if ids.next().is_some() {
        return Err("ambiguous panic-in-cleanup declaration".into());
    }
    Ok(first)
}
impl Intrinsics {
    pub(crate) fn borrowed_element(&self, ty: &l::Type) -> Result<Option<l::Untagged<l::Type>>> {
        match ty {
            l::Type::Ref(_, inner, l::Mutability::Shared) => self.element(inner.get()),
            _ => Ok(None),
        }
    }
    pub(crate) fn validate_len_call(&self, call: &l::CallStatement) -> Result<bool> {
        let l::Function::Regular(target) = &call.call.func;
        let l::FunctionKind::Fun(id) = target.kind;
        let Some(checked) = self.lengths.get(&id) else {
            return Ok(false);
        };
        checked.clone()?;
        let [l::Operand::Move(input)] = call.call.args.as_slice() else {
            return Err("Vec::len requires one moved shared loan".into());
        };
        let l::Type::Ref(_, inner, l::Mutability::Shared) = input.ty.get() else {
            return Err("Vec::len requires a shared Vec reference".into());
        };
        let element = self
            .element_json(inner.get())?
            .ok_or("Vec::len requires a shared Vec reference")?;
        let allocator = self
            .global_allocator
            .ok_or("Vec::len requires Global allocator provenance")?;
        let regions = target
            .generics
            .get("regions")
            .ok_or("Vec::len missing region")?;
        if !matches!(regions.as_slice(),[r] if r.as_object().is_some_and(|o|o.len()==1) && r["Body"].as_u64().is_some())
            || target.generics.len() != 4
            || target.generics.get("types")
                != Some(&vec![element.clone(), vector_allocator(allocator)])
            || !["const_generics", "trait_refs"]
                .iter()
                .all(|k| target.generics.get(*k).is_some_and(Vec::is_empty))
            || call.call.safety != "Inherit"
            || !matches!(call.dest.ty.get(), l::Type::Scalar(l::Scalar::Integer(l::IntegerType::Unsigned(w))) if w=="Usize")
        {
            return Err("Vec::len call instantiation mismatch".into());
        }
        Ok(true)
    }
}
pub(super) fn vector_allocator(id: l::Id) -> Value {
    json!({"Untagged":{"Adt":{"id":id,"generics":json!({"regions":[],"types":[],"const_generics":[],"trait_refs":[]}),"builtin":null}}})
}

#[derive(Default)]
pub(crate) struct Plan<'body> {
    pub(crate) locals: BTreeSet<l::Id>,
    wire_locals: BTreeSet<l::Id>,
    pub(crate) index: super::index::Plan,
    pub(crate) private: super::bounded_map::observations::Bound<'body>,
    cleanup: super::super::wire_drop::Cleanup,
}
impl<'body> Plan<'body> {
    pub(crate) fn wire_member_move(&self, statement: &l::Statement) -> Option<l::Id> {
        self.cleanup.owned_member_move(statement)
    }

    pub(crate) fn local_type(
        &self,
        id: l::Id,
        referent: &l::Type,
        records: &RecordContext<'_>,
    ) -> Result<core_ir::Type> {
        let owned = records.ty(referent)?;
        if self.wire_locals.contains(&id) && records.owned_traversal.is_none() {
            let Some(wire @ core_ir::Type::WireVector(_)) =
                crate::scalar_core::wire_field_type(owned)
            else {
                return Err("wire vectors require nominal record elements".into());
            };
            Ok(wire)
        } else {
            Ok(owned)
        }
    }

    pub(crate) fn build(
        body: &'body l::StructuredBody,
        raw: &Value,
        records: &RecordContext<'_>,
        appends: &super::super::vector_appends::Sites<'_>,
    ) -> Result<Self> {
        Self::build_with_private(body, raw, records, appends, Default::default())
    }

    pub(crate) fn build_with_private(
        body: &'body l::StructuredBody,
        raw: &Value,
        records: &RecordContext<'_>,
        appends: &super::super::vector_appends::Sites<'_>,
        private: super::bounded_map::observations::Bound<'body>,
    ) -> Result<Self> {
        let mut plan = Self {
            locals: private.vector_loans.clone(),
            private,
            cleanup: super::super::wire_drop::Cleanup::build(body, raw, records)?,
            ..Self::default()
        };
        let index_loans = super::index::candidate_loans(&body.body, records);
        let count = raw["Structured"]["bound_body_regions"]
            .as_u64()
            .unwrap_or(0);
        fn walk(
            block: &l::Block,
            raw: &Value,
            body: &l::StructuredBody,
            count: u64,
            records: &RecordContext<'_>,
            plan: &mut Plan,
            sites: (&super::super::vector_appends::Sites<'_>, &BTreeSet<l::Id>),
        ) -> Result<()> {
            let (appends, index_loans) = sites;
            for (i, s) in block.statements.iter().enumerate() {
                match &s.kind {
                    l::StatementKind::Assign(..) if appends.is_reservation(s) => {}
                    l::StatementKind::Assign(_, l::Rvalue::Ref(b))
                        if plan.private.capture(b) || plan.private.output_reservation(b) => {}
                    l::StatementKind::Assign(dest, l::Rvalue::Ref(b))
                        if records.vectors.element(b.place.ty.get())?.is_some() =>
                    {
                        if matches!(dest.kind, l::PlaceKind::Local(id) if index_loans.contains(&id))
                        {
                            continue;
                        }
                        check_borrow(b, records)?;
                        if !matches!(i.checked_sub(1).and_then(|n|block.statements.get(n)),Some(l::Statement{kind:l::StatementKind::StorageLive(local)}) if matches!(dest.kind,l::PlaceKind::Local(id) if id==*local))
                        {
                            return Err("Vec loan requires adjacent StorageLive".into());
                        }
                        let l::PlaceKind::Local(id) = dest.kind else {
                            return Err("Vec loan requires a fresh local".into());
                        };
                        let l::Type::Ref(region, inner, l::Mutability::Shared) = dest.ty.get()
                        else {
                            return Err("Vec loan requires shared destination".into());
                        };
                        let local = body
                            .locals
                            .locals
                            .iter()
                            .find(|l| l.index == id)
                            .ok_or("unknown Vec loan local")?;
                        if id <= body.locals.arg_count
                            || !plan.locals.insert(id)
                            || !same_vector(inner.get(), b.place.ty.get())
                            || !same_reference(local.ty.get(), dest.ty.get())
                            || region.as_object().is_none_or(|r| r.len() != 1)
                            || region["Body"].as_u64().is_none_or(|n| n >= count)
                        {
                            return Err("Vec loan destination or region mismatch".into());
                        }
                        let Some(l::Statement {
                            kind: l::StatementKind::Call(call),
                        }) = block.statements.get(i + 1)
                        else {
                            return Err("Vec loan must be immediately consumed by len".into());
                        };
                        if !records.vectors.validate_len_call(call)?
                            || !matches!(call.call.args.as_slice(),[l::Operand::Move(p)] if matches!(p.kind,l::PlaceKind::Local(other) if other==id) && same_reference(p.ty.get(),dest.ty.get()))
                            || !matches!(block.statements.get(i+2),Some(l::Statement{kind:l::StatementKind::StorageDead(other)}) if *other==id)
                            || local_place_occurrences(raw, id) != 2
                        {
                            return Err("Vec loan escapes or is not consumed exactly once".into());
                        }
                        let l::Function::Regular(target) = &call.call.func;
                        if target.generics["regions"][0]["Body"]
                            .as_u64()
                            .is_none_or(|n| n >= count)
                        {
                            return Err("Vec::len region out of scope".into());
                        }
                        if observed_field(&b.place, records, count)? {
                            if !matches!(call.dest.kind, l::PlaceKind::Local(_)) {
                                return Err("wire Vec::len requires a local result".into());
                            }
                            check_wire_cleanup(
                                &call.on_unwind,
                                body,
                                "wire Vec::len refuses unwind effects",
                                &plan.cleanup,
                            )?;
                            plan.wire_locals.insert(id);
                        } else {
                            check_cleanup(&call.on_unwind, body, count, records)?;
                        }
                    }
                    l::StatementKind::Switch(sw) => {
                        for branch in &sw.branches {
                            walk(branch, raw, body, count, records, plan, sites)?
                        }
                    }
                    l::StatementKind::Loop(b) => walk(b, raw, body, count, records, plan, sites)?,
                    _ => {}
                }
            }
            Ok(())
        }
        walk(
            &body.body,
            raw,
            body,
            count,
            records,
            &mut plan,
            (appends, &index_loans),
        )?;
        plan.index = super::index::Plan::build_with_private(body, raw, records, &plan.private)?;
        for loan in index_loans.difference(&plan.private.vector_loans) {
            plan.locals.insert(*loan);
            plan.wire_locals.insert(*loan);
        }
        Ok(plan)
    }
}
// A wire vector loan can only be captured from a field of one live shared
// host-record loan. Wire owner/loan lifetime is checked by wire_lifetime.
pub(super) fn observed_field(
    place: &l::Place,
    records: &RecordContext<'_>,
    count: u64,
) -> Result<bool> {
    if let Some(id) = records.owned_traversal {
        return Ok(
            matches!(&place.kind,l::PlaceKind::Projection(base,l::Projection::Field(None,_))
            if matches!(base.ty.get(),l::Type::Adt(adt) if adt.id==id)
                && matches!(&base.kind,l::PlaceKind::Projection(arg,l::Projection::Deref)
                    if matches!(arg.kind,l::PlaceKind::Local(1)) && matches!(arg.ty.get(),
                    l::Type::Ref(region,ty,l::Mutability::Shared) if super::super::wire_views::body_region(region,count)
                        && super::super::wire_views::same_record(ty.get(),base.ty.get())))),
        );
    }
    wire_field(place, records, count)
}

pub(crate) fn wire_field(
    place: &l::Place,
    records: &RecordContext<'_>,
    count: u64,
) -> Result<bool> {
    let l::PlaceKind::Projection(base, l::Projection::Field(None, _)) = &place.kind else {
        return Ok(false);
    };
    if !records.is_wire(base.ty.get()) {
        return Ok(false);
    }
    let l::PlaceKind::Projection(reference, l::Projection::Deref) = &base.kind else {
        return Err("wire Vec field requires one direct shared record loan".into());
    };
    if !matches!(reference.kind, l::PlaceKind::Local(_))
        || !matches!(reference.ty.get(),
            l::Type::Ref(region, referent, l::Mutability::Shared)
                if super::super::wire_views::same_record(referent.get(), base.ty.get())
                    && super::super::wire_views::body_region(region, count))
    {
        return Err("wire Vec field requires one direct shared record loan".into());
    }
    Ok(true)
}

pub(super) fn check_wire_cleanup(
    block: &l::Block,
    body: &l::StructuredBody,
    message: &str,
    witnessed: &super::super::wire_drop::Cleanup,
) -> Result<()> {
    if witnessed.certified(block)? {
        return Ok(());
    }
    // Rust Vec::len is total, but the checked wire field and its fresh length
    // are observable and may throw. Only inert lifetime markers may precede
    // the original resume. In particular no live destructor is bypassed.
    let refusal = || message.to_owned();
    let Some((last, prefix)) = block.statements.split_last() else {
        return Err(refusal());
    };
    if !matches!(last.kind, l::StatementKind::UnwindResume)
        || prefix.iter().any(|statement| {
            !matches!(statement.kind, l::StatementKind::StorageDead(id)
            if body.locals.locals.iter().any(|local| local.index == id))
        })
    {
        return Err(refusal());
    }
    Ok(())
}

pub(crate) fn check_borrow(b: &l::Borrow, records: &RecordContext<'_>) -> Result<()> {
    if !matches!(b.kind, l::BorrowKind::Shared)
        || records.vectors.element(b.place.ty.get())?.is_none()
    {
        return Err("Vec::len requires an immutable vector borrow".into());
    }
    let constant = &b.ptr_metadata["Const"]["Untagged"];
    let unit: l::Untagged<l::Type> = serde_json::from_value(constant["ty"].clone())
        .map_err(|_| "Vec loan requires unit pointer metadata")?;
    if b.ptr_metadata.as_object().is_none_or(|o| o.len() != 1)
        || b.ptr_metadata["Const"]
            .as_object()
            .is_none_or(|o| o.len() != 1)
        || constant.as_object().is_none_or(|o| o.len() != 2)
        || constant["kind"] != json!({"Adt":[null,[]]})
        || !matches!(unit.get(),l::Type::Adt(adt) if super::super::unit_adt(adt) && adt.generics.len()==4 && ["regions","types","const_generics","trait_refs"].iter().all(|key|adt.generics.get(*key).is_some_and(Vec::is_empty)))
    {
        return Err("Vec loan requires exact unit pointer metadata".into());
    }
    Ok(())
}
fn check_cleanup(
    block: &l::Block,
    body: &l::StructuredBody,
    count: u64,
    records: &RecordContext<'_>,
) -> Result<()> {
    let Some((last, prefix)) = block.statements.split_last() else {
        return Err("Vec::len requires unwind resume".into());
    };
    if !matches!(last.kind, l::StatementKind::UnwindResume) {
        return Err("Vec::len requires one final unwind resume".into());
    }
    let mut dropped = BTreeSet::new();
    for statement in prefix {
        match &statement.kind {
            l::StatementKind::StorageDead(id)
                if body.locals.locals.iter().any(|l| l.index == *id) => {}
            l::StatementKind::Drop {
                place,
                fn_ptr,
                kind,
                on_unwind,
            } => {
                let l::PlaceKind::Local(id) = place.kind else {
                    return Err("Vec::len cleanup requires a local vector".into());
                };
                if !dropped.insert(id) {
                    return Err("Vec::len cleanup repeats a vector drop".into());
                }
                let local = body
                    .locals
                    .locals
                    .iter()
                    .find(|l| l.index == id)
                    .ok_or("Vec::len cleanup unknown local")?;
                if !same_vector(local.ty.get(), place.ty.get()) {
                    return Err("Vec::len cleanup local type mismatch".into());
                }
                if !records
                    .vectors
                    .validate_drop_metadata(place, fn_ptr, kind)?
                {
                    return Err("Vec::len cleanup requires a vector drop".into());
                }
                if fn_ptr["generics"]["regions"][0]["Body"]
                    .as_u64()
                    .is_none_or(|n| n >= count)
                {
                    return Err("Vec::len cleanup region out of scope".into());
                }
                let panic = records
                    .vectors
                    .panic_in_cleanup
                    .ok_or("missing panic-in-cleanup provenance")?;
                let expected = json!({"UnwindTerminate":["InCleanup",{"id":panic,"generics":{"regions":[],"types":[],"const_generics":[],"trait_refs":[]}}]});
                if !matches!(on_unwind["statements"].as_array().map(Vec::as_slice),Some([only]) if only["kind"]==expected)
                {
                    return Err("Vec::len cleanup termination mismatch".into());
                }
            }
            _ => return Err("Vec::len refuses other unwind effects".into()),
        }
    }
    Ok(())
}

fn same_vector(a: &l::Type, b: &l::Type) -> bool {
    matches!((a,b),(l::Type::Adt(a),l::Type::Adt(b)) if a==b)
}
fn same_reference(a: &l::Type, b: &l::Type) -> bool {
    matches!((a,b),(l::Type::Ref(ar,a,l::Mutability::Shared),l::Type::Ref(br,b,l::Mutability::Shared)) if ar==br && same_vector(a.get(),b.get()))
}

// The full loan plan has already checked these exact original statements. This
// count only discounts readonly capture and unreachable total-len cleanup from
// the existing fresh-vector move proof; live ownership/drop events are retained.
pub(crate) fn loan_occurrences(
    raw: &Value,
    id: l::Id,
    records: &RecordContext<'_>,
) -> Result<usize> {
    let mut count = 0;
    for statement in raw["Structured"]["body"]["statements"]
        .as_array()
        .ok_or("missing Vec body")?
    {
        let parsed: l::Statement =
            serde_json::from_value(statement.clone()).map_err(|e| e.to_string())?;
        match parsed.kind {
            l::StatementKind::Assign(_, l::Rvalue::Ref(b))
                if records.vectors.element(b.place.ty.get())?.is_some() =>
            {
                count +=
                    local_place_occurrences(&statement["kind"]["Assign"][1]["Ref"]["place"], id);
            }
            l::StatementKind::Call(call) if records.vectors.validate_len_call(&call)? => {
                count += local_place_occurrences(&statement["kind"]["Call"]["on_unwind"], id);
            }
            _ => {}
        }
    }
    Ok(count)
}
