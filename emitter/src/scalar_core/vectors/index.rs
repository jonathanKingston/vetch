//! Pinned Vec Index<usize> admission and nonescaping checked wire loans.
pub(crate) mod fixed_array;
mod observation;
use super::{Intrinsics, Result, l, length, vector};
use crate::scalar_core::{RecordContext, byte_slices, c, local_place_occurrences, wire_views};
use serde_json::{Value, json};
use std::collections::{BTreeMap, BTreeSet};

#[derive(Clone, Copy)]
pub(super) struct IndexWitness {
    slice_trait: l::Id,
    slice_impl: l::Id,
}

fn tagged(value: Value) -> Value {
    json!({"Untagged":value})
}
fn free(index: usize) -> Value {
    tagged(json!({"TypeVar":{"Free":index}}))
}
fn bound(depth: usize, index: usize) -> Value {
    tagged(json!({"TypeVar":{"Bound":[depth,index]}}))
}
fn slice(element: Value) -> Value {
    tagged(json!({"Slice":[element,null]}))
}
fn uint() -> Value {
    tagged(json!({"Scalar":{"Integer":{"Unsigned":"Usize"}}}))
}
fn reference(region: Value, inner: Value) -> Value {
    tagged(json!({"Ref":[region,inner,"Shared"]}))
}
fn arguments(regions: Value, types: Value, traits: Value) -> Value {
    json!({"regions":regions,"types":types,"const_generics":[],"trait_refs":traits})
}
fn args(types: Value) -> Value {
    arguments(json!([]), types, json!([]))
}
fn parameters(regions: Value, types: Value) -> Value {
    json!({"regions":regions,"types":types,"const_generics":[],"trait_clauses":[],
        "outlives":[],"trait_type_constraints":[]})
}
fn type_params(names: &[&str]) -> Value {
    json!(
        names
            .iter()
            .enumerate()
            .map(|(index, name)| json!({"index":index,"name":name,
        "variance":if index+1==names.len(){"Invariant"}else{"Unknown"}}))
            .collect::<Vec<_>>()
    )
}
fn method_regions() -> Value {
    json!([{"index":0,"name":null,"variance":"Invariant","mutability":"Unknown","late_bound":true}])
}
fn outlives(indices: &[usize], region: Value) -> Value {
    json!(
        indices
            .iter()
            .map(|&n| json!({"regions":[],"outlives":[],
        "skip_binder":[{"Llo":free(n)},region]}))
            .collect::<Vec<_>>()
    )
}
fn signature(inputs: Value, output: Value) -> Value {
    json!({"is_unsafe":false,"abi":"Rust","is_variadic":false,"inputs":inputs,"output":output})
}
fn source_id(value: &Value) -> Option<l::Id> {
    value.as_u64().and_then(|v| v.try_into().ok())
}
fn binder_value(kind: Value, id: l::Id, generics: Value) -> Value {
    json!({"regions":[],"outlives":[],"skip_binder":{"Untagged":{"kind":kind,
        "trait_decl_ref":{"id":id,"generics":generics}}}})
}
fn where_clause(trait_id: l::Id, types: Value) -> Value {
    json!({"clause_id":0,"origin":"WhereClauseOnImpl",
        "trait_":{"regions":[],"outlives":[],"skip_binder":{"id":trait_id,"generics":args(types)}}})
}
fn without_span(mut metadata: Value, pointer: &str) -> Value {
    if let Some(clause) = metadata.pointer_mut(pointer).and_then(Value::as_object_mut) {
        clause.remove("span");
    }
    metadata
}
fn candidate(d: &l::Declaration) -> bool {
    matches!(d.item_meta.name.as_slice(),[a,b,l::PathPart::Other(_),m]
        if a.ident()==Some("alloc") && b.ident()==Some("vec") && m.ident()==Some("index"))
}
pub(super) fn identify(
    source: &l::Source,
    vector_id: l::Id,
) -> BTreeMap<l::Id, Result<IndexWitness>> {
    let candidates: Vec<_> = source
        .translated
        .fun_decls
        .iter()
        .flatten()
        .filter(|d| candidate(d))
        .collect();
    if candidates.is_empty() {
        return BTreeMap::new();
    }
    // Reuse the checked standard usize SliceIndex<T> implementation. Its
    // declaration proof is element-generic even though byte calls only use u8.
    let slice_witness = (|| {
        let checked = byte_slices::identify(source)?;
        let mut methods = source.translated.fun_decls.iter().flatten().filter(|d| {
            matches!(
                checked.get(&d.def_id),
                Some(Ok(byte_slices::Intrinsic::Index))
            )
        });
        let one = methods
            .next()
            .ok_or("Vec::index requires checked usize SliceIndex provenance")?;
        if methods.next().is_some() {
            return Err("ambiguous Vec::index usize SliceIndex provenance".into());
        }
        let source = &one.src["TraitImpl"];
        Ok(IndexWitness {
            slice_trait: source_id(&source["trait_ref"]["id"]).ok_or("missing SliceIndex trait")?,
            slice_impl: source_id(&source["impl_ref"]["id"])
                .ok_or("missing SliceIndex implementation")?,
        })
    })();
    candidates
        .into_iter()
        .map(|d| {
            let checked = slice_witness.clone().and_then(|witness| {
                check_declaration(source, vector_id, d, witness)?;
                Ok(witness)
            });
            (d.def_id, checked)
        })
        .collect()
}

fn check_declaration(
    source: &l::Source,
    vector_id: l::Id,
    declaration: &l::Declaration,
    witness: IndexWitness,
) -> Result<()> {
    let refuse = || "Vec::index declaration or standard trait implementation mismatch".to_owned();
    let src = &declaration.src["TraitImpl"];
    let trait_id = source_id(&src["trait_ref"]["id"]).ok_or_else(refuse)?;
    let impl_id = source_id(&src["impl_ref"]["id"]).ok_or_else(refuse)?;
    let generics = type_params(&["T", "I", "A", "Clause0_Output"]);
    let slice_args = json!([free(1), slice(free(0)), free(3)]);
    let mut implementation_params = parameters(json!([]), generics);
    let clause = where_clause(witness.slice_trait, slice_args.clone());
    implementation_params["trait_clauses"] = json!([clause]);
    let mut path_params = implementation_params.clone();
    path_params["trait_clauses"] = json!([where_clause(
        witness.slice_trait,
        json!([bound(1, 1), slice(bound(1, 0)), bound(1, 3)])
    )]);
    let mut method_generics = implementation_params.clone();
    method_generics["regions"] = method_regions();
    method_generics["outlives"] = outlives(&[0, 2, 3], json!({"Var":{"Free":0}}));
    let types = json!([free(0), free(1), free(2), free(3)]);
    let trait_refs = json!([binder_value(
        json!({"Clause":[{"Free":0},{"regions":[]}]}),
        witness.slice_trait,
        args(slice_args)
    )]);
    let self_ty = vector(vector_id, free(0));
    let used_trait = json!({"id":trait_id,"generics":args(json!([self_ty,free(1),free(3)]))});
    let method_ref = |regions| arguments(regions, types.clone(), trait_refs.clone());
    let expected_src = json!({"TraitImpl":{"impl_ref":{"id":impl_id,"generics":method_ref(json!([]))},
        "trait_ref":used_trait,"item_id":0,"reuses_default":false}});
    let expected_path = json!({"Impl":{"Trait":{"impl_id":impl_id,"impl_trait":{"Untagged":{
        "params":path_params,"skip_binder":{"id":trait_id,
            "generics":args(json!([vector(vector_id,bound(0,0)),bound(0,1),bound(0,3)]))},
        "kind":"TraitImplBlock"}},"is_negative":false}}});
    let [_, _, l::PathPart::Other(path), _] = declaration.item_meta.name.as_slice() else {
        return Err(refuse());
    };
    let r = json!({"Var":{"Free":0}});
    if declaration.item_meta.is_local
        || declaration.item_meta.is_extern
        || declaration.body != "Opaque"
        || declaration.src != expected_src
        || declaration.signature
            != signature(
                json!([reference(r.clone(), self_ty), free(1)]),
                reference(r, free(3)),
            )
        || without_span(
            serde_json::to_value(&declaration.generics).map_err(|_| refuse())?,
            "/trait_clauses/0",
        ) != method_generics
        || without_span(
            path.clone(),
            "/Impl/Trait/impl_trait/Untagged/params/trait_clauses/0",
        ) != expected_path
    {
        return Err(refuse());
    }

    check_index_trait(source, trait_id).map_err(|_| refuse())?;
    let method_kind = json!({"TraitMethod":[trait_id,0]});
    let implementations: Vec<_> = source
        .translated
        .trait_impls
        .iter()
        .flatten()
        .filter(|entry| source_id(&entry["def_id"]) == Some(impl_id))
        .collect();
    let [implementation] = implementations.as_slice() else {
        return Err(refuse());
    };
    let meta: l::ItemMeta =
        serde_json::from_value(implementation["item_meta"].clone()).map_err(|_| refuse())?;
    let valid_path = matches!(meta.name.as_slice(),[a,b,l::PathPart::Other(path)]
        if a.ident()==Some("alloc") && b.ident()==Some("vec")
            && without_span(path.clone(),"/Impl/Trait/impl_trait/Untagged/params/trait_clauses/0") == expected_path);
    let methods = json!([{"params":parameters(method_regions(),json!([])),"skip_binder":{
        "id":declaration.def_id,"generics":method_ref(json!([{"Var":{"Bound":[0,0]}}]))},
        "kind":method_kind}]);
    if meta.is_local
        || meta.is_extern
        || !valid_path
        || implementation["src"] != "Normal"
        || implementation["is_negative"] != false
        || implementation["is_unsafe"] != false
        || implementation["impl_trait"] != used_trait
        || implementation["methods"] != methods
        || without_span(implementation["generics"].clone(), "/trait_clauses/0")
            != implementation_params
        || implementation["types"] != json!([null])
        || implementation["consts"] != json!([])
        || implementation["implied_trait_refs"] != json!([])
    {
        return Err(refuse());
    }
    Ok(())
}

// Both Vec and fixed arrays rely on the same standard Index trait.
fn check_index_trait(source: &l::Source, trait_id: l::Id) -> Result<()> {
    let refuse = || "standard Index declaration mismatch".to_owned();
    let declarations: Vec<_> = source
        .translated
        .trait_decls
        .iter()
        .flatten()
        .filter(|d| d.def_id == trait_id)
        .collect();
    let [definition] = declarations.as_slice() else {
        return Err(refuse());
    };
    let methods = definition
        .details
        .get("methods")
        .and_then(Value::as_array)
        .ok_or_else(refuse)?;
    let [method] = methods.as_slice() else {
        return Err(refuse());
    };
    let mut expected_trait_method = parameters(method_regions(), json!([]));
    expected_trait_method["outlives"] = outlives(&[0, 2], json!({"Var":{"Bound":[1,0]}}));
    let trait_r = json!({"Var":{"Bound":[0,0]}});
    let method_kind = json!({"TraitMethod":[trait_id,0]});
    if definition.item_meta.is_local
        || definition.item_meta.is_extern
        || !matches!(definition.item_meta.name.as_slice(),[a,b,c,d] if a.ident()==Some("core") && b.ident()==Some("ops") && c.ident()==Some("index") && d.ident()==Some("Index"))
        || definition.details.get("src") != Some(&json!("Normal"))
        || definition.details.get("is_unsafe") != Some(&json!(false))
        || definition.details.get("is_auto") != Some(&json!(false))
        || definition.details.get("generics")
            != Some(&parameters(
                json!([]),
                type_params(&["Self", "Idx", "Self_Output"]),
            ))
        || method["kind"] != method_kind
        || method["params"] != expected_trait_method
        || method["skip_binder"]["name"] != "index"
        || method["skip_binder"].get("default") != Some(&Value::Null)
        || method["skip_binder"]["signature"]
            != signature(
                json!([reference(trait_r.clone(), free(0)), free(1)]),
                reference(trait_r, free(2)),
            )
    {
        return Err(refuse());
    }
    Ok(())
}

fn function(call: &l::CallStatement) -> &l::FunctionRef {
    let l::Function::Regular(target) = &call.call.func;
    target
}
fn function_id(call: &l::CallStatement) -> l::Id {
    let l::FunctionKind::Fun(id) = function(call).kind;
    id
}
fn shared(ty: &l::Type) -> Option<(&Value, &l::Type)> {
    let l::Type::Ref(region, referent, l::Mutability::Shared) = ty else {
        return None;
    };
    Some((region, referent.get()))
}
fn local(place: &l::Place) -> Option<l::Id> {
    match place.kind {
        l::PlaceKind::Local(id) => Some(id),
        _ => None,
    }
}
fn size(ty: &l::Type) -> bool {
    matches!(ty,l::Type::Scalar(l::Scalar::Integer(l::IntegerType::Unsigned(width))) if width=="Usize")
}
impl Intrinsics {
    fn index_args(&self, witness: &IndexWitness, element: &Value, regions: Value) -> Result<Value> {
        let refusal = || "missing Index global allocator".to_string();
        let allocator = self.global_allocator.ok_or_else(refusal)?;
        let allocator =
            tagged(json!({"Adt":{"id":allocator,"generics":args(json!([])),"builtin":null}}));
        let witness_ref = binder_value(
            json!({"TraitImpl":{"id":witness.slice_impl,"generics":args(json!([element]))}}),
            witness.slice_trait,
            args(json!([uint(), slice(element.clone()), element])),
        );
        Ok(arguments(
            regions,
            json!([element, uint(), allocator, element]),
            json!([witness_ref]),
        ))
    }

    // Separate caller shape for a checked usize and a scalar result. Keep
    // the exact same standard Index and SliceIndex provenance as wire reads.
    pub(super) fn word_index(&self, id: usize, word: &Value, region: usize) -> Result<Value> {
        let witness = self
            .indices
            .get(&id)
            .ok_or("unknown word vector Index")?
            .as_ref()
            .map_err(String::clone)?;
        let generics = self.index_args(witness, word, json!([{"Body":region}]))?;
        Ok(json!({"Regular":{"kind":{"Fun":id},"generics":generics}}))
    }

    pub(crate) fn validate_wire_index(&self, call: &l::CallStatement) -> Result<bool> {
        let Some(witness) = self.indices.get(&function_id(call)) else {
            return Ok(false);
        };
        let witness = witness.as_ref().map_err(String::clone)?;
        let refusal = || {
            "wire Vec::index requires exact shared usize and Global allocator instantiation"
                .to_owned()
        };
        let [l::Operand::Move(receiver), l::Operand::Move(index)] = call.call.args.as_slice()
        else {
            return Err(refusal());
        };
        let (_, vector) = shared(receiver.ty.get()).ok_or_else(refusal)?;
        let element = self.element_json(vector)?.ok_or_else(refusal)?;
        let l::Untagged::Untagged(l::Type::Adt(expected)) =
            serde_json::from_value(element.clone()).map_err(|_| refusal())?
        else {
            return Err(refusal());
        };
        let (_, result) = shared(call.dest.ty.get()).ok_or_else(refusal)?;
        let generics = &function(call).generics;
        let regions = generics.get("regions").map(Vec::as_slice);
        if !matches!(result,l::Type::Adt(adt) if *adt==expected)
            || local(receiver).is_none()
            || local(index).is_none()
            || local(&call.dest).is_none()
            || !size(index.ty.get())
            || call.call.safety != "Inherit"
            || generics.len() != 4
            || !matches!(regions,Some([region]) if region.as_object().is_some_and(|o|o.len()==1) && region["Body"].as_u64().is_some())
            || serde_json::to_value(generics).map_err(|_| refusal())?
                != self
                    .index_args(witness, element, json!(regions))
                    .map_err(|_| refusal())?
        {
            return Err(refusal());
        }
        Ok(true)
    }
}

fn same_ref(a: &l::Type, b: &l::Type) -> bool {
    matches!((shared(a),shared(b)),(Some((ar,at)),Some((br,bt))) if ar==br && wire_views::same_record(at,bt))
}

fn each_block(block: &l::Block, mut observe: impl FnMut(&l::Block) -> Result<()>) -> Result<()> {
    fn visit(block: &l::Block, observe: &mut impl FnMut(&l::Block) -> Result<()>) -> Result<()> {
        observe(block)?;
        for statement in &block.statements {
            match &statement.kind {
                l::StatementKind::Loop(body) => visit(body, observe)?,
                l::StatementKind::Switch(branch) => {
                    for body in &branch.branches {
                        visit(body, observe)?;
                    }
                }
                _ => {}
            }
        }
        Ok(())
    }
    visit(block, &mut observe)
}

/// Candidate receiver IDs keep the earlier length analysis in source order.
/// Their types are installed only after the full scoped index proof succeeds.
pub(super) fn candidate_loans(block: &l::Block, records: &RecordContext<'_>) -> BTreeSet<l::Id> {
    let mut loans = BTreeSet::new();
    let _ = each_block(block, |block| {
        for statement in &block.statements {
            if let l::StatementKind::Call(call) = &statement.kind
                && records.vectors.indices.contains_key(&function_id(call))
                && let [l::Operand::Move(receiver), _] = call.call.args.as_slice()
                && let Some(id) = local(receiver)
            {
                loans.insert(id);
            }
        }
        Ok(())
    });
    loans
}

#[derive(Default)]
pub(crate) struct Plan {
    elements: BTreeMap<l::Id, l::Id>,
}
impl Plan {
    pub(crate) fn is_reborrow(&self, b: &l::Borrow) -> bool {
        matches!(&b.place.kind,l::PlaceKind::Projection(base,l::Projection::Deref)
            if local(base).is_some_and(|id|self.elements.contains_key(&id)))
    }

    pub(crate) fn element_type(&self, local: l::Id) -> Option<l::Id> {
        self.elements.get(&local).copied()
    }

    fn insert(&mut self, result: l::Id, reborrow: l::Id, record: l::Id) -> Result<()> {
        if self.elements.insert(result, record).is_some()
            || self.elements.insert(reborrow, record).is_some()
        {
            return Err("wire Vec::index repeats an element loan".into());
        }
        Ok(())
    }

    pub(crate) fn build(
        body: &l::StructuredBody,
        raw: &Value,
        records: &RecordContext<'_>,
    ) -> Result<Self> {
        Self::build_with_private(body, raw, records, &Default::default())
    }

    pub(crate) fn build_with_private(
        body: &l::StructuredBody,
        raw: &Value,
        records: &RecordContext<'_>,
        private: &super::bounded_map::observations::Bound<'_>,
    ) -> Result<Self> {
        let count = raw["Structured"]["bound_body_regions"]
            .as_u64()
            .unwrap_or(0);
        let mut plan = Self::default();
        let cleanup = super::super::wire_drop::Cleanup::build(body, raw, records)?;
        each_block(&body.body, |block| {
            for (position, statement) in block.statements.iter().enumerate() {
                let l::StatementKind::Call(call) = &statement.kind else {
                    continue;
                };
                if private.index(call) || !records.vectors.validate_wire_index(call)? {
                    continue;
                }
                let (result, reborrow, record) = check_scope(
                    body,
                    raw,
                    &block.statements,
                    position,
                    call,
                    count,
                    (records, &cleanup),
                )?;
                plan.insert(result, reborrow, record)?;
            }
            Ok(())
        })?;
        Ok(plan)
    }
}

fn check_scope(
    body: &l::StructuredBody,
    raw: &Value,
    statements: &[l::Statement],
    position: usize,
    call: &l::CallStatement,
    count: u64,
    (records, cleanup): (&RecordContext<'_>, &super::super::wire_drop::Cleanup),
) -> Result<(l::Id, l::Id, l::Id)> {
    // Unlike owned Vec::len, both bounds failure and wire observations can
    // throw. The source may require only inert lifetime ends and resume.
    length::check_wire_cleanup(
        &call.on_unwind,
        body,
        "wire Vec::index refuses unwind effects",
        cleanup,
    )?;
    check_element_use(body, raw, statements, position, call, count, records)
}

fn check_element_use(
    body: &l::StructuredBody,
    raw: &Value,
    statements: &[l::Statement],
    position: usize,
    call: &l::CallStatement,
    count: u64,
    records: &RecordContext<'_>,
) -> Result<(l::Id, l::Id, l::Id)> {
    let [l::Operand::Move(receiver), l::Operand::Move(index)] = call.call.args.as_slice() else {
        unreachable!("validated index call")
    };
    let (loan, idx, result) = (
        local(receiver).unwrap(),
        local(index).unwrap(),
        local(&call.dest).unwrap(),
    );
    let local_type = |id| {
        body.locals
            .locals
            .iter()
            .find(|l| l.index == id)
            .map(|slot| slot.ty.get())
    };
    let before = || {
        "wire Vec::index requires one scoped receiver and pure u32-to-usize preparation".to_owned()
    };
    let Some(
        [
            l::Statement {
                kind: l::StatementKind::StorageLive(live_loan),
            },
            l::Statement {
                kind: l::StatementKind::Assign(loan_slot, l::Rvalue::Ref(borrow)),
            },
            l::Statement {
                kind: l::StatementKind::StorageLive(live_index),
            },
            l::Statement {
                kind: l::StatementKind::StorageLive(live_word),
            },
            l::Statement {
                kind: l::StatementKind::Assign(word, l::Rvalue::Use(l::Operand::Copy(input, _), _)),
            },
            l::Statement {
                kind:
                    l::StatementKind::Assign(
                        index_slot,
                        l::Rvalue::UnaryOp(l::UnaryOp::Cast(target), l::Operand::Move(word_move)),
                    ),
            },
            l::Statement {
                kind: l::StatementKind::StorageDead(dead_word),
            },
        ],
    ) = position
        .checked_sub(7)
        .and_then(|at| statements.get(at..position))
    else {
        return Err(before());
    };
    let word_type = |ty: &l::Type| matches!(ty,l::Type::Scalar(l::Scalar::Integer(l::IntegerType::Unsigned(width))) if width=="U32");
    length::check_borrow(borrow, records)?;
    if !length::observed_field(&borrow.place, records, count)? {
        return Err("wire Vec::index requires a checked wire vector field".into());
    }
    if *live_loan != loan
        || *live_index != idx
        || live_word != dead_word
        || local(loan_slot) != Some(loan)
        || local(word) != Some(*live_word)
        || local(index_slot) != Some(idx)
        || local(word_move) != Some(*live_word)
        || local(input).is_none()
        || !word_type(word.ty.get())
        || !word_type(word_move.ty.get())
        || !word_type(input.ty.get())
        || !local_type(*live_word).is_some_and(word_type)
        || !size(target)
        || !size(index_slot.ty.get())
        || !local_type(idx).is_some_and(size)
        || !local_type(loan).is_some_and(|t| same_ref(t, receiver.ty.get()))
        || !same_ref(loan_slot.ty.get(), receiver.ty.get())
        || !shared(receiver.ty.get()).is_some_and(|(r, v)| {
            wire_views::body_region(r, count) && wire_views::same_record(v, borrow.place.ty.get())
        })
        || !wire_views::body_region(&function(call).generics["regions"][0], count)
    {
        return Err(before());
    }
    let after = || observation::REFUSAL.to_owned();
    let Some(
        [
            l::Statement {
                kind: l::StatementKind::StorageDead(dead_index),
            },
            l::Statement {
                kind: l::StatementKind::StorageDead(dead_loan),
            },
            l::Statement {
                kind: l::StatementKind::Assign(reborrow_slot, l::Rvalue::Ref(reborrow)),
            },
            l::Statement {
                kind: l::StatementKind::Borrowck(l::Borrowck::FakeRead(inspected)),
            },
        ],
    ) = statements.get(position + 1..position + 5)
    else {
        return Err(after());
    };
    let alias = local(reborrow_slot).ok_or_else(after)?;
    let owner = observation::base(&borrow.place).ok_or_else(after)?;
    let (result_region, element) = shared(call.dest.ty.get()).ok_or_else(after)?;
    let l::Type::Adt(record) = element else {
        return Err(after());
    };
    let l::PlaceKind::Projection(source, l::Projection::Deref) = &reborrow.place.kind else {
        return Err(after());
    };
    wire_views::check_borrow(reborrow)?;
    if [loan, idx, *live_word, result, alias]
        .into_iter()
        .any(|id| id <= body.locals.arg_count)
        || BTreeSet::from([owner, loan, idx, *live_word, result, alias]).len() != 6
        || *dead_index != idx
        || *dead_loan != loan
        || local(source) != Some(result)
        || local(inspected) != Some(alias)
        || !local_type(result).is_some_and(|t| same_ref(t, call.dest.ty.get()))
        || !local_type(alias).is_some_and(|t| same_ref(t, reborrow_slot.ty.get()))
        || !same_ref(source.ty.get(), call.dest.ty.get())
        || !same_ref(inspected.ty.get(), reborrow_slot.ty.get())
        || !wire_views::body_region(result_region, count)
        || !shared(reborrow_slot.ty.get()).is_some_and(|(r, t)| {
            wire_views::body_region(r, count) && wire_views::same_record(t, element)
        })
        || [(loan, 2), (idx, 2), (*live_word, 2), (result, 2)]
            .into_iter()
            .any(|(id, expected)| local_place_occurrences(raw, id) != expected)
    {
        return Err(after());
    }
    observation::Observation {
        owner,
        result,
        reference: reborrow_slot,
        element,
        records,
    }
    .validate(&statements[position + 5..], raw, records.text_fold(body))?;
    Ok((result, alias, record.id))
}

#[cfg(test)]
pub(crate) fn check_loans_independently(
    body: &l::StructuredBody,
    raw: &Value,
    records: &RecordContext<'_>,
) -> Result<Plan> {
    let count = raw["Structured"]["bound_body_regions"]
        .as_u64()
        .ok_or("missing original body regions")?;
    let mut plan = Plan::default();
    each_block(&body.body, |block| {
        for (position, statement) in block.statements.iter().enumerate() {
            if let l::StatementKind::Call(call) = &statement.kind
                && records.vectors.validate_wire_index(call)?
            {
                let (result, reborrow, record) = check_element_use(
                    body,
                    raw,
                    &block.statements,
                    position,
                    call,
                    count,
                    records,
                )?;
                plan.insert(result, reborrow, record)?;
            }
        }
        Ok(())
    })?;
    Ok(plan)
}
