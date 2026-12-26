//! Exact pinned Charon witnesses for the standard Global-allocator Vec::push.
use super::{Intrinsics, Result, l, vector};
use crate::scalar_core::unit_adt;
use serde_json::{Value, json};

pub(super) fn candidate(d: &l::Declaration) -> bool {
    matches!(d.item_meta.name.as_slice(), [a,b,_,m] if a.ident()==Some("alloc") && b.ident()==Some("vec") && m.ident()==Some("push"))
}

pub(super) fn destruct_id(source: &l::Source) -> Option<l::Id> {
    let mut matches = source.translated.trait_decls.iter().flatten().filter(|decl| {
        !decl.item_meta.is_local
            && !decl.item_meta.is_extern
            && decl.item_meta.lang_item.as_deref() == Some("Destruct")
            && matches!(decl.item_meta.name.as_slice(),[a,b,c] if a.ident()==Some("core") && b.ident()==Some("marker") && c.ident()==Some("Destruct"))
            && decl.details.get("src") == Some(&json!("Normal"))
            && decl.details.get("is_unsafe") == Some(&json!(false))
            && decl.details.get("is_auto") == Some(&json!(false))
    });
    let result = matches.next()?.def_id;
    matches.next().is_none().then_some(result)
}

fn bare_args(types: Value) -> Value {
    json!({"regions":[],"types":types,"const_generics":[],"trait_refs":[]})
}

fn clause(trait_id: l::Id, argument: Value) -> Value {
    json!({"clause_id":0,"origin":"WhereClauseOnImpl",
        "trait_":{"regions":[],"outlives":[],"skip_binder":{"id":trait_id,"generics":bare_args(json!([argument]))}}})
}

fn without_span(mut clause: Value) -> Value {
    if let Some(object) = clause.as_object_mut() {
        object.remove("span");
    }
    clause
}

pub(super) struct Witness {
    destruct: l::Id,
    unit: l::Adt,
}

pub(super) fn check_declaration(
    vector_id: l::Id,
    destruct: Option<l::Id>,
    d: &l::Declaration,
) -> Result<Witness> {
    let destruct = destruct.ok_or("Vec::push requires canonical Destruct provenance")?;
    let wrong = || "Vec::push declaration identity or signature mismatch".to_owned();
    let [_, _, l::PathPart::Other(implementation), _] = d.item_meta.name.as_slice() else {
        return Err(wrong());
    };
    let formal = json!({"Untagged":{"TypeVar":{"Free":0}}});
    let vector_type = vector(vector_id, formal.clone());
    let parameters = json!({"regions":[],
        "types":[{"index":0,"name":"T","variance":"Unknown"},{"index":1,"name":"A","variance":"Unknown"}],
        "const_generics":[],"trait_clauses":[],"outlives":[],"trait_type_constraints":[]});
    let mut expected_impl = json!({"Impl":{"Ty":{"params":parameters.clone(),
        "skip_binder":vector(vector_id,json!({"Untagged":{"TypeVar":{"Bound":[0,0]}}})),
        "kind":"InherentImplBlock"}}});
    let bound_clause = clause(destruct, json!({"Untagged":{"TypeVar":{"Bound":[1,1]}}}));
    expected_impl["Impl"]["Ty"]["params"]["trait_clauses"] = json!([bound_clause]);
    let mut actual_impl = implementation.clone();
    if let Some(clause) = actual_impl.pointer_mut("/Impl/Ty/params/trait_clauses/0") {
        *clause = without_span(clause.take());
    }
    let mut expected_generics = parameters;
    expected_generics["regions"] = json!([{"index":0,"name":null,"variance":"Covariant","mutability":"Unknown","late_bound":true}]);
    expected_generics["outlives"] = json!([0,1].map(|n| json!({"regions":[],"outlives":[],"skip_binder":[{"Llo":{"Untagged":{"TypeVar":{"Free":n}}}},{"Var":{"Free":0}}]})));
    expected_generics["trait_clauses"] =
        json!([clause(destruct, json!({"Untagged":{"TypeVar":{"Free":1}}}))]);
    let mut generics = serde_json::to_value(&d.generics).map_err(|_| wrong())?;
    if let Some(clause) = generics.pointer_mut("/trait_clauses/0") {
        *clause = without_span(clause.take());
    }
    let result: l::Untagged<l::Type> =
        serde_json::from_value(d.signature["output"].clone()).map_err(|_| wrong())?;
    let output = &d.signature["output"];
    let l::Untagged::Untagged(l::Type::Adt(unit)) = result else {
        return Err(wrong());
    };
    if !candidate(d)
        || d.item_meta.is_local
        || d.item_meta.is_extern
        || d.body != "Opaque"
        || d.src != json!({"InherentImpl":{"self_ty":vector_type}})
        || actual_impl != expected_impl
        || generics != expected_generics
        || !unit_adt(&unit)
        || serde_json::to_value(&unit.generics).ok() != Some(bare_args(json!([])))
        || d.signature
            != json!({"is_unsafe":false,"abi":"Rust","is_variadic":false,
            "inputs":[{"Untagged":{"Ref":[{"Var":{"Free":0}}, vector_type,"Mut"]}},formal],
            "output":output})
    {
        return Err(wrong());
    }
    Ok(Witness { destruct, unit })
}

impl Intrinsics {
    pub(crate) fn validate_push_call(&self, call: &l::CallStatement) -> Result<bool> {
        self.validate_push_operands(call, same_type)
    }

    pub(super) fn validate_push_operands(
        &self,
        call: &l::CallStatement,
        agrees: fn(&l::Type, &l::Type) -> bool,
    ) -> Result<bool> {
        let l::Function::Regular(function) = &call.call.func;
        let l::FunctionKind::Fun(id) = function.kind;
        let Some(declaration) = self.pushes.get(&id) else {
            return Ok(false);
        };
        let witness = declaration.as_ref().map_err(String::clone)?;
        let [l::Operand::Move(loan), l::Operand::Move(value)] = call.call.args.as_slice() else {
            return Err("Vec::push requires two moved local operands".into());
        };
        let l::Type::Ref(_, inner, l::Mutability::Mut) = loan.ty.get() else {
            return Err("Vec::push requires its unique writable loan".into());
        };
        let element = self
            .element_json(inner.get())?
            .ok_or("Vec::push requires its unique writable loan")?;
        let expected_element: l::Untagged<l::Type> = serde_json::from_value(element.clone())
            .map_err(|_| "Vec::push has a malformed vector element")?;
        let alloc_id = self
            .global_allocator
            .ok_or("Vec::push requires Global allocator provenance")?;
        let allocator = json!({"Untagged":{"Adt":{"id":alloc_id,"generics":bare_args(json!([])),"builtin":null}}});
        let allocator_witness = json!({"regions":[],"outlives":[],"skip_binder":{"Untagged":{
            "kind":{"BuiltinOrAuto":{"builtin_data":"NoopDestruct","parent_trait_refs":[],"types":[],"vtable":null}},
            "trait_decl_ref":{"id":witness.destruct,"generics":bare_args(json!([allocator]))}}}});
        let regions = function.generics.get("regions").map(Vec::as_slice);
        if !matches!(regions,Some([region]) if body_region(region).is_some())
            || function.generics.len() != 4
            || function.generics.get("types") != Some(&vec![element.clone(), allocator])
            || function.generics.get("trait_refs") != Some(&vec![allocator_witness])
            || function.generics.get("const_generics") != Some(&vec![])
            || !agrees(value.ty.get(), expected_element.get())
            || call.call.safety != "Inherit"
            || !matches!(call.dest.ty.get(),l::Type::Adt(adt) if *adt == witness.unit)
        {
            return Err("Vec::push call instantiation mismatch".into());
        }
        if !matches!(loan.kind, l::PlaceKind::Local(_))
            || !matches!(value.kind, l::PlaceKind::Local(_))
            || !matches!(call.dest.kind, l::PlaceKind::Local(_))
        {
            return Err("Vec::push requires local loan, element and unit destination".into());
        }
        Ok(true)
    }
}

pub(super) fn same_type(a: &l::Type, b: &l::Type) -> bool {
    match (a, b) {
        (l::Type::Adt(a), l::Type::Adt(b)) => a == b,
        (l::Type::Scalar(l::Scalar::Bool), l::Type::Scalar(l::Scalar::Bool)) => true,
        (
            l::Type::Scalar(l::Scalar::Integer(l::IntegerType::Unsigned(a))),
            l::Type::Scalar(l::Scalar::Integer(l::IntegerType::Unsigned(b))),
        ) => a == b,
        _ => false,
    }
}

pub(super) fn same_loan(a: &l::Type, b: &l::Type) -> bool {
    matches!((a,b),(l::Type::Ref(ar,a,l::Mutability::Mut),l::Type::Ref(br,b,l::Mutability::Mut))
       if ar==br && same_type(a.get(),b.get()))
}

pub(super) fn body_region(value: &Value) -> Option<u64> {
    if !value.as_object().is_some_and(|object| object.len() == 1) {
        return None;
    }
    value["Body"].as_u64()
}

pub(super) fn check_borrow(borrow: &l::Borrow, unit: &l::Type) -> Result<()> {
    if !matches!(borrow.kind, l::BorrowKind::TwoPhaseMut) {
        return Err("Vec::push requires a two-phase receiver loan".into());
    }
    crate::llbc_storage_plan::validate_unit_metadata(borrow)?;
    let meta_type: l::Untagged<l::Type> =
        serde_json::from_value(borrow.ptr_metadata["Const"]["Untagged"]["ty"].clone())
            .map_err(|_| "Vec::push requires its canonical unit pointer metadata")?;
    if !same_type(unit, meta_type.get()) {
        return Err("Vec::push requires its canonical unit pointer metadata".into());
    }
    Ok(())
}
