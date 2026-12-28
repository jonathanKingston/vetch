//! Source witness for an exported writable record with one captured vector
//! read and a fresh checked remove/consume on each selected loop iteration.
//! It supplies source roles and required effects to an external ABI backend.

pub(crate) mod fixed;

use super::{
    Result, l,
    length::{StandardVecMethod, check_standard_vec_method},
};
use crate::scalar_core::{
    RecordContext, c, host_calls, readonly_host_leaf, switch_plan, wire_drop, wire_views,
};
use serde_json::{Value, json};
use std::collections::{BTreeMap, BTreeSet};

const ROOT: &str = "external removal requires its exact public writable record root";
const BODY: &str = "external removal requires the original closed while/remove body";
const FIELD: &str = "external removal requires both captures of the same declared Vec field";
const REGIONS: &str = "external removal requires exact in-scope receiver and call regions";
const CONSUME: &str = "external removal requires one closed element consumer";
const CLEANUP: &str = "external removal refuses altered or effectful unwind";

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum Effect {
    CaptureLengthField,
    /// Ordinary comparison with the currently observed length.
    CompareZeroWithLength,
    CaptureRemovalField,
    CheckedInPlaceRemoveZero,
    /// The late field observation flows directly into the checked host.
    ObserveRemovedScalar,
    InvokeCheckedUnaryHost,
}

#[derive(Debug, PartialEq, Eq)]
#[allow(dead_code)] // Original sites are retained for source validation.
pub(crate) struct Witness {
    pub(crate) function: l::Id,
    pub(crate) argument: l::Id,
    pub(crate) record: l::Id,
    pub(crate) field: usize,
    pub(crate) vector: l::Id,
    pub(crate) element: l::Id,
    pub(crate) loop_statement: l::Id,
    pub(crate) shared_loan: l::Id,
    pub(crate) length_borrow: l::Id,
    pub(crate) length_declaration: l::Id,
    pub(crate) length_call: l::Id,
    pub(crate) condition: l::Id,
    pub(crate) writable_loan: l::Id,
    pub(crate) remove_borrow: l::Id,
    pub(crate) remove_declaration: l::Id,
    pub(crate) remove_call: l::Id,
    pub(crate) removed: l::Id,
    pub(crate) consume_call: l::Id,
    pub(crate) consumer: l::Id,
    pub(crate) scalar_field: usize,
    pub(crate) scalar_read: l::Id,
    pub(crate) host: l::Id,
    pub(crate) host_call: l::Id,
    pub(crate) effects: [Effect; 6],
}

fn id(value: &Value) -> Option<l::Id> {
    value.as_u64()?.try_into().ok()
}

fn identity(statement: &Value) -> Result<l::Id> {
    id(&statement["id"]).ok_or("external removal requires original statement identities".into())
}

fn statements(block: &Value) -> Result<&[Value]> {
    block["statements"]
        .as_array()
        .map(Vec::as_slice)
        .ok_or(BODY.into())
}

fn unsigned(width: &str) -> Value {
    json!({"Untagged":{"Scalar":{"Integer":{"Unsigned":width}}}})
}

fn nongeneric(args: &Value) -> bool {
    *args == json!({"regions":[],"types":[],"const_generics":[],"trait_refs":[]})
}

fn safe_signature(inputs: &[&Value], output: &Value) -> Value {
    json!({"is_unsafe":false,"abi":"Rust","is_variadic":false,"inputs":inputs,"output":output})
}

fn binders(declaration: &l::Declaration, one_region: bool) -> bool {
    let regions = if one_region {
        json!([{"index":0,"name":null,"variance":"Covariant","mutability":"Unknown","late_bound":true}])
    } else {
        json!([])
    };
    serde_json::to_value(&declaration.generics).ok()
        == Some(json!({
            "regions":regions,"types":[],"const_generics":[],"trait_clauses":[],"outlives":[],"trait_type_constraints":[]
        }))
}

fn declaration(source: &l::Source, id: l::Id) -> Result<&l::Declaration> {
    let mut declarations = source
        .translated
        .fun_decls
        .iter()
        .flatten()
        .filter(|decl| decl.def_id == id);
    let found = declarations
        .next()
        .ok_or("external removal requires its original declaration")?;
    if declarations.next().is_some() {
        return Err("external removal requires a unique function identity".into());
    }
    Ok(found)
}

fn product<'a>(source: &'a l::Source, ty: &Value) -> Result<(&'a l::TypeDeclaration, &'a [Value])> {
    let adt = &ty["Untagged"]["Adt"];
    let nominal = id(&adt["id"]).ok_or(ROOT)?;
    if !nongeneric(&adt["generics"])
        || *ty
            != json!({"Untagged":{"Adt":{"id":nominal,"generics":adt["generics"],"builtin":null}}})
    {
        return Err(ROOT.into());
    }
    let mut declarations = source
        .translated
        .type_decls
        .iter()
        .flatten()
        .filter(|decl| decl.def_id == nominal);
    let found = declarations.next().ok_or(ROOT)?;
    if declarations.next().is_some()
        || !found.item_meta.is_local
        || found.item_meta.is_extern
        || found.src != "Normal"
        || found.ptr_metadata != "None"
        || found.kind.as_object().is_none_or(|kind| kind.len() != 1)
        || found.generics.values().any(|values| !values.is_empty())
    {
        return Err(ROOT.into());
    }
    Ok((
        found,
        found.kind["Struct"]
            .as_array()
            .map(Vec::as_slice)
            .ok_or(ROOT)?,
    ))
}

pub(crate) fn canonical_unit(source: &l::Source, ty: &Value) -> bool {
    let adt = &ty["Untagged"]["Adt"];
    let Some(no) = id(&adt["id"]) else {
        return false;
    };
    let mut declarations = source
        .translated
        .type_decls
        .iter()
        .flatten()
        .filter(|decl| decl.def_id == no);
    nongeneric(&adt["generics"])
        && *ty == json!({"Untagged":{"Adt":{"id":no,"generics":adt["generics"],"builtin":"Tuple"}}})
        && declarations
            .next()
            .is_some_and(|decl| decl.src == json!({"Builtin":"Tuple"}))
        && declarations.next().is_none()
}

struct Scope<'a> {
    locals: BTreeMap<l::Id, &'a Value>,
    region_count: u64,
    statements: &'a [Value],
}

impl<'a> Scope<'a> {
    fn parse(declaration: &'a l::Declaration) -> Result<Self> {
        Self::with_args(declaration, 1)
    }

    fn with_args(declaration: &'a l::Declaration, count: usize) -> Result<Self> {
        if declaration
            .body
            .as_object()
            .is_none_or(|body| body.len() != 1)
        {
            return Err(BODY.into());
        }
        let raw = &declaration.body["Structured"];
        let region_count = raw["bound_body_regions"].as_u64().ok_or(BODY)?;
        let mut locals = BTreeMap::new();
        if raw["locals"]["arg_count"] != count {
            return Err(BODY.into());
        }
        for local in raw["locals"]["locals"].as_array().ok_or(BODY)? {
            if locals
                .insert(id(&local["index"]).ok_or(BODY)?, &local["ty"])
                .is_some()
            {
                return Err(BODY.into());
            }
        }
        Ok(Self {
            locals,
            region_count,
            statements: statements(&raw["body"])?,
        })
    }

    fn ty(&self, id: l::Id) -> Result<&Value> {
        self.locals.get(&id).copied().ok_or(BODY.into())
    }

    fn local(&self, id: l::Id) -> Result<Value> {
        Ok(json!({"kind":{"Local":id},"ty":self.ty(id)?}))
    }

    fn has_only<const N: usize>(&self, ordered: [l::Id; N]) -> bool {
        let ids = BTreeSet::from(ordered);
        ids.len() == N && self.locals.keys().eq(ids.iter())
    }

    fn region(&self, ty: &Value) -> Result<l::Id> {
        let region = &ty["Untagged"]["Ref"][0];
        if !wire_views::body_region(region, self.region_count) {
            return Err(REGIONS.into());
        }
        id(&region["Body"]).ok_or(REGIONS.into())
    }
}

fn same_path(origin: Value, projection: Value, ty: &Value) -> Value {
    json!({"kind":{"Projection":[origin,projection]},"ty":ty})
}

fn borrow(destination: Value, place: Value, kind: &str, unit: &Value) -> Value {
    json!({"Assign":[destination,{"Ref":{
        "place":place, "kind":kind, "ptr_metadata":{"Const":{"Untagged":{"kind":{"Adt":[null,[]]},"ty":unit}}}
    }}]})
}

fn simple_lifetime(statement: &Value, kind: &str, local: l::Id) -> bool {
    statement["kind"] == json!({kind:local})
}

fn entry_live(statement: &Value) -> Result<l::Id> {
    let found = id(&statement["kind"]["StorageLive"]).ok_or(BODY)?;
    if !simple_lifetime(statement, "StorageLive", found) {
        return Err(BODY.into());
    }
    Ok(found)
}

fn unit_return(scope: &Scope<'_>, raw: &Value, unit: &Value) -> Result<bool> {
    Ok(raw["kind"]
        == json!({"Assign":[scope.local(0)?,
        {"Aggregate":[{"Adt":[unit["Untagged"]["Adt"],null,null]},[]]}]}))
}

fn close(statements: &[Value]) -> bool {
    matches!(statements,[retire,resume] if simple_lifetime(retire,"StorageDead",1)
        && resume["kind"]=="UnwindResume")
}

fn exact_call<'a>(
    raw: &'a Value,
    args: &[&Value],
    dest: &Value,
) -> Result<(&'a Value, l::CallStatement)> {
    let selected = &raw["kind"]["Call"];
    let typed: l::CallStatement = serde_json::from_value(selected.clone()).map_err(|_| BODY)?;
    if raw["kind"].as_object().is_none_or(|kind| kind.len() != 1)
        || selected["call"]["args"] != json!(args)
        || selected["dest"] != *dest
        || selected["call"]["safety"] != "Inherit"
    {
        return Err(BODY.into());
    }
    if !close(statements(&selected["on_unwind"]).map_err(|_| CLEANUP)?) {
        return Err(CLEANUP.into());
    }
    Ok((&selected["call"]["func"]["Regular"], typed))
}

fn call_region<'a>(target: &'a Value, scope: &Scope<'_>) -> Result<&'a Value> {
    let regions = target["generics"]["regions"].as_array().ok_or(REGIONS)?;
    let [region] = regions.as_slice() else {
        return Err(REGIONS.into());
    };
    if !wire_views::body_region(region, scope.region_count) {
        return Err(REGIONS.into());
    }
    Ok(region)
}

fn closed_call(target: &Value) -> Result<l::Id> {
    let callee = id(&target["kind"]["Fun"]).ok_or(CONSUME)?;
    if !nongeneric(&target["generics"]) {
        return Err(CONSUME.into());
    }
    Ok(callee)
}

struct Consumer {
    field: usize,
    read: l::Id,
    host: l::Id,
    call: l::Id,
}

fn check_consumer(
    source: &l::Source,
    consumer: &l::Declaration,
    records: &RecordContext<'_>,
    element: &Value,
    unit: &Value,
) -> Result<Consumer> {
    let (_, fields) = product(source, element)?;
    let inherent = json!({"InherentImpl":{"self_ty":element}});
    if !consumer.item_meta.is_local
        || consumer.item_meta.is_extern
        || (consumer.src != "Normal" && consumer.src != inherent)
        || !binders(consumer, false)
        || consumer.signature != safe_signature(&[element], unit)
    {
        return Err(CONSUME.into());
    }
    let scope = Scope::parse(consumer)?;
    let [
        entry,
        result,
        prepared,
        read,
        call,
        scalar_end,
        result_end,
        finish,
        self_end,
        ret,
    ] = scope.statements
    else {
        return Err(CONSUME.into());
    };
    let result = entry_live(result)?;
    let scalar = entry_live(prepared)?;
    let u32_ty = unsigned("U32");
    let field =
        id(&read["kind"]["Assign"][1]["Use"][0]["Copy"][0]["kind"]["Projection"][1]["Field"][1])
            .ok_or(CONSUME)?;
    let projection = same_path(scope.local(1)?, json!({"Field":[null,field]}), &u32_ty);
    let copy = readonly_host_leaf::copy_u32(source)?;
    if !scope.has_only([0, 1, result, scalar])
        || scope.ty(0)? != unit
        || scope.ty(result)? != unit
        || scope.ty(1)? != element
        || scope.ty(scalar)? != &u32_ty
        || fields.get(field).is_none_or(|field| field["ty"] != u32_ty)
        || read["kind"]
            != json!({"Assign":[scope.local(scalar)?,{"Use":[{"Copy":[projection,copy]},"Yes"]}]})
        || !simple_lifetime(entry, "StorageLive", 0)
        || !simple_lifetime(scalar_end, "StorageDead", scalar)
        || !simple_lifetime(result_end, "StorageDead", result)
        || !simple_lifetime(self_end, "StorageDead", 1)
        || !unit_return(&scope, finish, unit)?
        || ret["kind"] != "Return"
    {
        return Err(CONSUME.into());
    }
    let (target, typed) = exact_call(
        call,
        &[&json!({"Move":scope.local(scalar)?})],
        &scope.local(result)?,
    )?;
    let host = closed_call(target)?;
    let source_host = declaration(source, host)?;
    if host_calls::target(&typed, records)? != Some(host)
        || !source_host.item_meta.is_local
        || !source_host.item_meta.is_extern
        || source_host.src != "Normal"
        || !source_host.body["Extern"]["symbol"].is_string()
        || source_host.body["Extern"]["definition"] != "Unlinked"
        || source_host.signature != safe_signature(&[&u32_ty], unit)
        || !binders(source_host, false)
    {
        return Err(
            "external removal consumer requires the authorized checked unary u32 host".into(),
        );
    }
    Ok(Consumer {
        field,
        read: identity(read)?,
        host,
        call: identity(call)?,
    })
}

/// Check only the selected root. `records.host_regions` comes from the
/// authorized host resolver. Volatile field observations remain separate.
pub(crate) fn check(
    source: &l::Source,
    root: &l::Declaration,
    records: &RecordContext<'_>,
) -> Result<Witness> {
    if source.charon_version != "0.1.343"
        || source.translated.preset != "Aeneas"
        || source.has_errors
        || !root.item_meta.is_local
        || root.item_meta.is_extern
        || !root.item_meta.attr_info.public
        || root.src != "Normal"
        || !binders(root, true)
    {
        return Err(ROOT.into());
    }
    source.translated.pointer_width()?;
    let signature = &root.signature;
    let root_type = &signature["inputs"][0]["Untagged"]["Ref"][1];
    let unit = &signature["output"];
    let (nominal, fields) = product(source, root_type)?;
    let root_ref = json!({"Untagged":{"Ref":[{"Var":{"Free":0}},root_type,"Mut"]}});
    if !canonical_unit(source, unit) || *signature != safe_signature(&[&root_ref], unit) {
        return Err(ROOT.into());
    }
    let scope = Scope::parse(root)?;
    let (root_arg, unit_ty) = (scope.ty(1)?, scope.ty(0)?);
    let owner_region = scope.region(root_arg)?;
    if *root_arg != json!({"Untagged":{"Ref":[{"Body":owner_region},root_type,"Mut"]}})
        || unit_ty != unit
    {
        return Err(ROOT.into());
    }

    let [
        entry,
        loop_statement,
        length_end,
        finish,
        predicate_end,
        owner_end,
        ret,
    ] = scope.statements
    else {
        return Err(BODY.into());
    };
    if loop_statement["kind"]
        .as_object()
        .is_none_or(|kind| kind.len() != 1)
    {
        return Err(BODY.into());
    }
    let steps = statements(&loop_statement["kind"]["Loop"])?;
    let [
        predicate_live,
        length_live,
        shared_live,
        length_borrow,
        length_call,
        shared_end,
        condition,
        branch,
        loop_length_end,
        return_live,
        removed_live,
        writable_live,
        remove_borrow,
        remove_call,
        writable_end,
        consume_call,
        removed_end,
        return_end,
        loop_predicate_end,
        again,
    ] = steps
    else {
        return Err(BODY.into());
    };

    let (predicate, length, shared, result, removed, writable) = (
        entry_live(predicate_live)?,
        entry_live(length_live)?,
        entry_live(shared_live)?,
        entry_live(return_live)?,
        entry_live(removed_live)?,
        entry_live(writable_live)?,
    );
    let bool_ty = json!({"Untagged":{"Scalar":"Bool"}});
    let usize_ty = unsigned("Usize");
    let zero =
        json!({"Const":{"Untagged":{"kind":{"Integer":{"Unsigned":["Usize","0"]}},"ty":usize_ty}}});
    if !scope.has_only([0, 1, predicate, length, shared, result, removed, writable])
        || scope.ty(predicate)? != &bool_ty
        || scope.ty(length)? != &usize_ty
        || scope.ty(result)? != unit
        || !simple_lifetime(entry, "StorageLive", 0)
        || !simple_lifetime(length_end, "StorageDead", length)
        || !unit_return(&scope, finish, unit)?
        || !simple_lifetime(predicate_end, "StorageDead", predicate)
        || !simple_lifetime(owner_end, "StorageDead", 1)
        || ret["kind"] != "Return"
        || !simple_lifetime(shared_end, "StorageDead", shared)
        || !simple_lifetime(loop_length_end, "StorageDead", length)
        || !simple_lifetime(writable_end, "StorageDead", writable)
        || !simple_lifetime(removed_end, "StorageDead", removed)
        || !simple_lifetime(return_end, "StorageDead", result)
        || !simple_lifetime(loop_predicate_end, "StorageDead", predicate)
        || again["kind"] != json!({"Continue":0})
        || condition["kind"]
            != json!({"Assign":[scope.local(predicate)?,
            {"BinaryOp":["Lt",zero,{"Move":scope.local(length)?}]}]})
    {
        return Err(BODY.into());
    }
    if branch["kind"]
        .as_object()
        .is_none_or(|kind| kind.len() != 1)
    {
        return Err(BODY.into());
    }
    let choice: l::Switch =
        serde_json::from_value(branch["kind"]["Switch"].clone()).map_err(|_| BODY)?;
    let switch_plan::SwitchPlan::Bool([false_arm, true_arm]) =
        switch_plan::validate(&choice, c::Type::Bool)?
    else {
        return Err(BODY.into());
    };
    if branch["kind"]["Switch"]["data"]["scrutinee"]
        != json!({"Value":{"Move":scope.local(predicate)?}})
        || !matches!(
            choice.branches[false_arm].statements.as_slice(),
            [l::Statement {
                kind: l::StatementKind::Break(0)
            }]
        )
        || !choice.branches[true_arm].statements.is_empty()
    {
        return Err(BODY.into());
    }

    let field = id(
        &length_borrow["kind"]["Assign"][1]["Ref"]["place"]["kind"]["Projection"][1]["Field"][1],
    )
    .ok_or(FIELD)?;
    let vector_type = &fields.get(field).ok_or(FIELD)?["ty"];
    let vector: l::Untagged<l::Type> =
        serde_json::from_value(vector_type.clone()).map_err(|_| FIELD)?;
    let element = records.vectors.element_json(vector.get())?.ok_or(FIELD)?;
    let (element_decl, _) = product(source, element)?;
    let vector_id = records.vectors.vector.ok_or(FIELD)?;
    let l::Untagged::Untagged(l::Type::Adt(element_adt)) =
        serde_json::from_value::<l::Untagged<l::Type>>(element.clone()).map_err(|_| FIELD)?
    else {
        return Err(FIELD.into());
    };
    wire_drop::Releases::require_trivial_element(source, records, &element_adt)?;
    let captured = same_path(
        same_path(scope.local(1)?, json!("Deref"), root_type),
        json!({"Field":[null,field]}),
        vector_type,
    );
    let (shared_ty, writable_ty) = (scope.ty(shared)?, scope.ty(writable)?);
    let (shared_region, writable_region) = (scope.region(shared_ty)?, scope.region(writable_ty)?);
    if BTreeSet::from([owner_region, shared_region, writable_region]).len() != 3
        || *shared_ty != json!({"Untagged":{"Ref":[{"Body":shared_region},vector_type,"Shared"]}})
        || *writable_ty != json!({"Untagged":{"Ref":[{"Body":writable_region},vector_type,"Mut"]}})
    {
        return Err(REGIONS.into());
    }
    if scope.ty(removed)? != element
        || length_borrow["kind"] != borrow(scope.local(shared)?, captured.clone(), "Shared", unit)
        || remove_borrow["kind"] != borrow(scope.local(writable)?, captured, "TwoPhaseMut", unit)
    {
        return Err(FIELD.into());
    }

    let (len_target, len) = exact_call(
        length_call,
        &[&json!({"Move":scope.local(shared)?})],
        &scope.local(length)?,
    )?;
    let length_id = id(&len_target["kind"]["Fun"]).ok_or(BODY)?;
    let len_region = call_region(len_target, &scope)?;
    if !records.vectors.validate_len_call(&len)? {
        return Err("external removal requires canonical Vec::len".into());
    }
    check_standard_vec_method(
        vector_id,
        declaration(source, length_id)?,
        StandardVecMethod::Len,
    )?;
    let (remove_target, _) = exact_call(
        remove_call,
        &[&json!({"Move":scope.local(writable)?}), &zero],
        &scope.local(removed)?,
    )?;
    let remove_id = id(&remove_target["kind"]["Fun"]).ok_or(BODY)?;
    let remove_region = call_region(remove_target, &scope)?;
    if len_region == remove_region {
        return Err(REGIONS.into());
    }
    let remove = declaration(source, remove_id)?;
    check_standard_vec_method(vector_id, remove, StandardVecMethod::Remove)?;
    let allocator = records
        .vectors
        .global_allocator
        .ok_or("external removal requires Global allocator provenance")?;
    let alloc = json!({"Untagged":{"Adt":{"id":allocator,"generics":{
        "regions":[],"types":[],"const_generics":[],"trait_refs":[]
    },"builtin":null}}});
    if remove_target["generics"]
        != json!({"regions":[remove_region],"types":[element,alloc],
        "const_generics":[],"trait_refs":[]})
    {
        return Err(
            "external removal requires its exact standard Vec::remove instantiation".into(),
        );
    }

    let (callee, _) = exact_call(
        consume_call,
        &[&json!({"Move":scope.local(removed)?})],
        &scope.local(result)?,
    )?;
    let consumer_id = closed_call(callee)?;
    let consumer = check_consumer(
        source,
        declaration(source, consumer_id)?,
        records,
        element,
        unit,
    )?;
    Ok(Witness {
        function: root.def_id,
        argument: 1,
        record: nominal.def_id,
        field,
        vector: vector_id,
        element: element_decl.def_id,
        loop_statement: identity(loop_statement)?,
        shared_loan: shared,
        length_borrow: identity(length_borrow)?,
        length_declaration: length_id,
        length_call: identity(length_call)?,
        condition: identity(condition)?,
        writable_loan: writable,
        remove_borrow: identity(remove_borrow)?,
        remove_declaration: remove_id,
        remove_call: identity(remove_call)?,
        removed,
        consume_call: identity(consume_call)?,
        consumer: consumer_id,
        scalar_field: consumer.field,
        scalar_read: consumer.read,
        host: consumer.host,
        host_call: consumer.call,
        effects: [
            Effect::CaptureLengthField,
            Effect::CompareZeroWithLength,
            Effect::CaptureRemovalField,
            Effect::CheckedInPlaceRemoveZero,
            Effect::ObserveRemovedScalar,
            Effect::InvokeCheckedUnaryHost,
        ],
    })
}

#[cfg(test)]
mod tests;
