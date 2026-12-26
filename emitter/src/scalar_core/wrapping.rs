//! Private standard Wrapping<u32> values are single-field Core records.
//! The nominal type survives until an authenticated arithmetic operation
//! extracts its operands. Ordinary integer arithmetic keeps its own policy.
use super::ranges::evidence::{
    arguments, foreign, function, implementation, indexed, nominal, reference, signature, variable,
};
use super::{Env, Lower, Result, c, cleanup_free_call, l};
use serde_json::{Value, json};
use std::collections::BTreeMap;

const INVALID: &str = "invalid standard Wrapping<u32> evidence";
const WORD: c::Type = c::Type::UInt(c::UInt::U32);

fn word() -> Value {
    json!({"Untagged":{"Scalar":{"Integer":{"Unsigned":"U32"}}}})
}

fn parameters() -> Value {
    json!({"regions":[],"types":[],"const_generics":[],"trait_clauses":[],
        "outlives":[],"trait_type_constraints":[]})
}

fn check_type(source: &l::Translated, id: l::Id) -> Option<()> {
    let decl = source.type_decls.get(id)?.as_ref()?;
    let path = foreign(
        &decl.item_meta,
        "core::num::wrapping::Wrapping",
        None,
        Some("Wrapping"),
    )?;
    indexed(source, json!({"Type":id}), &path)?;
    let [field] = decl.kind["Struct"].as_array()?.as_slice() else {
        return None;
    };
    let mut params = parameters();
    params["types"] = json!([{"index":0,"name":"T","variance":"Covariant"}]);
    let layouts = decl.layout.as_array()?;
    let repr = json!({"repr_algo":"Rust","transparent":true,
        "align_modif":null,"explicit_discr_type":null});
    (decl.def_id == id
        && decl.src == "Normal"
        && decl.ptr_metadata == "None"
        && json!(decl.generics) == params
        && field["name"] == "_0"
        && field["is_positional"] == true
        && field["attr_info"]["public"] == true
        && field["ty"] == variable(0)
        && !layouts.is_empty()
        && layouts.iter().all(|layout| layout["value"]["repr"] == repr))
    .then_some(())
}

fn trait_slot(owner: &l::TraitDeclaration, operator: &str, method: &str) -> Option<()> {
    let [slot] = owner.details.get("methods")?.as_array()?.as_slice() else {
        return None;
    };
    let item = &slot["skip_binder"];
    let metadata = serde_json::from_value(item["item_meta"].clone()).ok()?;
    foreign(
        &metadata,
        &format!("core::ops::arith::{operator}::{method}"),
        None,
        Some(method),
    )?;
    // Charon makes Self, Rhs and the associated Output explicit parameters.
    let mut params = parameters();
    params["types"] = json!([
        {"index":0,"name":"Self","variance":"Unknown"},
        {"index":1,"name":"Rhs","variance":"Unknown"},
        {"index":2,"name":"Self_Output","variance":"Invariant"}
    ]);
    (owner.details.get("src")? == "Normal"
        && owner.details.get("is_unsafe")? == false
        && owner.details.get("is_auto")? == false
        && owner.details.get("generics")? == &params
        && slot["kind"] == json!({"TraitMethod":[owner.def_id,0]})
        && slot["params"] == parameters()
        && item["name"] == method
        && item.get("default")?.is_null()
        && item["signature"] == signature(&[&variable(0), &variable(1)], &variable(2)))
    .then_some(())
}

fn check_method(
    source: &l::Translated,
    id: l::Id,
    receiver: l::Id,
    method: &str,
    operator: &str,
) -> Option<()> {
    let (decl, path) = function(
        source,
        &json!({"kind":{"Fun":id}}),
        &format!("core::num::wrapping::impl::{method}"),
        None,
    )?;
    let site = &decl.src["TraitImpl"];
    let trait_id = usize::try_from(site["trait_ref"]["id"].as_u64()?).ok()?;
    let impl_id = usize::try_from(site["impl_ref"]["id"].as_u64()?).ok()?;
    let owner = source.trait_decls.get(trait_id)?.as_ref()?;
    let trait_path = foreign(
        &owner.item_meta,
        &format!("core::ops::arith::{operator}"),
        Some(operator),
        None,
    )?;
    indexed(source, json!({"TraitDecl":trait_id}), &trait_path)?;
    trait_slot(owner, operator, method)?;
    let wrapped = nominal(receiver, &word());
    let binding = reference(trait_id, &[&wrapped, &wrapped, &wrapped]);
    let imp = implementation(source, impl_id, &binding)?;
    let [target] = imp["methods"].as_array()?.as_slice() else {
        return None;
    };
    let params = parameters();
    let source_impl = json!({"Impl":{"Trait":{
        "impl_id":impl_id,"is_negative":false,
        "impl_trait":{"Untagged":{"kind":"TraitImplBlock","params":params,"skip_binder":binding}}
    }}});
    (owner.def_id == trait_id
        && source
            .trait_decls
            .iter()
            .flatten()
            .filter(|d| d.def_id == trait_id)
            .count()
            == 1
        && path[3] == source_impl
        && path.as_array()?.split_last()?.1 == imp["item_meta"]["name"].as_array()?.as_slice()
        && imp["generics"] == params
        && target["params"] == params
        && target["kind"] == json!({"TraitMethod":[trait_id,0]})
        && target["skip_binder"] == reference(id, &[])
        && decl.src
            == json!({"TraitImpl":{
                "impl_ref":reference(impl_id,&[]),"trait_ref":binding,
                "item_id":0,"reuses_default":false
            }})
        && json!(decl.generics) == params
        && decl.signature == signature(&[&wrapped, &wrapped], &wrapped))
    .then_some(())
}

#[derive(Default)]
pub(crate) struct Methods {
    ty: Option<l::Id>,
    layout: Option<c::RecordId>,
    operations: BTreeMap<l::Id, c::Arithmetic>,
}

impl Methods {
    fn matches(&self, adt: &l::Adt) -> bool {
        self.ty == Some(adt.id)
            && adt.builtin.is_none()
            && json!(adt.generics) == arguments(&[&word()], &[])
    }

    pub(crate) fn select_local(&mut self, source: &l::Translated, ty: &l::Type) -> Result<bool> {
        let l::Type::Adt(adt) = ty else {
            return Ok(false);
        };
        let Some(decl) = source.type_decls.get(adt.id).and_then(Option::as_ref) else {
            return Ok(false);
        };
        if decl.item_meta.diagnostic_item != "Wrapping" {
            return Ok(false);
        }
        if self.ty.is_none() {
            check_type(source, adt.id).ok_or(INVALID)?;
            self.ty = Some(adt.id);
        }
        self.matches(adt)
            .then_some(true)
            .ok_or_else(|| INVALID.into())
    }

    pub(crate) fn discover(
        &mut self,
        source: &l::Translated,
        call: &l::CallStatement,
    ) -> Result<bool> {
        let l::Function::Regular(target) = &call.call.func;
        let l::FunctionKind::Fun(id) = target.kind;
        let Some(decl) = source.fun_decls.get(id).and_then(Option::as_ref) else {
            return Ok(false);
        };
        let [root, num, wrapping, _, method] = decl.item_meta.name.as_slice() else {
            return Ok(false);
        };
        if root.ident() != Some("core")
            || num.ident() != Some("num")
            || wrapping.ident() != Some("wrapping")
        {
            return Ok(false);
        }
        let Some(name) = method.ident() else {
            return Ok(false);
        };
        let (operator, op) = match name {
            "add" => ("Add", c::Arithmetic::Add),
            "sub" => ("Sub", c::Arithmetic::Sub),
            "mul" => ("Mul", c::Arithmetic::Mul),
            _ => return Ok(false),
        };
        if !self.select_local(source, call.dest.ty.get())?
            || call.call.safety != "Inherit"
            || json!(target.generics) != arguments(&[], &[])
            || call.call.args.len() != 2
            || !call
                .call
                .args
                .iter()
                .all(|arg| matches!(arg.ty(),l::Type::Adt(adt) if self.matches(adt)))
        {
            return Err(INVALID.into());
        }
        cleanup_free_call(call)?;
        if let std::collections::btree_map::Entry::Vacant(entry) = self.operations.entry(id) {
            check_method(source, id, self.ty.ok_or(INVALID)?, name, operator).ok_or(INVALID)?;
            entry.insert(op);
        }
        Ok(true)
    }

    pub(crate) fn install(mut self, records: &mut super::RecordContext<'_>) -> Result<()> {
        if self.ty.is_some() {
            if records.layouts.len() >= 256 {
                return Err("record layout budget exceeded".into());
            }
            self.layout = Some(c::RecordId(records.layouts.len()));
            records.layouts.push(c::RecordLayout {
                fields: vec![c::RecordField {
                    name: "_0".into(),
                    ty: WORD,
                }],
            });
        }
        records.wrapping = self;
        Ok(())
    }

    pub(super) fn record(&self, adt: &l::Adt) -> Option<c::RecordId> {
        self.layout.filter(|_| self.matches(adt))
    }

    pub(super) fn copyable(&self, ty: &l::Type) -> bool {
        matches!(ty,l::Type::Adt(adt) if self.record(adt).is_some())
    }

    pub(super) fn operation(&self, call: &l::CallStatement) -> Option<c::Arithmetic> {
        let l::Function::Regular(target) = &call.call.func;
        let l::FunctionKind::Fun(id) = target.kind;
        self.operations.get(&id).copied()
    }
}

impl Lower<'_> {
    pub(super) fn wrapping_operation(
        &mut self,
        op: c::Arithmetic,
        call: &l::CallStatement,
        env: &Env,
        out: &mut Vec<c::Instruction>,
    ) -> Result<(c::ValueId, c::Type)> {
        self.check_unwind_storage(call)?;
        let record = self.records.wrapping.layout.ok_or(INVALID)?;
        let result = c::Type::Record(record);
        let [lhs, rhs] = call.call.args.as_slice() else {
            return Err(INVALID.into());
        };
        if self.locate(&call.dest)?.2 != result {
            return Err(INVALID.into());
        }
        let mut field = |operand: &l::Operand| -> Result<c::ValueId> {
            let (record, ty) = self.operand(operand, env, out)?;
            if ty != result {
                return Err(INVALID.into());
            }
            Ok(self.push(c::Operation::RecordField { record, field: 0 }, out))
        };
        let left = field(lhs)?;
        let right = field(rhs)?;
        let value = self.push(
            c::Operation::Binary {
                ty: c::UInt::U32,
                op,
                left,
                right,
                overflow: c::Overflow::Wrapping,
            },
            out,
        );
        let wrapped = self.push(
            c::Operation::Record {
                record,
                fields: vec![value],
            },
            out,
        );
        Ok((wrapped, result))
    }
}
