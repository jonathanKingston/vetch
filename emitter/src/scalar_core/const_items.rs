//! Resolve a named scalar constant at its LLBC read. Keep the proof of the
//! declaration/initializer link separate from the spelling of its Rust name.
use super::{RecordContext, Result, c, l};
use serde_json::{Value, json};
use std::cell::RefCell;
use std::collections::BTreeMap;
use std::rc::Rc;

#[cfg(test)]
mod tests;

const INVALID: &str = "invalid scalar const item";

/// Per-source cache shared by preflight and lowering. A pending slot detects
/// a cycle before lowering a second copy of the initializer.
#[derive(Default)]
pub(crate) struct Cache(RefCell<BTreeMap<l::Id, Option<Constant>>>);

#[derive(Clone)]
struct Constant {
    value: c::Value,
    arithmetic: Option<Rc<c::Block>>,
}

impl super::Lower<'_> {
    pub(super) fn const_item(
        &mut self,
        place: &l::Place,
        out: &mut Vec<c::Instruction>,
    ) -> Result<(c::ValueId, c::Type)> {
        let constant = read(self.records, place)?;
        let ty = constant.value.ty();
        let Some(block) = constant.arithmetic else {
            return Ok((self.push(c::Operation::Literal(constant.value), out), ty));
        };
        // Preserve checked arithmetic for the source/target expression checker.
        // The closed block was already validated and evaluated without a trap.
        let mut ids = BTreeMap::new();
        for ins in &block.instructions {
            let mut op = ins.operation.clone();
            match &mut op {
                c::Operation::Literal(_) => {}
                c::Operation::Copy(value) => *value = ids[&*value],
                c::Operation::Binary { left, right, .. }
                | c::Operation::Word32 { left, right, .. } => {
                    *left = ids[&*left];
                    *right = ids[&*right];
                }
                _ => return Err(INVALID.into()),
            }
            ids.insert(ins.result, self.push(op, out));
        }
        let c::Terminator::Return(result) = block.terminator else {
            return Err(INVALID.into());
        };
        Ok((ids[&result], ty))
    }
}

fn args() -> Value {
    json!({"regions":[],"types":[],"const_generics":[],"trait_refs":[]})
}

fn scalar(ty: &l::Type) -> Result<c::Type> {
    match super::ty(ty) {
        Ok(t @ (c::Type::UInt(_) | c::Type::Bool | c::Type::F64 | c::Type::I32)) => Ok(t),
        _ => Err("const item requires a scalar type".into()),
    }
}

pub(super) fn check(records: &RecordContext<'_>, place: &l::Place) -> Result<()> {
    read(records, place).map(drop)
}

fn read(records: &RecordContext<'_>, place: &l::Place) -> Result<Constant> {
    let l::PlaceKind::Global(reference) = &place.kind else {
        return Err(INVALID.into());
    };
    let id = reference.id;
    let global = *records.promoted_globals.get(&id).ok_or(INVALID)?;
    let ty = scalar(place.ty.get())?;
    if reference.generics != args() || global.def_id != id || global.global_kind != "NamedConst" {
        return Err(INVALID.into());
    }
    let cache = &records.const_items.0;
    if let Some(value) = cache.borrow().get(&id) {
        let value = value.as_ref().ok_or("cyclic scalar const item")?;
        return (value.value.ty() == ty)
            .then(|| value.clone())
            .ok_or_else(|| INVALID.into());
    }
    if cache.borrow().values().filter(|v| v.is_none()).count() >= 32 {
        return Err("scalar const item dependency depth exceeded".into());
    }
    cache.borrow_mut().insert(id, None);
    let result = resolve(records, global).and_then(|value| {
        (value.value.ty() == ty)
            .then_some(value)
            .ok_or_else(|| INVALID.into())
    });
    match &result {
        Ok(value) => {
            cache.borrow_mut().insert(id, Some(value.clone()));
        }
        Err(_) => {
            cache.borrow_mut().remove(&id);
        }
    }
    result
}

pub(crate) fn same_name(name: &Value, path: &[l::PathPart]) -> bool {
    name.as_array().is_some_and(|parts| {
        !parts.is_empty()
            && parts.len() == path.len()
            && parts
                .iter()
                .zip(path)
                .all(|(part, expected)| match expected {
                    l::PathPart::Ident { ident } => *part == json!({"Ident":ident}),
                    l::PathPart::Other(data) => part == data,
                    l::PathPart::Builtin { .. } => false,
                })
    })
}

/// An initializer shares its name with the global in Charon's independent
/// index. Reject conflicting aliases, duplicate entries and missing links.
fn indexed(source: &l::Translated, global: &l::GlobalDeclaration, id: l::Id) -> bool {
    let Some(rows) = source.item_names.as_array() else {
        return false;
    };
    let name = &global.item_meta["name"];
    let keys = [json!({"Global":global.def_id}), json!({"Fun":id})];
    let mut found = [false; 2];
    for row in rows {
        if let Some(i) = keys.iter().position(|key| key == &row["key"]) {
            if found[i] || &row["value"] != name {
                return false;
            }
            found[i] = true;
        } else if &row["value"] == name {
            return false;
        }
    }
    found == [true; 2]
}

fn resolve(records: &RecordContext<'_>, global: &l::GlobalDeclaration) -> Result<Constant> {
    let profile = records.shared_profile.ok_or(INVALID)?;
    let source = records.word_source.ok_or(INVALID)?;
    let ty: l::Untagged<l::Type> =
        serde_json::from_value(global.ty.clone()).map_err(|_| INVALID)?;
    let ty = scalar(ty.get())?;
    let decl = initializer(source, global)?;
    let meta = &decl.item_meta;
    let value = if meta.is_local && meta.opacity == "Transparent" {
        local(records, decl, profile)?
    } else if !meta.is_local
        && meta.attr_info.public
        && meta.opacity == "Foreign"
        && decl.body == "Opaque"
    {
        Constant {
            value: primitive(&meta.name, &empty_params(), source, profile).ok_or(INVALID)?,
            arithmetic: None,
        }
    } else {
        return Err(INVALID.into());
    };
    (value.value.ty() == ty)
        .then_some(value)
        .ok_or_else(|| INVALID.into())
}

fn empty_params() -> Value {
    json!({"regions":[], "types":[], "const_generics":[], "trait_clauses":[],
                        "outlives":[], "trait_type_constraints":[]})
}

/// Authenticate the bidirectional identity and initializer signature before
/// checking the body in the scalar or private fixed-array domain.
pub(crate) fn initializer<'a>(
    source: &'a l::Translated,
    global: &l::GlobalDeclaration,
) -> Result<&'a l::Declaration> {
    let call = &global.value["Untagged"]["kind"]["Call"];
    let id = call[0]["kind"]["Fun"]
        .as_u64()
        .and_then(|i| usize::try_from(i).ok())
        .ok_or(INVALID)?;
    let decl = source
        .fun_decls
        .get(id)
        .and_then(Option::as_ref)
        .ok_or(INVALID)?;
    let ptr_ty: l::Untagged<l::Type> =
        serde_json::from_value(global.ptr_metadata["Untagged"]["ty"].clone())
            .map_err(|_| INVALID)?;
    let meta = &decl.item_meta;
    let params = empty_params();
    if decl.def_id != id
        || source
            .global_decls
            .get(global.def_id)
            .and_then(Option::as_ref)
            .is_none_or(|d| d.def_id != global.def_id)
        || !indexed(source, global, id)
        || !matches!(ptr_ty.get(), l::Type::Adt(adt) if super::unit_adt(adt))
        || global.ptr_metadata["Untagged"]["kind"] != json!({"Adt":[null,[]]})
        || global.src != "Normal"
        || global.generics != params
        || json!(decl.generics) != params
        || global.item_meta["is_local"] != meta.is_local
        || global.item_meta["is_extern"] != false
        || global.item_meta["has_errors"] != false
        || !global.item_meta["lang_item"].is_null()
        || !global.item_meta["diagnostic_item"].is_null()
        || meta.is_extern
        || meta.lang_item.is_some()
        || !meta.diagnostic_item.is_null()
        || global.item_meta["attr_info"]["public"] != meta.attr_info.public
        || global.item_meta["opacity"] != meta.opacity
        || !same_name(&global.item_meta["name"], &meta.name)
        || global.value
            != json!({"Untagged":{"ty":global.ty,"kind":{
            "Call":[{"kind":{"Fun":id},"generics":args()},[]]}}})
        || decl.src != json!({"GlobalInitializer":{"id":global.def_id,"generics":args()}})
        || decl.signature
            != json!({"is_unsafe":false,"abi":"Rust","is_variadic":false,
                                    "inputs":[],"output":global.ty})
    {
        return Err(INVALID.into());
    }
    Ok(decl)
}

/// Charon leaves core's inherent integer initializers opaque. Check the
/// receiver as well as the result type, since every BITS has type u32.
fn primitive(
    path: &[l::PathPart],
    params: &Value,
    source: &l::Translated,
    profile: c::PointerWidth,
) -> Option<c::Value> {
    fn ident(part: &l::PathPart) -> Option<&str> {
        match part {
            l::PathPart::Ident { ident: (name, id) } if id == 0 => Some(name),
            _ => None,
        }
    }
    let [root, num, l::PathPart::Other(implementation), item] = path else {
        return None;
    };
    let owner = &implementation["Impl"]["Ty"];
    if ident(root)? != "core"
        || ident(num)? != "num"
        || *implementation
            != json!({"Impl":{"Ty":{"params":params,
            "skip_binder":owner["skip_binder"],"kind":"InherentImplBlock"}}})
    {
        return None;
    }
    let ty: l::Untagged<l::Type> = serde_json::from_value(owner["skip_binder"].clone()).ok()?;
    let c::Type::UInt(width) = super::ty(ty.get()).ok()? else {
        return None;
    };
    // Resolve usize against the checked LLBC target, even when this emitter
    // was itself compiled for a different pointer width.
    if width == c::UInt::Usize && source.pointer_width().ok()? != profile {
        return None;
    }
    let (max, bits) = match (width, profile) {
        (c::UInt::U8, _) => (u64::from(u8::MAX), u8::BITS),
        (c::UInt::U32, _) | (c::UInt::Usize, c::PointerWidth::Bits32) => {
            (u64::from(u32::MAX), u32::BITS)
        }
        (c::UInt::U64, _) | (c::UInt::Usize, c::PointerWidth::Bits64) => (u64::MAX, u64::BITS),
    };
    let (ty, value) = match ident(item)? {
        "MIN" => (width, 0),
        "MAX" => (width, max),
        "BITS" => (c::UInt::U32, u64::from(bits)),
        _ => return None,
    };
    Some(c::Value::UInt { ty, value })
}

/// Admit closed, straight-line scalar initializers only. Resolve dependencies
/// first so nested constants don't recurse through the full function lowerer.
/// Use Core's checked arithmetic and overflow behavior even at compile time.
fn local(
    records: &RecordContext<'_>,
    decl: &l::Declaration,
    profile: c::PointerWidth,
) -> Result<Constant> {
    let l::Body::Structured(body) =
        serde_json::from_value(decl.body.clone()).map_err(|_| INVALID)?
    else {
        return Err(INVALID.into());
    };
    if body.locals.arg_count != 0
        || body
            .locals
            .locals
            .iter()
            .any(|l| scalar(l.ty.get()).is_err())
    {
        return Err(INVALID.into());
    }
    let visit = |operand: &l::Operand| -> Result<()> {
        if let l::Operand::Read(place) = operand {
            read(records, place)?;
        }
        Ok(())
    };
    for stmt in &body.body.statements {
        match &stmt.kind {
            l::StatementKind::StorageLive(_)
            | l::StatementKind::StorageDead(_)
            | l::StatementKind::Return => {}
            l::StatementKind::Assign(_, l::Rvalue::Use(op, mode)) if mode == "Yes" => visit(op)?,
            l::StatementKind::Assign(_, l::Rvalue::UnaryOp(_, op)) => visit(op)?,
            l::StatementKind::Assign(_, l::Rvalue::BinaryOp(_, a, b)) => {
                visit(a)?;
                visit(b)?;
            }
            _ => return Err("unsupported scalar const item initializer".into()),
        }
    }
    let checked = super::lower_raw(decl, &BTreeMap::new(), records)?
        .validate(profile)
        .map_err(|e| format!("invalid scalar const item Core: {e}"))?;
    let value = checked
        .execute_with_fuel(&[], 4096)
        .map_err(|e| format!("scalar const item evaluation failed: {e:?}"))?;
    // Cap duplication for shared subexpressions in chains of local constants.
    // Larger expressions and other scalar operations keep their checked value.
    let arithmetic = match checked.ir().blocks.as_slice() {
        [block]
            if block.parameters.is_empty()
                && block.instructions.len() <= 64
                && block.instructions.iter().any(|ins| {
                    matches!(
                        ins.operation,
                        c::Operation::Binary { .. } | c::Operation::Word32 { .. }
                    )
                })
                && block.instructions.iter().all(|ins| {
                    matches!(
                        ins.operation,
                        c::Operation::Literal(_)
                            | c::Operation::Copy(_)
                            | c::Operation::Binary { .. }
                            | c::Operation::Word32 { .. }
                    )
                }) =>
        {
            Some(Rc::new(block.clone()))
        }
        _ => None,
    };
    Ok(Constant { value, arithmetic })
}
