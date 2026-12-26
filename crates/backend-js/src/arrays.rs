//! Private flat immutable arrays; no public admission or unchecked dynamic keys.
use core_ir::{Boundary, CompilationUnit, Operation, Type};
use js_tooling::{Binary, BuildError, Expr, ModuleBuilder, Stmt, Symbol};
use std::collections::{BTreeMap, btree_map::Entry};

/// A dense array is bound once per distinct byte sequence in a closed unit.
/// Only indexed reads reference these private symbols. No array reaches Core
/// values, host calls or exports, so no caller can mutate the backing store.
pub(super) fn static_bytes<'a>(
    m: &mut ModuleBuilder,
    unit: &'a CompilationUnit,
    targets: &super::host_imports::Targets,
    body: &mut Vec<Stmt>,
) -> Result<BTreeMap<&'a [u8], Symbol>, super::LoweringError> {
    let mut tables = BTreeMap::new();
    for step in unit
        .functions()
        .iter()
        .flat_map(|f| &f.ir().blocks)
        .flat_map(|b| &b.instructions)
    {
        let Operation::StaticByte { bytes, .. } = &step.operation else {
            continue;
        };
        if !matches!(
            unit.boundary(),
            Boundary::CheckedRustScalars | Boundary::CheckedRustStrings
        ) || !unit.host_capabilities().is_empty()
            || targets.external
            || targets.wire
        {
            return Err(super::LoweringError::UnsupportedOperation(step.result));
        }
        if let Entry::Vacant(slot) = tables.entry(bytes.as_ref()) {
            let table = m.symbol("staticBytes")?;
            let values = bytes
                .iter()
                .map(|&b| Expr::number(b.into()))
                .collect::<Result<_, _>>()?;
            body.push(Stmt::constant(&table, Expr::record(values)));
            slot.insert(table);
        }
    }
    Ok(tables)
}

pub(crate) fn accepted(ty: Type) -> bool {
    matches!(ty, Type::Array { length, .. } if u32::try_from(length).is_ok())
}
pub(crate) fn length(ty: Type) -> u32 {
    let Type::Array { length, .. } = ty else {
        unreachable!("validated array fact")
    };
    u32::try_from(length).expect("array length admitted before construction")
}

/// Return a dense independent array. Every read/write carries a checked token;
/// zero-length copies return [] without executing an index check. Private input
/// shape and element representation are guaranteed by validated closed Core.
pub(crate) fn copy_helper(
    m: &mut ModuleBuilder,
    name: &Symbol,
    length: u32,
) -> Result<Stmt, BuildError> {
    let source = m.symbol("source")?;
    let output = m.symbol("copy")?;
    let position = m.symbol("position")?;
    let index = m.numeric_index("index")?;
    Ok(Stmt::function(
        name,
        vec![source.clone()],
        vec![
            Stmt::constant(&output, Expr::record(vec![])),
            Stmt::mutable(&position, Expr::number(0)?),
            Stmt::while_(
                Expr::binary(
                    Binary::Less,
                    Expr::local(&position),
                    Expr::number(u64::from(length))?,
                ),
                vec![
                    Stmt::checked_index(&index, Expr::local(&position), length),
                    Stmt::indexed_write(&output, &index, Expr::indexed_read(&source, &index)),
                    Stmt::assign(
                        &position,
                        Expr::binary(Binary::Add, Expr::local(&position), Expr::number(1)?),
                    ),
                ],
            ),
            Stmt::return_(Expr::local(&output)),
        ],
    ))
}

/// Only the whole, closed byte lookup can use a dense literal directly.
/// The validated input is a u8 on both targets, so widening it to usize
/// cannot change its Number representation. Do not erase any other uses,
/// reorder array slots, or skip an intervening instruction (even a trap).
pub(crate) fn byte_lookup(function: &core_ir::ValidatedFunction) -> Option<Vec<u8>> {
    use core_ir::{Terminator, UInt, Value};
    let ir = function.ir();
    let [block] = ir.blocks.as_slice() else {
        return None;
    };
    let [(input, Type::UInt(UInt::U8))] = block.parameters.as_slice() else {
        return None;
    };
    let [literals @ .., make, widen, get] = block.instructions.as_slice() else {
        return None;
    };
    let Operation::Array {
        element: UInt::U8,
        values,
    } = &make.operation
    else {
        return None;
    };
    if !(1..=256).contains(&literals.len())
        || values.len() != literals.len()
        || !matches!(widen.operation, Operation::Cast { value, target: UInt::Usize } if value == *input)
        || !matches!(get.operation, Operation::ArrayGet { array, index } if array == make.result && index == widen.result)
        || !matches!(block.terminator, Terminator::Return(id) if id == get.result)
    {
        return None;
    }
    literals
        .iter()
        .zip(values)
        .map(|(def, id)| match def.operation {
            Operation::Literal(Value::UInt {
                ty: UInt::U8,
                value,
            }) if def.result == *id => u8::try_from(value).ok(),
            _ => None,
        })
        .collect()
}

pub(crate) fn lookup_body(
    m: &mut ModuleBuilder,
    name: &Symbol,
    bytes: Vec<u8>,
) -> Result<Stmt, BuildError> {
    let input = m.symbol("argument")?;
    let table = m.symbol("table")?;
    let output = m.symbol("value")?;
    let values = bytes
        .into_iter()
        .map(|n| Expr::number(n.into()))
        .collect::<Result<_, _>>()?;
    Ok(Stmt::function(
        name,
        vec![input.clone()],
        vec![
            Stmt::constant(&table, Expr::record(values)),
            Stmt::checked_array_read(&output, &table, &input),
            Stmt::return_(Expr::local(&output)),
        ],
    ))
}
