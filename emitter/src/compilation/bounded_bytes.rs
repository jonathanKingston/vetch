//! Only bounded read-only views cross from 32-bit Rust to 64-bit Lean.
//! The source header records both widths. Independently restrict validated
//! Core so no public value or arithmetic depends on their difference.
use super::{BoundarySpec, checked_manifest, close_program};
use crate::aeneas_core;
use core_ir::{
    BlockId, CompilationUnit, Operation as Op, PointerWidth, Type, UInt, ValidatedFunction,
};

fn word(ty: Type) -> bool {
    matches!(ty, Type::UInt(UInt::U8 | UInt::U32) | Type::Bool)
}

fn bounded_function(f: &ValidatedFunction) -> bool {
    let ir = f.ir();
    (ir.parameters.contains(&Type::ByteSlice)
        || (f.profile() == PointerWidth::Bits64 && word(ir.result)))
        && ir
            .parameters
            .iter()
            .all(|&t| word(t) || t == Type::ByteSlice)
        && (word(ir.result) || matches!(ir.result, Type::Record(_)))
        && ir.blocks.iter().enumerate().all(|(i, block)| {
            // No usize literals, arithmetic or unchecked conversions. Copies
            // and edges preserve the validated operand type. The only new
            // usize values are view lengths and zero-extended u32 offsets.
            block.instructions.iter().all(|inst| match &inst.operation {
                Op::Copy(_)
                | Op::ByteSliceLength(_)
                | Op::ByteSliceGet { .. }
                | Op::Compare { .. }
                | Op::Call { .. }
                | Op::Record { .. }
                | Op::RecordField { .. }
                | Op::Binary { ty: UInt::U32, .. } => true,
                Op::Literal(value) => word(value.ty()),
                Op::Cast { value, target } => matches!(
                    (f.value_type(BlockId(i), *value), target),
                    (Some(Type::UInt(UInt::U32)), UInt::Usize)
                        | (Some(Type::UInt(UInt::U8)), UInt::U32)
                ),
                _ => false,
            })
        })
}

pub fn compile_bounded_bytes(
    input: &[u8],
    manifest: &[u8],
    profile: PointerWidth,
) -> Result<CompilationUnit, String> {
    let manifest = checked_manifest(manifest)?;
    if !matches!(manifest.boundary, BoundarySpec::Scalars) {
        return Err("bounded byte slices require the checked scalar boundary".into());
    }
    let program = aeneas_core::lower_bound_scalars(
        input,
        &manifest.roots,
        manifest.source_artifacts.as_ref(),
        profile,
    )?;
    let unit = close_program(program, profile, manifest, vec![], None)?;
    if !unit.exports().iter().any(|e| {
        unit.functions()[e.function.0]
            .ir()
            .parameters
            .contains(&Type::ByteSlice)
    }) || !unit.enums().is_empty()
        || !unit
            .records()
            .iter()
            .all(|r| r.fields.iter().all(|field| word(field.ty)))
        || !unit.functions().iter().all(bounded_function)
    {
        return Err("expected bounded byte-slice functions".into());
    }
    Ok(unit)
}
