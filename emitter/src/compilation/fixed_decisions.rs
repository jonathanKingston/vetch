//! Scalar decisions and separately selected byte control flow on a 64-bit Lean host.
//! The source header binds both widths. Inspect the closed Core too, so
//! even a private temporary or an erased helper cannot import usize.
use super::{BoundarySpec, checked_manifest, close_program};
use crate::aeneas_core;
use core_ir::{
    Arithmetic, Comparison, CompilationUnit, Operation as Op, Overflow, PointerWidth,
    Terminator as End, Type, UInt, ValidatedFunction,
};

fn public(ty: Type) -> bool {
    matches!(ty, Type::UInt(UInt::U32) | Type::Bool)
}

fn local(ty: Type) -> bool {
    public(ty) || ty == Type::UInt(UInt::U8)
}

fn decision(f: &ValidatedFunction, width: PointerWidth, bytes: bool) -> bool {
    let ir = f.ir();
    let port = if bytes { local } else { public };
    f.profile() == width
        && (!bytes || ir.parameters.contains(&Type::UInt(UInt::U8)))
        && ir.parameters.iter().copied().all(port)
        && port(ir.result)
        && ir.blocks.iter().all(|b| {
            b.parameters.iter().all(|&(_, ty)| local(ty))
                && b.instructions.iter().all(|i| match &i.operation {
                    Op::Copy(_) => true,
                    Op::Call { .. } => bytes,
                    Op::Binary {
                        ty: UInt::U32,
                        op: Arithmetic::Add | Arithmetic::Sub,
                        overflow: Overflow::Checked,
                        ..
                    } => bytes,
                    Op::Compare {
                        ty,
                        op: Comparison::Greater,
                        ..
                    } => bytes && local(*ty),
                    Op::Literal(v) => local(v.ty()),
                    Op::Compare {
                        ty,
                        op: Comparison::Equal,
                        ..
                    } => local(*ty),
                    _ => false,
                })
                && matches!(
                    b.terminator,
                    End::Return(_) | End::Jump(_) | End::Branch { .. }
                )
        })
}

/// This profile accepts a concrete Wasm32 Charon target. The caller
/// independently checks the target count, pointer size and bound identity.
pub fn wasm32_target(bytes: &[u8]) -> bool {
    serde_json::from_slice::<serde_json::Value>(bytes).is_ok_and(|doc| {
        let target = &doc["translated"]["target_information"][0];
        target["key"]
            .as_str()
            .is_some_and(|k| k.starts_with("wasm32-"))
            && target["value"]["arch"] == "Wasm32"
            && target["value"]["target_pointer_size"] == 4
    })
}

/// Check the source binding and the precise fixed-width fragment before
/// publishing a standalone module. The slice policy stays separate.
pub fn compile_fixed_decisions32(input: &[u8], manifest: &[u8]) -> Result<CompilationUnit, String> {
    compile_decisions(input, manifest, PointerWidth::Bits32, false)
}

/// Fixed-width byte branches may update a word and thread byte state
/// through a loop. Neither target may carry pointer-sized operations.
pub fn compile_byte_controls(
    input: &[u8],
    manifest: &[u8],
    width: PointerWidth,
) -> Result<CompilationUnit, String> {
    compile_decisions(input, manifest, width, true)
}

fn compile_decisions(
    input: &[u8],
    manifest: &[u8],
    width: PointerWidth,
    bytes: bool,
) -> Result<CompilationUnit, String> {
    let manifest = checked_manifest(manifest)?;
    let invalid = "expected unhosted fixed-width scalar decisions";
    if !matches!(manifest.boundary, BoundarySpec::Scalars)
        || !manifest.payload_views.is_empty()
        || manifest.exports.len() != manifest.roots.len()
        || manifest
            .exports
            .iter()
            .enumerate()
            .any(|(i, e)| e.function != i)
    {
        return Err(invalid.into());
    }
    let lower = if bytes {
        aeneas_core::lower_byte_controls
    } else {
        aeneas_core::lower_bound_scalars
    };
    let program = lower(
        input,
        &manifest.roots,
        manifest.source_artifacts.as_ref(),
        width,
    )?;
    if width == PointerWidth::Bits32
        && !manifest
            .source_artifacts
            .as_ref()
            .is_some_and(|a| wasm32_target(a.llbc.as_bytes()))
    {
        return Err("fixed decisions require a wasm32 target".into());
    }
    if !program.records.is_empty()
        || !program.enums.is_empty()
        || (!bytes && program.functions.len() != manifest.roots.len())
    {
        return Err(invalid.into());
    }
    let unit = close_program(program, width, manifest, vec![], None)?;
    if !unit.functions().iter().all(|f| decision(f, width, bytes)) {
        return Err(invalid.into());
    }
    Ok(unit)
}
