//! Explicit production-profile admission. Canonical output always means the
//! shared backend's spelling and self-contained arithmetic. No printer retry.
use super::{Bindings, Result};
use core_ir::{
    Arithmetic, Comparison, CompilationUnit, Operation, Overflow, PointerWidth, Type, UInt,
};
use llbc_emit_js::compilation::dom::checked_policy as checked_dom;
use llbc_emit_js::sha256_hex;
use llbc_emit_js::{llbc, scalar_core};

#[derive(Clone, Copy, PartialEq, Eq)]
pub(super) enum Route {
    Standard,
    Extended,
    Options,
    External,
    Named,
    Owned,
    Live,
}

impl Route {
    pub(super) fn check(self, bindings: &Bindings, paired: bool) -> Result<()> {
        if !matches!(self, Self::External | Self::Options | Self::Named)
            && (bindings.callback_state.is_some() || bindings.host_signatures.is_some())
        {
            return Err("explicit external host authority required".into());
        }
        if self == Self::Standard
            && (bindings.scalar_core_root.is_some()
                || bindings.checked_add_only
                || bindings.readable_locals
                || bindings.compact_locals)
        {
            return Err("unsupported shared output profile".into());
        }
        if matches!(
            self,
            Self::External | Self::Options | Self::Named | Self::Owned | Self::Live
        ) && (paired
            || !bindings.owned_collections
            || bindings.checked_add_only
            || bindings.scalar_core_root.is_some())
        {
            return Err("expected a single owned module without add-only or hybrid options".into());
        }
        if bindings.checked_add_only
            && (paired
                || bindings.scalar_core_root.is_some()
                || bindings.export_only.is_some()
                || !bindings.imports.is_empty())
        {
            return Err("add-only requires a complete unhosted module".into());
        }
        if bindings.scalar_core_root.is_some() && (paired || !bindings.imports.is_empty()) {
            return Err("scalar Core root requires one unhosted module".into());
        }
        Ok(())
    }
}

// Separate, opt-in host authority. Neither the bindings nor LLBC can
// authorize an import. Check the exact reviewed table before resolving
// every foreign declaration and checking its original Rust signature.
pub(super) fn option_policy(bindings: &Bindings, policy: &[u8]) -> Result<()> {
    if policy != include_bytes!("optional-text-host.json") {
        return Err("unapproved optional text host table".into());
    }
    let table = super::parse(policy)?;
    if bindings.imports != table.imports
        || bindings.host_signatures != table.host_signatures
        || bindings.callback_state.is_some()
        || bindings.export_only.is_some()
    {
        return Err("production bindings disagree with optional text authority".into());
    }
    Ok(())
}

// The reviewed multi-module project map at 3769bd9c is reused across
// independent build commands. Only its exact contents have this scope.
// It never authorizes imports. Altered or unrelated tables are per-job.
pub(super) fn project_map(bytes: &[u8]) -> bool {
    sha256_hex(bytes) == "defd1a68ba4f2d0c1714edd131fc16cdb91fb2f3c4790422da3e0de5e8e391b6"
}

// The legacy scalar-root check operates at 64 bits. Validate that request
// independently, then compile every selected root together through Core.
pub(super) fn scalar_root(source: &llbc::Source, root: &str, names: &[&str]) -> Result<()> {
    if source.translated.pointer_width()? != PointerWidth::Bits64 {
        return Err("scalar Core root requires a 64-bit target".into());
    }
    if !names.contains(&root) {
        return Err("scalar Core root must be a selected public function".into());
    }
    let mut declarations = source.translated.fun_decls.iter().flatten().filter(|d| {
        d.item_meta.is_local
            && !d.item_meta.is_extern
            && d.src == "Normal"
            && d.item_meta.name.last().and_then(llbc::PathPart::ident) == Some(root)
    });
    let decl = declarations.next().ok_or("missing scalar Core root")?;
    if declarations.next().is_some() {
        return Err("scalar Core root must resolve uniquely".into());
    }
    scalar_core::lower(decl)?;
    Ok(())
}

// Reject operations outside this closed subset, including unfamiliar new
// arithmetic, before lowering. Length tests and byte reads need no runtime.
pub(super) fn add_only(unit: &CompilationUnit) -> Result<()> {
    check_add_only(unit, false)
}

// Only for the separately validated bounded functional unit. An extracted
// loop can return its state as a private product or a single accumulator.
// Source calls and field reads still face the ordinary LLBC check.
// Walk every function, including each helper, before accepting the unit.
pub(super) fn bounded_add_only(unit: &CompilationUnit) -> Result<()> {
    check_add_only(unit, true)
}

fn check_add_only(unit: &CompilationUnit, extracted: bool) -> Result<()> {
    for (caller, f) in unit.functions().iter().enumerate() {
        for instruction in f.ir().blocks.iter().flat_map(|b| &b.instructions) {
            match &instruction.operation {
                Operation::RecordField { .. } if extracted => {}
                Operation::Call { function, .. }
                    if extracted
                        && function.0 > caller
                        && unit.exports().iter().all(|e| e.function != *function) =>
                {
                    let helper = unit.functions()[function.0].ir();
                    if !helper.parameters.contains(&Type::ByteSlice)
                        || !matches!(helper.result, Type::Record(_) | Type::UInt(UInt::U32))
                    {
                        return Err("add-only profile refuses non-add operation".into());
                    }
                }
                Operation::Literal(_)
                | Operation::Copy(_)
                | Operation::Not(_)
                | Operation::ByteSliceLength(_)
                | Operation::ByteSliceGet { .. }
                | Operation::Record { .. }
                | Operation::Cast {
                    target: UInt::Usize,
                    ..
                }
                | Operation::Compare {
                    op: Comparison::Equal | Comparison::NotEqual,
                    ..
                }
                | Operation::Compare {
                    ty: Type::UInt(UInt::Usize),
                    op: Comparison::Less,
                    ..
                }
                | Operation::Binary {
                    ty: UInt::U32,
                    op: Arithmetic::Add,
                    overflow: Overflow::Checked,
                    ..
                } => {}
                _ => return Err("add-only profile refuses non-add operation".into()),
            }
        }
    }
    Ok(())
}

/// Only the reviewed three-argument package can select these authorities.
/// This is a closed registry, not a mechanism for trusting a CLI argument.
/// The selected route must still validate the entire job and LLBC source.
pub(super) fn reviewed<'a>(
    bindings: &Bindings,
    bytes: &'a [u8],
) -> Result<Option<(Route, &'a [u8])>> {
    if bindings.imports.is_empty()
        && bindings.host_signatures.is_none()
        && bindings.callback_state.is_none()
    {
        return Ok(None);
    }
    if checked_dom(bytes) {
        return Ok(Some((Route::External, bytes)));
    }
    let policies: &[(Route, &[u8])] = &[
        (Route::Named, include_bytes!("../NAMED-CALLBACK-HOSTS.json")),
        (Route::Options, include_bytes!("optional-text-host.json")),
    ];
    for &(route, policy) in policies {
        let table = super::parse(policy)?;
        if bindings.imports == table.imports
            && bindings.host_signatures == table.host_signatures
            && bindings.callback_state == table.callback_state
        {
            return Ok(Some((route, policy)));
        }
    }
    Err("no reviewed host authority for these bindings".into())
}

pub(super) fn external_policy(bindings: &Bindings, bytes: &[u8], hosted: bool) -> Result<()> {
    // Deserialize with duplicate checks even for the empty (unhosted) table.
    let table = super::parse(bytes)?;
    if !hosted {
        if !bindings.imports.is_empty()
            || bindings.callback_state.is_some()
            || bindings.host_signatures.is_some()
            || serde_json::from_slice::<serde_json::Value>(bytes).ok()
                != Some(serde_json::json!({"imports":{}, "host_signatures":{}}))
        {
            return Err("unhosted external views require an empty host table".into());
        }
    } else {
        if !checked_dom(bytes) {
            return Err("unapproved external host table".into());
        }
        if bindings.imports != table.imports
            || bindings.host_signatures != table.host_signatures
            || bindings.callback_state != table.callback_state
            || bindings.export_only != table.export_only
            || bindings.exports != table.exports
        {
            return Err("production bindings disagree with external authority".into());
        }
    }
    Ok(())
}

pub(super) use llbc_emit_js::compilation::RecordInput;

/// Select the checked, unhosted collection validators from the selected
/// signatures. A name here is only a routing hint. The chosen validator
/// still checks the standard type, lifetimes, ownership and operations.
pub(super) fn collection_signature(source: &llbc::Source, bindings: &Bindings) -> bool {
    fn collection(ty: &llbc::Type, source: &llbc::Source) -> bool {
        use llbc::{IntegerType, Scalar, Type};
        if llbc_emit_js::compilation::text_maps::map_type(source, ty) {
            return true;
        }
        match ty {
            Type::Ref(_, inner, _) => collection(inner.get(), source),
            Type::Slice(inner, _) => !matches!(inner.get(),
                Type::Scalar(Scalar::Integer(IntegerType::Unsigned(kind))) if kind == "U8"),
            Type::Adt(adt) => {
                adt.builtin.as_deref() == Some("Str")
                    || source
                        .translated
                        .type_decls
                        .get(adt.id)
                        .and_then(Option::as_ref)
                        .is_some_and(|d| {
                            matches!(
                                d.item_meta.name.as_slice(),
                                [a, b, c] if matches!(
                                    (a.ident(), b.ident(), c.ident()),
                                    (Some("alloc"),Some("string"),Some("String"))
                                        | (Some("alloc"),Some("vec"),Some("Vec"))
                                )
                            )
                        })
            }
            _ => false,
        }
    }
    source.translated.fun_decls.iter().flatten().any(|d| {
        d.src == "Normal"
            && d.item_meta.is_local
            && !d.item_meta.is_extern
            && d.item_meta.attr_info.public
            && bindings.export_only.as_ref().is_none_or(|names| {
                d.item_meta
                    .name
                    .last()
                    .and_then(llbc::PathPart::ident)
                    .is_some_and(|name| names.iter().any(|s| s == name))
            })
            && (llbc_emit_js::compilation::char_predicate(d)
                || llbc_emit_js::compilation::byte_position(source, d)
                || serde_json::from_value::<llbc::Signature>(d.signature.clone()).is_ok_and(
                    |sig| {
                        sig.inputs
                            .iter()
                            .chain([&sig.output])
                            .any(|t| collection(t.get(), source))
                    },
                ))
    })
}

pub(super) fn record_input(source: &llbc::Source, bindings: &Bindings) -> Option<RecordInput> {
    let mut hint = None;
    for d in source.translated.fun_decls.iter().flatten() {
        if d.src != "Normal"
            || !d.item_meta.is_local
            || !d.item_meta.attr_info.public
            || bindings.export_only.as_ref().is_some_and(|names| {
                d.item_meta
                    .name
                    .last()
                    .and_then(llbc::PathPart::ident)
                    .is_none_or(|name| !names.iter().any(|s| s == name))
            })
        {
            continue;
        }
        match llbc_emit_js::compilation::record_root(source, d) {
            Some(RecordInput::External) => return Some(RecordInput::External),
            Some(RecordInput::Product) => hint = Some(RecordInput::Product),
            None => {}
        }
    }
    hint
}

// This module is compiled as a standalone adapter. Run this focused test
// with the scanner's actual bounded document and source-bound manifest.
#[cfg(test)]
mod tests {
    use super::*;
    use llbc_emit_js::compilation::compile_bounded_bytes;

    #[test]
    #[ignore = "requires the paired bounded scanner artifacts"]
    fn extracted_loop_add_only() {
        let read = |key| std::fs::read_to_string(std::env::var_os(key).unwrap()).unwrap();
        let doc = read("VETCH_BOUNDED_DOCUMENT");
        let manifest = read("VETCH_BOUNDED_MANIFEST");
        let compile = |s: &str| {
            compile_bounded_bytes(s.as_bytes(), manifest.as_bytes(), PointerWidth::Bits64).unwrap()
        };
        let clean = compile(&doc);
        let refused = "add-only profile refuses non-add operation";
        assert_eq!(add_only(&clean).unwrap_err(), refused);
        bounded_add_only(&clean).unwrap();
        let original: serde_json::Value = serde_json::from_str(&doc).unwrap();
        let arity = clean.exports().len();
        let private = &original["functions"].as_array().unwrap()[arity..];
        assert!(!private.is_empty());
        for i in arity..arity + private.len() {
            let mut edited = original.clone();
            let helper = &mut edited["functions"][i]["body"];
            assert_eq!(helper[0], "loop");
            let before = helper.to_string();
            let after = before.replacen("[\"add\",", "[\"sub\",", 1);
            assert_ne!(before, after);
            *helper = serde_json::from_str(&after).unwrap();
            // A checked subtraction is a valid bounded operation, but the
            // add-only profile must find it even when the caller is unchanged.
            let changed = compile(&edited.to_string());
            assert_eq!(bounded_add_only(&changed).unwrap_err(), refused);
        }
    }
}
