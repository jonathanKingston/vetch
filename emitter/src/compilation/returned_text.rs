//! Signature-directed selection for an explicitly owned payload.
//! No guessed host policy and no retry after a failed compilation.
use super::{BoundarySpec, checked_manifest, close_program, llbc as l, llbc_unit};
use crate::scalar_core::owned_text;
use core_ir::{CompilationUnit, Type};

/// None means that no selected public record exposes a String field.
/// Matching programs must pass the closed source and Core checks.
pub fn compile_returned_text(
    input: &[u8],
    manifest: &[u8],
) -> Result<Option<CompilationUnit>, String> {
    super::LlbcInput::new(input).returned_text(manifest)
}

pub(in crate::compilation) fn compile_input(
    decoded: &super::LlbcInput<'_>,
    manifest: &[u8],
) -> Result<Option<CompilationUnit>, String> {
    let manifest = checked_manifest(manifest)?;
    let (source, profile) = decoded.checked(&manifest)?;
    let text = owned_text::Intrinsics::identify(source)?;
    let t = &source.translated;
    let selected = t.fun_decls.iter().flatten().any(|d| {
        if !d.item_meta.is_local
            || d.src != "Normal"
            || !d.item_meta.attr_info.public
            || !d
                .item_meta
                .name
                .last()
                .and_then(l::PathPart::ident)
                .is_some_and(|name| manifest.roots.iter().any(|r| r == name))
        {
            return false;
        }
        let Ok(sig) = serde_json::from_value::<l::Signature>(d.signature.clone()) else {
            return false;
        };
        let l::Type::Adt(a) = sig.output.get() else {
            return false;
        };
        t.type_decls.iter().flatten().any(|decl| {
            decl.def_id == a.id
                && decl.item_meta.is_local
                && decl.kind["Struct"].as_array().is_some_and(|fields| {
                    fields.iter().any(|field| {
                        serde_json::from_value::<l::Untagged<l::Type>>(field["ty"].clone())
                            .is_ok_and(|ty| text.is_string(ty.get()))
                    })
                })
        })
    });
    if !selected {
        return Ok(None);
    }
    if !matches!(manifest.boundary, BoundarySpec::Scalars)
        || t.fun_decls.iter().flatten().any(|d| d.item_meta.is_extern)
    {
        return Err("returned text requires an unhosted scalar manifest".into());
    }
    let program = llbc_unit::lower_returned_text(source, &manifest.roots, profile)?;
    if program
        .functions
        .iter()
        .any(|f| !f.parameters.is_empty() || !matches!(f.result, Type::String | Type::Record(_)))
        || !program.enums.is_empty()
        || program
            .records
            .iter()
            .any(|r| !matches!(r.fields.as_slice(),[f] if f.ty==Type::String))
    {
        return Err(
            "returned text requires only zero-input String and text-field producers".into(),
        );
    }
    close_program(program, profile, manifest, vec![], None).map(Some)
}

#[cfg(test)]
mod tests {
    use super::*;
    use core_ir::{FunctionId, RecordId, Value};

    #[test]
    #[ignore = "requires the original pinned owned-text fixture"]
    fn returned_string_requires_explicit_ownership() {
        let input = std::fs::read(std::env::var_os("LLBC_RETURNED_TEXT").unwrap()).unwrap();
        let spec=br#"{"roots":["into_record"],"exports":[{"name":"into_record","function":0}],"boundary":"checked_rust_scalars"}"#;
        let make=br#"{"roots":["make"],"exports":[{"name":"make","function":0}],"boundary":"checked_rust_scalars"}"#;
        assert_eq!(
            crate::compilation::compile("llbc", &input, spec)
                .err()
                .unwrap(),
            "scalar Core refuses statement/effect"
        );
        assert!(compile_returned_text(&input, make).unwrap().is_none());
        let unit = compile_returned_text(&input, spec).unwrap().unwrap();
        let expected = Value::record(RecordId(0), vec![Value::String("a\0\"\né😀".into())]);
        for _ in 0..2 {
            assert_eq!(unit.execute(FunctionId(0), &[], 128), Ok(expected.clone()));
        }
        let js = backend_js::lower_unit(&unit).unwrap();
        assert_eq!(js.source(), backend_js::lower_unit(&unit).unwrap().source());
    }
}
