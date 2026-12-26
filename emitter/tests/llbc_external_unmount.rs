//! The same source witness, shared Core graph, Oxc module and declarations
//! used by the opt-in CLI, on both pinned source profiles and the actual root.
use backend_js::{
    CheckedExternalTargets, HostImport, LoweringError, lower_unit_with_external_targets,
    lower_unit_with_host_imports,
};
use core_ir::{ExternalEffect, ExternalType, FunctionId, PointerWidth, RecordAccess, Type};
use llbc_emit_js::compilation::{compile_hosted_llbc_external, compile_hosted_llbc_wire};
use std::{fs, path::PathBuf};

const HOSTS: &[u8] = br#"{
   "imports":{"dispose_value":["./fixture.mjs","dispose_value"]},
   "host_signatures":{"dispose_value":[["u32"],"unit"]}
}"#;
const DRAIN: &[u8] = br#"{
    "roots":["drain"],"exports":[{"name":"drain","function":0}],"boundary":"checked_rust_scalars"
}"#;

fn file(key: &str) -> Vec<u8> {
    fs::read(PathBuf::from(std::env::var_os(key).unwrap())).unwrap()
}

fn emitted(input: &[u8], manifest: &[u8], host_table: &[u8]) -> (PointerWidth, String, String) {
    let (unit, targets) = compile_hosted_llbc_external(input, manifest, host_table).unwrap();
    let abi = targets.external.unwrap();
    assert_eq!(unit.external_abi(), Some(&abi));
    assert_eq!(abi.roots, [FunctionId(0)]);
    let (parameters, result) = unit.signature(FunctionId(0)).unwrap();
    assert!(matches!(
        parameters,
        [Type::External(ExternalType::Record {
            access: RecordAccess::ReadWrite,
            ..
        })]
    ));
    assert_eq!(result, Type::Unit);
    assert!(matches!(
        abi.capabilities.iter().map(|entry| entry.effect).collect::<Vec<_>>().as_slice(),
        [
            ExternalEffect::CaptureVector { access: RecordAccess::ReadOnly, .. },
            ExternalEffect::LengthPositive { .. },
            ExternalEffect::CaptureVector { access: RecordAccess::ReadWrite, .. },
            ExternalEffect::RemoveFirst { .. },
            ExternalEffect::CallU32Field { checked_host, .. },
        ] if *checked_host == targets.imports[0].capability
    ));
    let effects = abi
        .capabilities
        .iter()
        .map(|entry| entry.id)
        .collect::<Vec<_>>();
    let imports = targets
        .imports
        .iter()
        .map(|mapping| HostImport {
            capability: mapping.capability,
            specifier: &mapping.specifier,
            exported_name: &mapping.exported_name,
        })
        .collect::<Vec<_>>();
    assert_eq!(
        lower_unit_with_host_imports(&unit, &imports).unwrap_err(),
        LoweringError::UnsupportedSignature
    );
    let js = lower_unit_with_external_targets(
        &unit,
        &imports,
        &[],
        None,
        CheckedExternalTargets {
            roots: &abi.roots,
            effects: &effects,
        },
    )
    .unwrap();
    (
        unit.profile(),
        js.source().to_owned(),
        llbc_emit_js::declarations::emit(&unit).unwrap(),
    )
}

#[test]
#[ignore = "requires two freshly extracted positive and one custom Drop LLBC fixture"]
fn fresh_native_and_wasm32_profiles_and_default_refusal() {
    let native = file("LLBC_EXTERNAL_REMOVE_NATIVE");
    let wasm = file("LLBC_EXTERNAL_REMOVE_WASM");
    let (profile, native_js, native_declarations) = emitted(&native, DRAIN, HOSTS);
    assert_eq!(profile, PointerWidth::Bits64);
    let (profile, wasm_js, wasm_declarations) = emitted(&wasm, DRAIN, HOSTS);
    assert_eq!(profile, PointerWidth::Bits32);
    assert_eq!(native_js, wasm_js);
    assert_eq!(native_declarations, wasm_declarations);
    assert!(native_declarations.contains(r#""entries": Array<$Record1>"#));
    assert!(native_declarations.ends_with("export function drain(p0: $Record0): void;\n"));
    assert!(compile_hosted_llbc_wire(&native, DRAIN, HOSTS).is_err());
    let droppable = file("LLBC_EXTERNAL_REMOVE_CUSTOM_DROP");
    let error = compile_hosted_llbc_external(&droppable, DRAIN, HOSTS)
        .err()
        .unwrap();
    assert!(
        error.contains("Drop") || error.contains("destructor"),
        "{error}"
    );
    let not_exported = br#"{
        "roots":["drain"],"exports":[],"boundary":"checked_rust_scalars"
    }"#;
    assert!(compile_hosted_llbc_external(&native, not_exported, HOSTS).is_err());
    let denied = br#"{"imports":{},"host_signatures":{}}"#;
    assert!(compile_hosted_llbc_external(&native, DRAIN, denied).is_err());
}

#[test]
#[ignore = "requires exact unchanged TodoMVC LLBC and checked host bindings"]
fn unchanged_todomvc_unmount_and_forged_event_refusal() {
    let input = file("LLBC_EXTERNAL_REMOVE_ACTUAL");
    let table = file("LLBC_EXTERNAL_REMOVE_BINDINGS");
    let manifest = br#"{
        "roots":["unmount"],"exports":[{"name":"unmount","function":0}],
        "boundary":"checked_rust_scalars"
    }"#;
    let (_, js, declarations) = emitted(&input, manifest, &table);
    assert_eq!(js.matches(".splice(").count(), 1);
    assert!(js.contains("import { dom_unlisten"));
    assert!(declarations.contains(r#""editing": null | { value: number }"#));
    assert!(declarations.ends_with("export function unmount(p0: $Record0): void;\n"));

    let unsupported = br#"{
        "roots":["unmount","on_event"],
        "exports":[{"name":"unmount","function":0},{"name":"on_event","function":1}],
        "boundary":"checked_rust_scalars"
    }"#;
    let mut forged: serde_json::Value = serde_json::from_slice(&input).unwrap();
    let root = forged["translated"]["fun_decls"]
        .as_array_mut()
        .unwrap()
        .iter_mut()
        .filter_map(|slot| slot.get_mut("Ok"))
        .find(|decl| {
            decl["item_meta"]["name"]
                .pointer("/Untagged/elem")
                .is_some_and(|part| part["Ident"][0] == "on_event")
        })
        .unwrap();
    let scalar = root
        .pointer_mut("/body/Structured/body/statements/16/kind/Switch/branches/4/statements/6/kind/Call/call/args/2/Const/Untagged/ty/Untagged/Scalar")
        .unwrap();
    assert_eq!(*scalar, "Bool");
    *scalar = serde_json::json!({"Integer": {"Unsigned": "U32"}});
    let error =
        compile_hosted_llbc_external(&serde_json::to_vec(&forged).unwrap(), unsupported, &table)
            .err()
            .unwrap();
    assert!(
        error.contains("direct event arm requires its original scoped App and Event arguments"),
        "{error}"
    );
}
