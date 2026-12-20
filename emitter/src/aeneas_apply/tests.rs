use super::*;
use crate::compilation::{HostTargets, Program};

#[test]
#[ignore = "requires unchanged TodoMVC source, bindings and independently checked Lean replay"]
fn unchanged_apply_joins_only_checked_live_signatures() {
    let read = |name| std::fs::read(std::env::var_os(name).unwrap()).unwrap();
    let (lean, object, llbc, bindings, replay) = (
        read("AENEAS_APPLY_LEAN"),
        read("AENEAS_APPLY_OLEAN"),
        read("LLBC_LIVE_SNAPSHOT_ACTUAL"),
        read("LLBC_APPLY_BINDINGS"),
        read("AENEAS_LIVE_APPLY_WITNESS"),
    );
    let files = SourceFiles {
        lean: &lean,
        lean_object: &object,
        llbc: &llbc,
        bindings: &bindings,
    };
    let apply = prepare(&replay, &replay, files).unwrap();
    let mut wrong: serde_json::Value = serde_json::from_slice(&replay).unwrap();
    wrong["snapshot"] = wrong["render"].clone();
    let wrong = serde_json::to_vec(&wrong).unwrap();
    assert!(prepare(&wrong, &replay, files).is_err());
    assert!(
        prepare(&wrong, &wrong, files)
            .err()
            .is_some_and(|error| error == SOURCE)
    );

    let app = c::RecordId(0);
    let model = c::RecordId(1);
    let layout = ApplyLayout {
        app,
        model,
        model_field: apply.model_field,
        editing_field: apply.editing_field,
    };
    let records = std::collections::BTreeMap::from([
        (apply.app.clone(), app),
        (apply.model.clone(), model),
        (apply.save.task.clone(), c::RecordId(2)),
        (apply.save.saved_task.clone(), c::RecordId(3)),
        (apply.save.snapshot.clone(), c::RecordId(4)),
    ]);
    let stub = |parameters| c::Function {
        parameters,
        result: c::Type::Unit,
        blocks: vec![],
    };
    let mut registry = Registry {
        program: Program {
            functions: vec![
                stub(vec![c::Type::Record(model)]),
                stub(vec![layout.model_type(), layout.editing_type()]),
            ],
            records: vec![
                c::RecordLayout {
                    fields: vec![
                        c::RecordField {
                            name: "model".into(),
                            ty: c::Type::Record(model),
                        },
                        c::RecordField {
                            name: "editing".into(),
                            ty: c::Type::Option(c::OptionPayload::UInt(c::UInt::U32)),
                        },
                    ],
                },
                c::RecordLayout { fields: vec![] },
                c::RecordLayout { fields: vec![] },
                c::RecordLayout { fields: vec![] },
                c::RecordLayout { fields: vec![] },
            ],
            enums: vec![],
        },
        profile: c::PointerWidth::Bits64,
        declarations: Default::default(),
        record_ids: &records,
        enum_ids: &Default::default(),
        capabilities: vec![],
        targets: HostTargets::default(),
    };
    let save = c::FunctionId(0);
    let render = c::FunctionId(1);
    assert!(apply.append_to(&mut registry, save, render).is_err());
    assert_eq!(registry.program.functions.len(), 2);
    assert!(registry.targets.external.is_none() && registry.capabilities.is_empty());
    use crate::compilation::HostMapping;
    let host = &apply.save.write;
    registry.capabilities.push(c::HostCapability {
        name: host.symbol.clone(),
        parameters: vec![c::Type::Str, c::Type::Record(c::RecordId(4))],
        result: c::Type::Unit,
    });
    let mut mapping = HostMapping {
        capability: c::HostCapabilityId(0),
        specifier: host.target_module.clone(),
        exported_name: "wrong_write".into(),
    };
    registry.targets.owned_imports.push(mapping);
    assert!(apply.append_save_to(&mut registry).is_err());
    assert_eq!(registry.program.functions.len(), 2);
    assert!(registry.targets.external.is_none());
    mapping = registry.targets.owned_imports.pop().unwrap();
    mapping.exported_name = host.target_export.clone();
    registry.targets.owned_imports.push(mapping);
    let save = apply.append_save_to(&mut registry).unwrap();
    assert_eq!(save, c::FunctionId(2));
    assert_eq!(
        registry.program.functions[save.0].parameters,
        [layout.model_type()]
    );
    let before = registry.capabilities.len();
    let private = apply.append_to(&mut registry, save, render).unwrap();
    assert_eq!(private, c::FunctionId(3));
    assert_eq!(
        registry.program.functions[private.0].parameters,
        [layout.app_type(), c::Type::Bool]
    );
    assert_eq!(registry.capabilities.len(), before + 2);
    assert!(
        registry.declarations.is_empty() && registry.targets.external.unwrap().roots.is_empty()
    );
}

#[test]
#[ignore = "requires the pinned unchanged TodoMVC Aeneas and LLBC artifacts"]
fn unchanged_apply_uses_the_real_aeneas_renderer_helpers() {
    use crate::sha256_hex;
    use backend_js::{CheckedExternalTargets, CheckedOwnedRecordImport, HostImport};
    use serde_json::Value;
    use std::collections::BTreeMap;

    let read = |name| std::fs::read(std::env::var_os(name).unwrap()).unwrap();
    let (lean, object, llbc, bindings, replay, private) = (
        read("AENEAS_APPLY_LEAN"),
        read("AENEAS_APPLY_OLEAN"),
        read("LLBC_LIVE_SNAPSHOT_ACTUAL"),
        read("LLBC_APPLY_BINDINGS"),
        read("AENEAS_LIVE_APPLY_WITNESS"),
        read("AENEAS_MOUNT_PRIVATE_IR"),
    );
    assert_eq!(
        sha256_hex(&private),
        "96da17cbf960515cd0a7fb749264c1c62bcd27c4e7943ad399808921b4a59e8f"
    );
    let files = SourceFiles {
        lean: &lean,
        lean_object: &object,
        llbc: &llbc,
        bindings: &bindings,
    };
    let apply = prepare(&replay, &replay, files).unwrap();
    let private: Value = serde_json::from_slice(&private).unwrap();
    let doc = &private["private_aeneas_result"];
    let roots = [
        "view.required",
        "js_dom.optional_element",
        "view.remove_remaining",
        "view.child",
        "js_dom.Element.id",
        "js_dom.Element.append",
        "js_dom.Element.insert_before",
        "js_dom.Element.next_element_sibling",
        "js_dom.Element.remove_node",
    ]
    .map(|name| format!("TodoMvcModel.{name}"));
    let declarations = roots
        .iter()
        .enumerate()
        .map(|(i, name)| (name.clone(), c::FunctionId(i)))
        .collect::<BTreeMap<_, _>>();
    let llbc: l::Source = serde_json::from_slice(&llbc).unwrap();
    let doc_bytes = serde_json::to_vec(doc).unwrap();
    assert_eq!(
        crate::aeneas_core::lower_hosted_program(&doc_bytes, &roots, &llbc, &bindings)
            .err()
            .as_deref(),
        Some("public Aeneas optional records are outside current admission")
    );
    let (program, capabilities, targets) =
        crate::aeneas_core::lower_private_host_helpers(&doc_bytes, &roots, &llbc, &bindings)
            .unwrap();
    let record_ids = doc["records"]
        .as_array()
        .unwrap()
        .iter()
        .enumerate()
        .map(|(i, layout)| (layout["name"].as_str().unwrap().to_owned(), c::RecordId(i)))
        .collect::<BTreeMap<_, _>>();
    let enum_ids = doc["enums"]
        .as_array()
        .unwrap()
        .iter()
        .enumerate()
        .map(|(i, layout)| (layout["name"].as_str().unwrap().to_owned(), c::EnumId(i)))
        .collect::<BTreeMap<_, _>>();
    let mut registry = Registry {
        program,
        capabilities,
        targets,
        declarations,
        profile: c::PointerWidth::Bits64,
        record_ids: &record_ids,
        enum_ids: &enum_ids,
    };
    let app = record_ids[&apply.app];
    let missing = roots[1].clone();
    let original = registry.declarations.remove(&missing).unwrap();
    let before = registry.program.functions.len();
    assert!(apply.append_renderer_to(&mut registry, files).is_err());
    assert_eq!(registry.program.functions.len(), before);
    assert!(registry.targets.external.is_none());
    registry.declarations.insert(missing, original);
    let render = apply.append_renderer_to(&mut registry, files).unwrap();
    let save = apply.append_save_to(&mut registry).unwrap();
    let call = apply.append_to(&mut registry, save, render).unwrap();
    let root = c::FunctionId(registry.program.functions.len());
    let app_rw = c::Type::External(c::ExternalType::Record {
        record: app,
        access: c::RecordAccess::ReadWrite,
    });
    let app_ro = registry.program.functions[call.0].parameters[0];
    let abi = registry.targets.external.as_mut().unwrap();
    abi.roots.push(root);
    let share = Effects {
        function: root,
        capabilities: &mut registry.capabilities,
        abi,
    }
    .add(
        "test_readonly_app",
        c::ExternalEffect::ShareRecord { record: app },
        &[app_rw],
        app_ro,
    );
    use crate::external_core::{U32, call as invoke, host, instruction, word};
    registry.program.functions.push(c::Function {
        parameters: vec![app_rw, U32],
        result: c::Type::Unit,
        blocks: vec![c::Block {
            parameters: vec![(c::ValueId(0), app_rw), (c::ValueId(1), U32)],
            instructions: vec![
                host(2, share, &[0]),
                word(3, 1),
                instruction(
                    4,
                    c::Operation::Compare {
                        ty: U32,
                        op: c::Comparison::Equal,
                        left: c::ValueId(1),
                        right: c::ValueId(3),
                    },
                ),
                invoke(5, call, &[2, 4]),
            ],
            terminator: c::Terminator::Return(c::ValueId(5)),
        }],
    });

    // The wrapper is only an observable test entry and never an app export.
    let unit = c::CompilationUnit::validate_with_external_hosts(
        registry.program.functions,
        vec![c::Export {
            name: "checked_apply".into(),
            function: root,
        }],
        registry.profile,
        registry.program.records,
        registry.program.enums,
        registry.capabilities,
        abi.clone(),
    )
    .unwrap();
    let effects = abi
        .capabilities
        .iter()
        .map(|effect| effect.id)
        .collect::<Vec<_>>();
    let imports = registry
        .targets
        .imports
        .iter()
        .map(|binding| HostImport {
            capability: binding.capability,
            specifier: &binding.specifier,
            exported_name: &binding.exported_name,
        })
        .collect::<Vec<_>>();
    let owned = registry
        .targets
        .owned_imports
        .iter()
        .map(|binding| CheckedOwnedRecordImport {
            capability: binding.capability,
            specifier: &binding.specifier,
            exported_name: &binding.exported_name,
        })
        .collect::<Vec<_>>();
    let wire_imports = registry
        .targets
        .wire_imports
        .iter()
        .map(|binding| backend_js::CheckedWireImport {
            capability: binding.capability,
            specifier: &binding.specifier,
            exported_name: &binding.exported_name,
        })
        .collect::<Vec<_>>();
    let fields = registry
        .targets
        .wire_fields
        .iter()
        .map(|field| backend_js::WireFieldTarget {
            capability: field.capability,
            field: field.field,
        })
        .collect::<Vec<_>>();
    let generated = backend_js::lower_unit_with_external_targets(
        &unit,
        &imports,
        &owned,
        Some(backend_js::CheckedWireTargets {
            imports: &wire_imports,
            fields: &fields,
        }),
        CheckedExternalTargets {
            roots: &abi.roots,
            effects: &effects,
        },
    )
    .unwrap();
    let declarations = crate::declarations::emit(&unit).unwrap();
    if let Some(out) = std::env::var_os("AENEAS_LIVE_APPLY_OUT") {
        let out = std::path::PathBuf::from(out);
        std::fs::write(out.join("checked-apply.mjs"), generated.source()).unwrap();
        std::fs::write(out.join("checked-apply.d.mts"), declarations).unwrap();
    }
}
