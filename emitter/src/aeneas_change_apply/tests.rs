use super::*;
use crate::{aeneas_change_set_all, aeneas_event_prefix, aeneas_set_all, compilation};
use backend_js::{
    CheckedExternalTargets, CheckedOwnedRecordImport, CheckedWireImport, CheckedWireTargets,
    HostImport, WireFieldTarget,
};
use serde_json::{Value, json};
use std::{env, fs, path::PathBuf};

fn emit(unit: &c::CompilationUnit, targets: &HostTargets) -> String {
    let imports: Vec<_> = targets
        .imports
        .iter()
        .map(|binding| HostImport {
            capability: binding.capability,
            specifier: &binding.specifier,
            exported_name: &binding.exported_name,
        })
        .collect();
    let owned: Vec<_> = targets
        .owned_imports
        .iter()
        .map(|binding| CheckedOwnedRecordImport {
            capability: binding.capability,
            specifier: &binding.specifier,
            exported_name: &binding.exported_name,
        })
        .collect();
    let wire: Vec<_> = targets
        .wire_imports
        .iter()
        .map(|binding| CheckedWireImport {
            capability: binding.capability,
            specifier: &binding.specifier,
            exported_name: &binding.exported_name,
        })
        .collect();
    let fields: Vec<_> = targets
        .wire_fields
        .iter()
        .map(|binding| WireFieldTarget {
            capability: binding.capability,
            field: binding.field,
        })
        .collect();
    let abi = targets.external.as_ref().unwrap();
    let effects: Vec<_> = abi.capabilities.iter().map(|entry| entry.id).collect();
    backend_js::lower_unit_with_external_targets(
        unit,
        &imports,
        &owned,
        Some(CheckedWireTargets {
            imports: &wire,
            fields: &fields,
        }),
        CheckedExternalTargets {
            roots: &abi.roots,
            effects: &effects,
        },
    )
    .unwrap()
    .source()
    .into()
}

fn input(name: &str) -> Vec<u8> {
    fs::read(env::var_os(name).unwrap()).unwrap()
}

fn with_change(run: impl FnOnce(&CheckedChangeSetAll<'_>, SourceFiles<'_>)) {
    let linked = PathBuf::from(env::var_os("AENEAS_CHANGE_LINKED").unwrap());
    let lean = fs::read(linked.join("TodoDomLinked.lean")).unwrap();
    let object = fs::read(linked.join("TodoDomLinked.olean")).unwrap();
    let llbc = input("AENEAS_CHANGE_LLBC");
    let bindings = input("AENEAS_CHANGE_BINDINGS");
    let files = SourceFiles {
        lean: &lean,
        lean_object: &object,
        llbc: &llbc,
        bindings: &bindings,
    };
    let dispatch_bytes = input("AENEAS_CHANGE_DISPATCH_WITNESS");
    let dispatch = aeneas_event_prefix::prepare_dispatch(
        aeneas_event_prefix::DispatchArtifacts {
            witness: &dispatch_bytes,
            lean: &lean,
            lean_object: &object,
            llbc: &llbc,
        },
        aeneas_event_prefix::FunctionalReplay {
            witness: &dispatch_bytes,
        },
    )
    .unwrap();
    let set_all_bytes = input("AENEAS_CHANGE_SET_ALL_WITNESS");
    let mutation = aeneas_set_all::prepare_set_all(
        aeneas_set_all::SetAllArtifacts {
            witness: &set_all_bytes,
            source: aeneas_set_all::SourceFiles {
                lean: &lean,
                lean_object: &object,
                llbc: &llbc,
            },
        },
        aeneas_set_all::FunctionalReplay {
            witness: &set_all_bytes,
        },
    )
    .unwrap();
    let change_bytes = input("AENEAS_CHANGE_SITE_WITNESS");
    let change = aeneas_change_set_all::prepare(
        Replay {
            witness: &change_bytes,
            trusted: &change_bytes,
        },
        &dispatch,
        &mutation,
        files,
    )
    .unwrap();
    run(&change, files);
}

#[test]
#[ignore = "requires exact unchanged TodoMVC and independent dispatch, Change, Set All and Apply proofs"]
fn binds_change_to_the_existing_readonly_apply_without_changing_browser_bytes() {
    with_change(check_frozen_apply);
}

fn check_frozen_apply(change: &CheckedChangeSetAll<'_>, files: SourceFiles<'_>) {
    let llbc = files.llbc;
    let bindings = files.bindings;
    let witness = input("AENEAS_CHANGE_APPLY_WITNESS");
    let replay = |candidate| Replay {
        witness: candidate,
        trusted: &witness,
    };
    let checked = bind(replay(&witness), change, files).unwrap();
    let abi = checked.targets().external.as_ref().unwrap();
    crate::llbc_unit::aeneas_change_apply::refuse_confused_apply(
        checked.unit(),
        checked.apply(),
        abi,
    );
    let original: Value = serde_json::from_slice(&witness).unwrap();
    for (field, value) in [
        ("apply", json!("TodoMvcModel.view.render")),
        ("modelField", json!(1)),
        ("editingField", json!(0)),
        ("snapshot", json!("TodoMvcModel.todo.view")),
        ("write", json!("TodoMvcModel.dom_read_json")),
        ("render", json!("TodoMvcModel.apply")),
        ("key", json!("todos-rust-aeneas")),
    ] {
        let mut candidate = original.clone();
        candidate["role"][field] = value;
        let candidate = serde_json::to_vec(&candidate).unwrap();
        // Also exercise the independent source check after exact byte replay.
        let forged = Replay {
            witness: &candidate,
            trusted: &candidate,
        };
        assert!(bind(forged, change, files).is_err(), "{field}");
    }

    let manifest = br#"{"roots":["mount","on_event","unmount"],"exports":[{"name":"mount","function":0},{"name":"on_event","function":1},{"name":"unmount","function":2}],"boundary":"checked_rust_scalars"}"#;
    let (baseline, baseline_targets) =
        compilation::compile_hosted_llbc_external(llbc, manifest, bindings).unwrap();
    let js = emit(checked.unit(), checked.targets());
    assert_eq!(js.as_bytes(), emit(&baseline, &baseline_targets).as_bytes());
    let declarations = crate::declarations::emit(checked.unit()).unwrap();
    assert_eq!(
        declarations.as_bytes(),
        crate::declarations::emit(&baseline).unwrap().as_bytes()
    );
    let output = PathBuf::from(env::var_os("AENEAS_CHANGE_APPLY_OUTPUT").unwrap());
    fs::write(output.join("todo-dom.mjs"), js).unwrap();
    fs::write(output.join("todo-dom.d.mts"), declarations).unwrap();
    println!(
        "Original Change reaches private live Apply Core function {}",
        checked.apply().0
    );
}

fn with_mounted_registry(
    files: SourceFiles<'_>,
    extra_roots: &[&str],
    run: impl FnOnce(Registry<'_>),
) {
    use crate::aeneas_core::{
        self,
        render_replay::{AppendRole, RenderReplay},
    };
    use crate::sha256_hex;
    use std::collections::BTreeMap;
    let raw = input("AENEAS_CHANGE_OWNED_MOUNT_IR");
    if env::var_os("AENEAS_MOUNT_CHECKED_WHOLE_IR").is_some() {
        // Clean CI replays the original certificate with the actual source
        // target header. Read its independently checked copy before lowering.
        assert_eq!(raw, input("AENEAS_MOUNT_CHECKED_WHOLE_IR"));
    } else {
        assert_eq!(
            sha256_hex(&raw),
            "96da17cbf960515cd0a7fb749264c1c62bcd27c4e7943ad399808921b4a59e8f"
        );
    }
    let package: Value = serde_json::from_slice(&raw).unwrap();
    let document = &package["private_aeneas_result"];
    let bytes = serde_json::to_vec(document).unwrap();
    let roots = std::iter::once("TodoMvcModel.apply")
        .chain(extra_roots.iter().copied())
        .map(str::to_owned)
        .collect::<Vec<_>>();
    let roles = [
        AppendRole {
            initializer: "TodoMvcModel.todo.view",
            owner: "TodoMvcModel.todo.view_loop",
            element: "TodoMvcModel.todo.Task",
            arity: 4,
        },
        AppendRole {
            initializer: "TodoMvcModel.todo.snapshot",
            owner: "TodoMvcModel.todo.snapshot_loop",
            element: "TodoMvcModel.todo.SavedTask",
            arity: 3,
        },
    ];
    let replay = RenderReplay {
        original: &bytes,
        roots: &roots,
        roles: &roles,
    };
    let original: l::Source = serde_json::from_slice(files.llbc).unwrap();
    let aeneas_core::LinkedProgram {
        mut program,
        capabilities,
        targets,
        declarations,
    } = aeneas_core::lower_private_render_program(
        &bytes,
        &roots,
        &original,
        files.bindings,
        &replay,
    )
    .unwrap();
    let mut record_ids = document["records"]
        .as_array()
        .unwrap()
        .iter()
        .enumerate()
        .map(|(i, entry)| (entry["name"].as_str().unwrap().to_owned(), c::RecordId(i)))
        .collect::<BTreeMap<_, _>>();
    let enum_ids = document["enums"]
        .as_array()
        .unwrap()
        .iter()
        .enumerate()
        .map(|(i, entry)| (entry["name"].as_str().unwrap().to_owned(), c::EnumId(i)))
        .collect::<BTreeMap<_, _>>();
    let event_source = input("AENEAS_CHANGE_EVENT_HOST_IR");
    if env::var_os("AENEAS_CHANGE_EVENT_HOST_TRUSTED").is_some() {
        assert!(
            event_source == input("AENEAS_CHANGE_EVENT_HOST_TRUSTED"),
            "Event host document differs from the independent Lean replay"
        );
    } else {
        assert_eq!(
            sha256_hex(&event_source),
            "5cbb312f9e1810444a1997b94898fa3dfeb13a32919177892325ff26350d196c"
        );
    }
    let event_name = "TodoMvcModel.js_dom.Event";
    let (events, _, _) = aeneas_core::lower_hosted_program(
        &event_source,
        &[format!("{event_name}.from_host")],
        &original,
        files.bindings,
    )
    .unwrap();
    let [event] = events.records.as_slice() else {
        panic!("original Event layout")
    };
    let event_id = c::RecordId(program.records.len());
    assert!(record_ids.insert(event_name.to_owned(), event_id).is_none());
    program.records.push(event.clone());
    run(Registry {
        program,
        capabilities,
        targets,
        declarations,
        profile: c::PointerWidth::Bits64,
        record_ids: &record_ids,
        enum_ids: &enum_ids,
    });
}

fn with_mounted_change(
    extra_roots: &[&str],
    run: impl FnOnce(&CheckedChangeSetAll<'_>, SourceFiles<'_>, Registry<'_>),
) {
    with_change(|change, files| {
        with_mounted_registry(files, extra_roots, |registry| run(change, files, registry))
    });
}

fn with_live_change(
    extra_roots: &[&str],
    run: impl FnOnce(
        &CheckedChangeSetAll<'_>,
        SourceFiles<'_>,
        Registry<'_>,
        RegistryApply,
        LinkedChange<'_>,
    ),
) {
    with_mounted_change(extra_roots, |change, files, mut registry| {
        let change_role = input("AENEAS_CHANGE_APPLY_WITNESS");
        let apply_role = input("AENEAS_LIVE_APPLY_WITNESS");
        let apply = append_registry(
            Replay {
                witness: &change_role,
                trusted: &change_role,
            },
            Replay {
                witness: &apply_role,
                trusted: &apply_role,
            },
            change,
            files,
            &mut registry,
        )
        .unwrap();
        let changes = input("AENEAS_CHANGE_HELPERS_IR");
        let trusted = input("AENEAS_CHANGE_HELPERS_TRUSTED");
        let linked = apply
            .append_change(
                change,
                Replay {
                    witness: &changes,
                    trusted: &trusted,
                },
                files,
                &mut registry,
            )
            .unwrap();
        run(change, files, registry, apply, linked);
    });
}

#[test]
#[ignore = "requires the pinned Aeneas mount, dispatch, Change and two Apply witnesses"]
fn original_change_uses_the_private_live_apply_in_the_owned_mount_registry() {
    with_mounted_change(&[], |change, files, mut registry| {
        let change_replay = input("AENEAS_CHANGE_APPLY_WITNESS");
        let live_replay = input("AENEAS_LIVE_APPLY_WITNESS");
        let trusted_change = Replay {
            witness: &change_replay,
            trusted: &change_replay,
        };
        let trusted_live = Replay {
            witness: &live_replay,
            trusted: &live_replay,
        };
        let owned = registry.declarations["TodoMvcModel.apply"];
        let owned_body = format!("{:?}", registry.program.functions[owned.0]);
        let before = registry.program.functions.len();
        let declarations_before = registry.declarations.clone();
        for field in ["apply", "snapshot", "render", "app", "write", "key"] {
            let mut forged: Value = serde_json::from_slice(&live_replay).unwrap();
            forged[field] = json!("TodoMvcModel.route");
            let forged = serde_json::to_vec(&forged).unwrap();
            assert!(
                append_registry(
                    trusted_change,
                    Replay {
                        witness: &forged,
                        trusted: &forged
                    },
                    change,
                    files,
                    &mut registry
                )
                .is_err(),
                "{field}"
            );
        }
        let mut stale = files;
        stale.lean_object = b"stale Lean object";
        assert!(
            append_registry(trusted_change, trusted_live, change, stale, &mut registry).is_err()
        );
        let write = registry
            .targets
            .owned_imports
            .iter_mut()
            .find(|host| host.exported_name == "dom_write_json")
            .unwrap();
        write.exported_name = "wrong_write".into();
        let capabilities_before = registry.capabilities.len();
        assert!(
            append_registry(trusted_change, trusted_live, change, files, &mut registry).is_err()
        );
        assert_eq!(registry.program.functions.len(), before);
        assert_eq!(registry.capabilities.len(), capabilities_before);
        assert!(registry.targets.external.is_none());
        registry
            .targets
            .owned_imports
            .iter_mut()
            .find(|host| host.exported_name == "wrong_write")
            .unwrap()
            .exported_name = "dom_write_json".into();
        let bound =
            append_registry(trusted_change, trusted_live, change, files, &mut registry).unwrap();
        assert_eq!(registry.declarations, declarations_before);
        assert_eq!(
            format!("{:?}", registry.program.functions[owned.0]),
            owned_body
        );
        assert_eq!(
            bound.resolve_change_target(change, &registry).unwrap_err(),
            "dom_closest: Aeneas live host is missing from the checked import registry"
        );
        assert!(change.check_registry(&registry).is_err());
        let original = registry.program.functions[bound.function.0].clone();
        registry.program.functions[bound.function.0].blocks[2]
            .instructions
            .swap(0, 1);
        assert!(
            bound
                .resolve_change_target(change, &registry)
                .unwrap_err()
                .contains("private live Apply schedule")
        );
        registry.program.functions[bound.function.0] = original;
        let mut swapped = RegistryApply {
            save: bound.render,
            render: bound.save,
            artifacts: bound.artifacts.clone(),
            ..bound
        };
        assert_eq!(
            swapped
                .resolve_change_target(change, &registry)
                .unwrap_err(),
            SOURCE
        );
        swapped.save = bound.save;
        swapped.render = bound.render;
        swapped.source_sites.0 += 1;
        assert_eq!(
            swapped
                .resolve_change_target(change, &registry)
                .unwrap_err(),
            SOURCE
        );
        swapped.source_sites = bound.source_sites;
        let mut stale_artifacts: Value = serde_json::from_slice(&live_replay).unwrap();
        stale_artifacts["artifacts"]["leanObject"]["bytes"] = json!(0);
        swapped.artifacts = serde_json::from_value(stale_artifacts["artifacts"].clone()).unwrap();
        assert_eq!(
            swapped
                .resolve_change_target(change, &registry)
                .unwrap_err(),
            SOURCE
        );
        let helper_bytes = input("AENEAS_CHANGE_HELPERS_IR");
        let helper_trusted = input("AENEAS_CHANGE_HELPERS_TRUSTED");
        let helper: Value = serde_json::from_slice(&helper_bytes).unwrap();
        let previous: Value = serde_json::from_slice(&input("AENEAS_CHANGE_CLOSEST_IR")).unwrap();
        let document = &helper["private_aeneas_result"];
        for field in ["source_target", "records"] {
            assert_eq!(document[field], previous[field]);
        }
        for field in ["functions", "hosts"] {
            for item in previous[field].as_array().unwrap() {
                assert!(
                    document[field].as_array().unwrap().contains(item),
                    "retained {field}"
                );
            }
        }
        let replay = Replay {
            witness: &helper_bytes,
            trusted: &helper_trusted,
        };
        let before_helpers = registry.program.functions.len();
        let imports = registry.targets.imports.len();
        let caps = registry.capabilities.len();
        let closest = document["hosts"]
            .as_array()
            .unwrap()
            .iter()
            .position(|host| host["symbol"] == "dom_closest")
            .unwrap();
        for (key, value) in [
            ("name", json!("TodoMvcModel.forged.js_dom.dom_closest")),
            ("result", json!("bool")),
        ] {
            let mut forged = helper.clone();
            forged["private_aeneas_result"]["hosts"][closest][key] = value;
            let forged = serde_json::to_vec(&forged).unwrap();
            for trusted in [helper_trusted.as_slice(), forged.as_slice()] {
                assert!(
                    bound
                        .append_change(
                            change,
                            Replay {
                                witness: &forged,
                                trusted
                            },
                            files,
                            &mut registry
                        )
                        .is_err()
                );
            }
        }
        let mut duplicate = helper.clone();
        duplicate["private_aeneas_result"]["hosts"]
            .as_array_mut()
            .unwrap()
            .push(document["hosts"][closest].clone());
        let duplicate = serde_json::to_vec(&duplicate).unwrap();
        assert!(
            bound
                .append_change(
                    change,
                    Replay {
                        witness: &duplicate,
                        trusted: &duplicate
                    },
                    files,
                    &mut registry
                )
                .is_err()
        );
        let mut forged = helper.clone();
        forged["private_aeneas_result"]["functions"]
            .as_array_mut()
            .unwrap()
            .swap(0, 1);
        let forged = serde_json::to_vec(&forged).unwrap();
        assert!(
            bound
                .append_change(
                    change,
                    Replay {
                        witness: &forged,
                        trusted: &forged
                    },
                    files,
                    &mut registry
                )
                .is_err()
        );
        let mut stale_files = files;
        stale_files.bindings = b"{}";
        assert!(
            bound
                .append_change(change, replay, stale_files, &mut registry)
                .is_err()
        );

        let suspect = c::HostCapabilityId(caps);
        registry.capabilities.push(c::HostCapability {
            name: "dom_closest".into(),
            parameters: vec![crate::external_core::U32, c::Type::Str],
            result: crate::external_core::U32,
        });
        registry.targets.imports.push(compilation::HostMapping {
            capability: suspect,
            specifier: "./stale-dom.mjs".into(),
            exported_name: "dom_closest".into(),
        });
        assert!(
            bound
                .append_change(change, replay, files, &mut registry)
                .is_err()
        );
        registry.targets.imports.last_mut().unwrap().specifier = "./dom-checked.mjs".into();
        registry.capabilities[suspect.0].result = c::Type::Bool;
        assert!(
            bound
                .append_change(change, replay, files, &mut registry)
                .is_err()
        );
        registry.capabilities[suspect.0].result = crate::external_core::U32;
        registry.targets.imports.push(compilation::HostMapping {
            capability: suspect,
            specifier: "./dom-checked.mjs".into(),
            exported_name: "dom_closest".into(),
        });
        assert!(
            bound
                .append_change(change, replay, files, &mut registry)
                .is_err()
        );
        registry.capabilities.truncate(caps);
        registry.targets.imports.truncate(imports);
        assert_eq!(registry.program.functions.len(), before_helpers);
        let linked = bound
            .append_change(change, replay, files, &mut registry)
            .unwrap();
        assert_eq!(registry.declarations["TodoMvcModel.apply"], owned);
        let arm = &registry.program.functions[linked.arm.function.0];
        let [selector, call] = arm.blocks[0].instructions.as_slice() else {
            panic!("original Change entry")
        };
        assert!(
            matches!(&selector.operation, c::Operation::Literal(c::Value::Str(s)) if s.as_ref() == ".toggle-all")
        );
        let c::Operation::Call {
            function: closest_id,
            ..
        } = call.operation
        else {
            panic!("original closest caller")
        };
        let host = registry
            .targets
            .imports
            .iter()
            .find(|host| host.exported_name == "dom_closest")
            .unwrap()
            .capability;
        assert!(registry.program.functions[closest_id.0].blocks.iter().flat_map(|block| &block.instructions)
        .any(|instruction| matches!(instruction.operation, c::Operation::HostCall { capability, .. } if capability == host)));
        println!(
            "Mount Apply {}, borrowed Apply {}, save {}, renderer {}, Change {}, closest {}, dom_closest import {}",
            owned.0,
            bound.function.0,
            bound.save.0,
            bound.render.0,
            linked.arm.function.0,
            closest_id.0,
            host.0
        );
        let next = change
            .checked_dispatch()
            .append_to(
                &mut registry,
                &[crate::aeneas_event_prefix::BoundArm {
                    source: linked.arm.source,
                    function: linked.arm.function,
                }],
            )
            .unwrap_err();
        assert_eq!(
            next,
            "Aeneas dispatch requires every independently checked live arm"
        );
        println!("Public on_event refused: {next}");
        if let Some(output) = env::var_os("AENEAS_CHANGE_REGISTRY_OUTPUT") {
            emit_arm_probes(
                registry,
                &[("checked_change", linked.arm.function)],
                linked.event_constructor,
                bound.layout.app,
                "checked-change",
                PathBuf::from(output),
            );
        }
    });
}

fn emit_arm_probes(
    mut registry: Registry<'_>,
    arms: &[(&str, c::FunctionId)],
    event_constructor: c::FunctionId,
    app: c::RecordId,
    artifact: &str,
    output: PathBuf,
) {
    use crate::external_core::{U32, call};
    let rw = c::Type::External(c::ExternalType::Record {
        record: app,
        access: c::RecordAccess::ReadWrite,
    });
    let abi = registry.targets.external.as_mut().unwrap();
    let exports = arms
        .iter()
        .map(|&(name, arm)| {
            let root = c::FunctionId(registry.program.functions.len());
            abi.roots.push(root);
            registry.program.functions.push(c::Function {
                parameters: vec![rw, U32],
                result: c::Type::Unit,
                blocks: vec![c::Block {
                    parameters: vec![(c::ValueId(0), rw), (c::ValueId(1), U32)],
                    instructions: vec![call(2, event_constructor, &[1]), call(3, arm, &[0, 2])],
                    terminator: c::Terminator::Return(c::ValueId(3)),
                }],
            });
            c::Export {
                name: name.into(),
                function: root,
            }
        })
        .collect();
    let unit = c::CompilationUnit::validate_with_external_hosts(
        registry.program.functions,
        exports,
        registry.profile,
        registry.program.records,
        registry.program.enums,
        registry.capabilities,
        abi.clone(),
    )
    .unwrap();
    let js = emit(&unit, &registry.targets);
    let declarations = crate::declarations::emit(&unit).unwrap();
    assert_eq!(js, emit(&unit, &registry.targets));
    fs::write(output.join(format!("{artifact}.mjs")), js).unwrap();
    fs::write(output.join(format!("{artifact}.d.mts")), declarations).unwrap();
}

#[path = "submit_tests.rs"]
mod submit;

#[path = "combined_tests.rs"]
mod combined;
pub(crate) use combined::with_event_replays;
