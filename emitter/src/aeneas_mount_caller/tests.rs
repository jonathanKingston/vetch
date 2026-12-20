use super::*;

mod owned_model;
mod scoped_preflight;
use crate::{
    aeneas_core::{
        self,
        render_replay::{AppendRole, RenderReplay},
    },
    aeneas_drain,
};

use crate::sha256_hex;
use backend_js::{
    CheckedExternalTargets, CheckedOwnedRecordImport, CheckedWireImport, CheckedWireTargets,
    HostImport, WireFieldTarget,
};
use serde_json::{Value, json};
use std::{collections::BTreeMap, env, fs, path::PathBuf};

#[test]
#[ignore = "requires the pinned actual TodoMVC source, private IR and compiler-owned Lean replays"]
fn compose_actual_mount_caller() {
    let read = |name| fs::read(env::var(name).unwrap()).unwrap();
    let lean = read("AENEAS_MOUNT_LEAN");
    let lean_object = read("AENEAS_MOUNT_OBJECT");
    let llbc = read("AENEAS_MOUNT_LLBC");
    let bindings = read("AENEAS_MOUNT_BINDINGS");
    let source = aeneas_drain::SourceFiles {
        lean: &lean,
        lean_object: &lean_object,
        llbc: &llbc,
        bindings: &bindings,
    };
    let drain = read("AENEAS_MOUNT_DRAIN");
    let layout = read("AENEAS_MOUNT_LAYOUT");
    let live =
        serde_json::to_vec(&crate::aeneas_drain::verify_live_provenance(&drain, source).unwrap())
            .unwrap();
    let caller = read("AENEAS_MOUNT_CALLER");
    let storage = read("AENEAS_MOUNT_STORAGE");
    let listeners = read("AENEAS_MOUNT_LISTENERS");
    // These exact artifacts are outputs of the prerequisite independent Lean replays.
    let prepare_caller = |candidate: &[u8], source| {
        prepare(
            Replay {
                witness: candidate,
                trusted: &caller,
            },
            Replay {
                witness: &storage,
                trusted: &storage,
            },
            Replay {
                witness: &listeners,
                trusted: &listeners,
            },
            DrainArtifacts {
                witness: &drain,
                layout: &layout,
                live_provenance: &live,
                source,
            },
            FunctionalReplay {
                witness: &drain,
                layout: &layout,
            },
        )
    };
    let mut forged = caller.clone();
    forged.push(b' ');
    assert!(prepare_caller(&forged, source).is_err());
    let stale = aeneas_drain::SourceFiles {
        lean: b"stale",
        ..source
    };
    assert!(prepare_caller(&caller, stale).is_err());
    let owned = read("AENEAS_MOUNT_OWNED_WITNESS");
    let mut forged_owned = owned.clone();
    forged_owned.push(b' ');
    assert!(
        first_render::FirstRender::from_replay(&forged_owned, &owned, source, "TodoMvcModel.mount")
            .is_err()
    );
    assert!(
        first_render::FirstRender::from_replay(&owned, &owned, stale, "TodoMvcModel.mount")
            .is_err()
    );
    let owned =
        first_render::FirstRender::from_replay(&owned, &owned, source, "TodoMvcModel.mount")
            .unwrap();
    let caller = prepare_caller(&caller, source).unwrap();

    // Runtime diagnostic through the real private extractor output. The ordinary
    // source-profile/public entry point must continue to refuse this envelope.
    let private = read("AENEAS_MOUNT_PRIVATE_IR");
    assert_eq!(
        sha256_hex(&private),
        "96da17cbf960515cd0a7fb749264c1c62bcd27c4e7943ad399808921b4a59e8f"
    );
    let raw: Value = serde_json::from_slice(&private).unwrap();
    let mut doc = raw["private_aeneas_result"].clone();
    let roots = [
        &caller.plan.route,
        &caller.plan.install,
        &caller.plan.apply,
        &caller.plan.required,
        &caller.plan.focus,
    ]
    .into_iter()
    .cloned()
    .collect::<Vec<_>>();
    let source: crate::llbc::Source = serde_json::from_slice(&llbc).unwrap();
    assert!(crate::aeneas_core::source_profile(&private, None).is_err());
    // The private mount graph has no unmount; the drain binds this original
    // declaration separately and asks the same host linker to check it.
    let hosts = doc["hosts"].as_array_mut().unwrap();
    assert!(hosts.iter().all(|host| host["symbol"] != "dom_unlisten"));
    hosts.push(json!({
        "name": "TodoMvcModel.js_dom.dom_unlisten",
        "symbol": "dom_unlisten", "parameters": ["u32"], "result": "unit"
    }));
    let document = serde_json::to_vec(&doc).unwrap();
    assert_eq!(
        crate::aeneas_core::lower_hosted_program(&document, &roots, &source, &bindings).err(),
        Some("unsupported Aeneas result/effect node".into())
    );
    assert_eq!(
        aeneas_core::source_profile(
            &document,
            Some(&aeneas_core::SourceArtifacts {
                module_name: "TodoDomLinked".into(),
                llbc: String::from_utf8(llbc.clone()).unwrap(),
                lean_module: String::from_utf8(lean.clone()).unwrap(),
            })
        ),
        Ok(c::PointerWidth::Bits64),
    );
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
        original: &document,
        roots: &roots,
        roles: &roles,
    };
    let lower = |candidate: &[u8], roots: &[String], replay: &RenderReplay<'_>| {
        aeneas_core::lower_private_render_program(candidate, roots, &source, &bindings, replay)
    };
    let control = |candidate: &Value, expected| {
        let bytes = serde_json::to_vec(candidate).unwrap();
        // These deliberately forged documents are their own references only to
        // exercise structural refusals after the exact-byte check.
        let replay = RenderReplay {
            original: &bytes,
            ..replay
        };
        assert_eq!(
            lower(&bytes, &roots, &replay).err().as_deref(),
            Some(expected)
        );
    };
    let alter = |function: &str, tag: &str, change: fn(&mut [Value])| {
        let mut candidate = doc.clone();
        let function = candidate["functions"]
            .as_array_mut()
            .unwrap()
            .iter_mut()
            .find(|entry| entry["name"] == function)
            .unwrap();
        fn update(node: &mut Value, tag: &str, change: fn(&mut [Value])) -> bool {
            let Some(parts) = node.as_array_mut() else {
                return false;
            };
            if parts.first().and_then(Value::as_str) == Some(tag) {
                change(parts);
                return true;
            }
            parts.iter_mut().any(|part| update(part, tag, change))
        }
        assert!(update(&mut function["body"], tag, change));
        candidate
    };
    let owner = roles[1].owner;
    let wrong_role = alter(owner, "vector_append", |node| {
        node[1] = json!({"record": 2})
    });
    let changed_bytes = serde_json::to_vec(&wrong_role).unwrap();
    assert_eq!(
        lower(&changed_bytes, &roots, &replay).err().as_deref(),
        Some("functional render replay differs from its exact source IR bytes")
    );
    control(
        &wrong_role,
        "functional vector append differs from its nominal element role",
    );
    control(
        &alter(owner, "vector_append", |node| node[3] = json!(["local", 0])),
        "functional vector append element type mismatch",
    );
    let expected_operand =
        "functional append operand must be an already evaluated local or owned record projection";
    control(
        &alter(owner, "vector_append", |node| {
            node[2] = json!(["call", "TodoMvcModel.todo.task_copy", [["local", 0]]]);
        }),
        expected_operand,
    );
    control(
        &alter(owner, "vector_append", |node| {
            node[3][2][2] = json!(["call", "TodoMvcModel.todo.snapshot_version", []]);
        }),
        expected_operand,
    );
    control(
        &alter(roles[1].initializer, "call", |node| {
            node[2][2] = json!(["literal", u32::MAX])
        }),
        "functional render loop requires its original empty initializer and zero cursor",
    );
    let direct_roots = [owner.to_owned()];
    assert_eq!(
        lower(&document, &direct_roots, &replay).err().as_deref(),
        Some("functional render replay differs from its original helper roots")
    );
    let direct_replay = RenderReplay {
        roots: &direct_roots,
        ..replay
    };
    assert_eq!(
        lower(&document, &direct_roots, &direct_replay)
            .err()
            .as_deref(),
        Some("functional render append requires its private initializer role")
    );
    let product_ids = doc["records"]
        .as_array()
        .unwrap()
        .iter()
        .enumerate()
        .map(|(i, record)| {
            let name = record["name"].as_str().unwrap();
            // Exporter-generated private product layouts do not have nominal Rust
            // names and never occupy original App, Model or host record slots.
            let name = if name == format!("_product{i}") {
                format!("TodoMvcModel.PrivateProduct.{name}")
            } else {
                name.to_owned()
            };
            (name, c::RecordId(i))
        })
        .collect::<BTreeMap<_, _>>();
    let enum_ids = doc["enums"]
        .as_array()
        .unwrap()
        .iter()
        .enumerate()
        .map(|(i, layout)| (layout["name"].as_str().unwrap().to_owned(), c::EnumId(i)))
        .collect::<BTreeMap<_, _>>();
    let declarations = roots
        .iter()
        .enumerate()
        .map(|(i, name)| (name.clone(), c::FunctionId(i)))
        .collect::<BTreeMap<_, _>>();
    let registry = || {
        let aeneas_core::LinkedProgram {
            program,
            capabilities,
            targets,
            ..
        } = lower(&document, &roots, &replay).unwrap();
        Registry {
            program,
            capabilities,
            targets,
            declarations: declarations.clone(),
            profile: c::PointerWidth::Bits64,
            record_ids: &product_ids,
            enum_ids: &enum_ids,
        }
    };
    let selects = [
        SelectedExport {
            declaration: &caller.plan.mount,
            public_name: "mount",
        },
        SelectedExport {
            declaration: "TodoMvcModel.unmount",
            public_name: "unmount",
        },
    ];
    let mut mismatch = registry();
    mismatch
        .declarations
        .insert(caller.plan.route.clone(), c::FunctionId(1));
    assert!(caller.assemble(mismatch, &selects).is_err());
    let emit = || {
        let registry = registry();
        let roles = MountRoles::resolve(&caller.plan, &registry).unwrap();
        let storage = c::FunctionId(registry.program.functions.len());
        let (unit, targets) = caller.assemble(registry, &selects).unwrap();
        owned
            .check(&unit, unit.exports()[0].function, storage, &roles, None)
            .unwrap();
        owned_model::refuse_forged_ownership(&unit, unit.exports()[0].function, storage, &roles);
        emit_artifacts(&unit, targets)
    };
    let (javascript, declarations) = emit();
    let repeated = emit();
    assert_eq!(javascript, repeated.0);
    assert_eq!(declarations, repeated.1);
    let out = PathBuf::from(env::var("AENEAS_MOUNT_OUT").unwrap());
    fs::write(out.join("repeat.mjs"), repeated.0).unwrap();
    fs::write(out.join("repeat.d.mts"), repeated.1).unwrap();
    fs::write(out.join("todo-dom.mjs"), javascript).unwrap();
    fs::write(out.join("todo-dom.d.mts"), declarations).unwrap();
}

fn emit_artifacts(unit: &c::CompilationUnit, targets: HostTargets) -> (String, String) {
    let abi = targets.external.unwrap();
    let effects = abi
        .capabilities
        .iter()
        .map(|effect| effect.id)
        .collect::<Vec<_>>();
    let imports = targets
        .imports
        .iter()
        .map(|item| HostImport {
            capability: item.capability,
            specifier: &item.specifier,
            exported_name: &item.exported_name,
        })
        .collect::<Vec<_>>();
    let owned = targets
        .owned_imports
        .iter()
        .map(|item| CheckedOwnedRecordImport {
            capability: item.capability,
            specifier: &item.specifier,
            exported_name: &item.exported_name,
        })
        .collect::<Vec<_>>();
    let wire_imports = targets
        .wire_imports
        .iter()
        .map(|item| CheckedWireImport {
            capability: item.capability,
            specifier: &item.specifier,
            exported_name: &item.exported_name,
        })
        .collect::<Vec<_>>();
    let fields = targets
        .wire_fields
        .iter()
        .map(|item| WireFieldTarget {
            capability: item.capability,
            field: item.field,
        })
        .collect::<Vec<_>>();
    let generated = backend_js::lower_unit_with_external_targets(
        unit,
        &imports,
        &owned,
        Some(CheckedWireTargets {
            imports: &wire_imports,
            fields: &fields,
        }),
        CheckedExternalTargets {
            roots: &abi.roots,
            effects: &effects,
        },
    )
    .unwrap();
    let declarations = crate::declarations::emit(unit).unwrap();
    (generated.source().to_owned(), declarations)
}
