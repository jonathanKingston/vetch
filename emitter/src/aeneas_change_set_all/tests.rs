use super::*;
use crate::sha256_hex;
use crate::{aeneas_core, aeneas_drain::layout::Owned, aeneas_event_prefix, aeneas_set_all};
use serde_json::{Value, json};
use std::{collections::BTreeMap, env, fs, path::PathBuf};

#[test]
#[ignore = "requires the original TodoMVC extraction and independent Lean Change, dispatch and Set All replays"]
fn authentic_change_site_requires_live_apply_in_the_actual_owned_registry() {
    let read = |name| fs::read(env::var_os(name).unwrap()).unwrap();
    let linked = PathBuf::from(env::var_os("AENEAS_CHANGE_LINKED").unwrap());
    let lean = fs::read(linked.join("TodoDomLinked.lean")).unwrap();
    let object = fs::read(linked.join("TodoDomLinked.olean")).unwrap();
    let llbc = read("AENEAS_CHANGE_LLBC");
    let bindings = read("AENEAS_CHANGE_BINDINGS");
    let files = SourceFiles {
        lean: &lean,
        lean_object: &object,
        llbc: &llbc,
        bindings: &bindings,
    };
    let dispatch_bytes = read("AENEAS_CHANGE_DISPATCH_WITNESS");
    let dispatch = aeneas_event_prefix::prepare_dispatch(
        aeneas_event_prefix::DispatchArtifacts {
            witness: &dispatch_bytes,
            lean: files.lean,
            lean_object: files.lean_object,
            llbc: files.llbc,
        },
        aeneas_event_prefix::FunctionalReplay {
            witness: &dispatch_bytes,
        },
    )
    .unwrap();
    let set_all = read("AENEAS_CHANGE_SET_ALL_WITNESS");
    let mutation = aeneas_set_all::prepare_set_all(
        aeneas_set_all::SetAllArtifacts {
            witness: &set_all,
            source: aeneas_set_all::SourceFiles {
                lean: files.lean,
                lean_object: files.lean_object,
                llbc: files.llbc,
            },
        },
        aeneas_set_all::FunctionalReplay { witness: &set_all },
    )
    .unwrap();
    let witness = read("AENEAS_CHANGE_SITE_WITNESS");
    let change = prepare(
        Replay {
            witness: &witness,
            trusted: &witness,
        },
        &dispatch,
        &mutation,
        files,
    )
    .unwrap();
    assert_eq!(change.arm().tag, 1);
    assert_eq!(change.arm().constructor, "TodoMvcModel.Action.Change");
    assert_eq!(change.mutation().declaration(), "TodoMvcModel.todo.set_all");
    assert_eq!(change.rust_sites().2, 410);
    println!(
        "Original Change dispatch, capture and Set All statements {:?}",
        change.rust_sites()
    );

    let original: Value = serde_json::from_slice(&witness).unwrap();
    for (field, value) in [
        ("tag", json!(2)),
        ("selector", json!(b".toggle")),
        ("closest", json!("TodoMvcModel.js_dom.Element.closest")),
        ("checked", json!("TodoMvcModel.js_dom.dom_value")),
        ("mutation", json!("TodoMvcModel.todo.toggle")),
        ("apply", json!("TodoMvcModel.view.render")),
    ] {
        let mut candidate = original.clone();
        candidate["role"][field] = value;
        let candidate = serde_json::to_vec(&candidate).unwrap();
        for replay in [&witness, &candidate] {
            assert!(
                prepare(
                    Replay {
                        witness: &candidate,
                        trusted: replay
                    },
                    &dispatch,
                    &mutation,
                    files
                )
                .is_err(),
                "{field}"
            );
        }
    }
    let mut stale_bindings = bindings.clone();
    stale_bindings.push(b' ');
    assert!(matches!(
        prepare(Replay { witness: &witness, trusted: &witness }, &dispatch, &mutation,
            SourceFiles { bindings: &stale_bindings, ..files }),
        Err(error) if error == "Aeneas Change Set All source artifacts or bindings differ"
    ));

    // Use the original LLBC program's checked registration for the
    // two ordinary browser imports. The Aeneas preflight does not emit it.
    let manifest = serde_json::to_vec(&json!({
        "roots": ["mount", "on_event", "unmount"],
        "exports": [
            {"name": "mount", "function": 0}, {"name": "on_event", "function": 1},
            {"name": "unmount", "function": 2}
        ],
        "boundary": "checked_rust_scalars"
    }))
    .unwrap();
    let (browser, mut hosts) =
        crate::compilation::compile_hosted_llbc_external(&llbc, &manifest, &bindings).unwrap();
    let abi = hosts.external.clone().unwrap();
    change
        .closest
        .resolve(&hosts, browser.host_capabilities(), &abi)
        .unwrap();
    change
        .checked
        .resolve(&hosts, browser.host_capabilities(), &abi)
        .unwrap();
    let checked = hosts
        .imports
        .iter_mut()
        .find(|host| host.exported_name == "dom_checked")
        .unwrap();
    checked.exported_name = "dom_value".into();
    assert!(
        change
            .checked
            .resolve(&hosts, browser.host_capabilities(), &abi)
            .is_err()
    );

    // Use the same original owned App/Apply registry as the mount assembler.
    // Add the dispatch proof's own Event layout for the preflight.
    let private = read("AENEAS_CHANGE_OWNED_MOUNT_IR");
    assert_eq!(
        sha256_hex(&private),
        "96da17cbf960515cd0a7fb749264c1c62bcd27c4e7943ad399808921b4a59e8f"
    );
    let envelope: Value = serde_json::from_slice(&private).unwrap();
    let document = &envelope["private_aeneas_result"];
    let bytes = serde_json::to_vec(document).unwrap();
    let roots = [
        "TodoMvcModel.route",
        "TodoMvcModel.view.install",
        "TodoMvcModel.apply",
        "TodoMvcModel.view.required",
        "TodoMvcModel.js_dom.Element.focus",
    ]
    .map(str::to_owned);
    let source: l::Source = serde_json::from_slice(&llbc).unwrap();
    let roles = [
        aeneas_core::render_replay::AppendRole {
            initializer: "TodoMvcModel.todo.view",
            owner: "TodoMvcModel.todo.view_loop",
            element: "TodoMvcModel.todo.Task",
            arity: 4,
        },
        aeneas_core::render_replay::AppendRole {
            initializer: "TodoMvcModel.todo.snapshot",
            owner: "TodoMvcModel.todo.snapshot_loop",
            element: "TodoMvcModel.todo.SavedTask",
            arity: 3,
        },
    ];
    let aeneas_core::LinkedProgram {
        mut program,
        capabilities,
        targets,
        ..
    } = aeneas_core::lower_private_render_program(
        &bytes,
        &roots,
        &source,
        &bindings,
        &aeneas_core::render_replay::RenderReplay {
            original: &bytes,
            roots: &roots,
            roles: &roles,
        },
    )
    .unwrap();
    let record_ids: BTreeMap<_, _> = document["records"]
        .as_array()
        .unwrap()
        .iter()
        .enumerate()
        .map(|(index, record)| {
            (
                record["name"].as_str().unwrap().to_owned(),
                c::RecordId(index),
            )
        })
        .collect();
    let enum_ids: BTreeMap<_, _> = document["enums"]
        .as_array()
        .unwrap()
        .iter()
        .enumerate()
        .map(|(index, info)| (info["name"].as_str().unwrap().to_owned(), c::EnumId(index)))
        .collect();
    let dispatch_roles: Value = serde_json::from_slice(&dispatch_bytes).unwrap();
    let event =
        Owned::new(&serde_json::from_value(dispatch_roles["event"].clone()).unwrap()).unwrap();
    let mut record_ids = record_ids;
    assert!(
        record_ids
            .insert(
                "TodoMvcModel.js_dom.Event".into(),
                c::RecordId(program.records.len())
            )
            .is_none()
    );
    program.records.extend(event.records);

    let declarations = roots
        .iter()
        .enumerate()
        .map(|(i, name)| (name.clone(), c::FunctionId(i)))
        .collect();
    let mut registry = Registry {
        program,
        profile: c::PointerWidth::Bits64,
        declarations,
        record_ids: &record_ids,
        enum_ids: &enum_ids,
        capabilities,
        targets,
    };
    let app = record_ids["TodoMvcModel.App"];
    let apply = registry.declarations["TodoMvcModel.apply"];
    assert_eq!(
        registry.program.functions[apply.0].parameters,
        [c::Type::Record(app), c::Type::Bool]
    );
    assert_eq!(change.check_registry(&registry).unwrap_err(), LIVE_APPLY);
    let function_count = registry.program.functions.len();
    let capabilities = registry.capabilities.len();
    assert_eq!(
        dispatch.append_to(&mut registry, &[]).unwrap_err(),
        "Aeneas dispatch requires every independently checked live arm"
    );
    assert!(!registry.declarations.contains_key(dispatch.declaration()));
    assert_eq!(registry.program.functions.len(), function_count);
    assert_eq!(registry.capabilities.len(), capabilities);
}
