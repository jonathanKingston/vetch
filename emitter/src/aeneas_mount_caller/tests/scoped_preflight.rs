use super::*;

#[test]
#[ignore = "requires independently checked whole-mount and storage replays"]
fn original_scoped_mount_preflight() {
    check_scope(Assembly::Preflight);
}

#[test]
#[ignore = "requires the pinned source, storage and complete original mount closure replays"]
fn original_scoped_mount_assembles() {
    check_scope(Assembly::Mount);
}

#[test]
#[ignore = "requires the pinned complete original mount and all seven event checks"]
fn unchanged_aeneas_application_assembles_all_three_exports() {
    check_scope(Assembly::Application);
}

enum Assembly {
    Preflight,
    Mount,
    Application,
}

fn check_scope(assembly: Assembly) {
    let read = |name| fs::read(env::var(name).unwrap()).unwrap();
    let source_folder = PathBuf::from(env::var_os("AENEAS_MOUNT_STORAGE_CERTIFICATE_DIR").unwrap());
    let evidence = |name: &str| fs::read(source_folder.join(name)).unwrap();
    let lean = read("AENEAS_MOUNT_LEAN");
    let lean_object = read("AENEAS_MOUNT_OBJECT");
    let llbc = read("AENEAS_MOUNT_LLBC");
    let bindings = read("AENEAS_MOUNT_BINDINGS");
    let rust = read("AENEAS_MOUNT_RUST");
    let source = aeneas_drain::SourceFiles {
        lean: &lean,
        lean_object: &lean_object,
        llbc: &llbc,
        bindings: &bindings,
    };
    // The whole bytes are read from the separate kernel stage. Storage
    // evidence comes from the successful scoped compiler-owned replay.
    let document = read("AENEAS_MOUNT_PRIVATE_IR");
    let exact = read("AENEAS_MOUNT_CHECKED_WHOLE_IR");
    let cert = evidence("mount-restore-certificate.json");
    let storage = evidence("restore-witness.json");
    let first_render = read("AENEAS_MOUNT_OWNED_WITNESS");
    let checked_host = evidence("dom-checked.mjs");
    let provenance = read("AENEAS_MOUNT_SOURCE_PROVENANCE");
    let proof = evidence("AeneasTodoRestoreObservations.lean");
    let object = evidence("AeneasTodoRestoreObservations.olean");
    let locations = evidence("source-effect-locations.json");
    let prefixes = evidence("live-observations.json");
    let cleanup = evidence("restore-cleanup.stdout");
    let oxc = evidence("oxc-runtime.stdout");
    let storage_js = evidence("restore-prefix.mjs");
    let storage_dts = evidence("restore-prefix.d.mts");
    fn trusted(bytes: &[u8]) -> Replay<'_> {
        Replay {
            witness: bytes,
            trusted: bytes,
        }
    }
    let scope = scoped::Scope {
        document: Replay {
            witness: &document,
            trusted: &exact,
        },
        storage_certificate: trusted(&cert),
        first_render: trusted(&first_render),
        rust: &rust,
        checked_host: &checked_host,
        source_provenance: &provenance,
        stable_proof: &proof,
        stable_object: &object,
        effect_locations: &locations,
        executed_prefixes: &prefixes,
        cleanup_check: &cleanup,
        oxc_check: &oxc,
        storage_javascript: &storage_js,
        storage_declarations: &storage_dts,
    };
    let drain = read("AENEAS_MOUNT_DRAIN");
    let layout = read("AENEAS_MOUNT_LAYOUT");
    let caller = read("AENEAS_MOUNT_CALLER");
    let listeners = read("AENEAS_MOUNT_LISTENERS");
    let live =
        serde_json::to_vec(&aeneas_drain::verify_live_provenance(&drain, source).unwrap()).unwrap();
    let prepare = |scope| {
        scoped::prepare(
            scope,
            trusted(&caller),
            trusted(&storage),
            trusted(&listeners),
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
    let checked = prepare(scope).unwrap();
    assert_eq!(checked.root(), "TodoMvcModel.mount");
    let refusal = checked.preflight_helpers().unwrap_err();
    assert_eq!(refusal, "unsupported Aeneas result/effect node");

    let mut forged = document.clone();
    forged.push(b' ');
    assert_eq!(
        prepare(scoped::Scope {
            document: Replay {
                witness: &forged,
                trusted: &exact
            },
            ..scope
        })
        .err()
        .unwrap(),
        "scoped mount requires the exact kernel-replayed document"
    );
    assert_eq!(
        prepare(scoped::Scope {
            document: trusted(&forged),
            ..scope
        })
        .err()
        .unwrap(),
        "scoped mount sources, host or whole document differ from replay"
    );
    let mut moved: Value = serde_json::from_slice(&prefixes).unwrap();
    let failure = moved["hostFailures"]
        .as_array_mut()
        .unwrap()
        .iter_mut()
        .find(|trace| trace["stop"]["phase"] == "lookup_length")
        .unwrap();
    failure["stop"]["llbcSite"] = json!(3262);
    failure["observations"]
        .as_array_mut()
        .unwrap()
        .last_mut()
        .unwrap()["llbcSite"] = json!(3262);
    let moved = serde_json::to_vec(&moved).unwrap();
    assert_eq!(
        prepare(scoped::Scope {
            executed_prefixes: &moved,
            ..scope
        })
        .err()
        .unwrap(),
        "scoped mount live effects or emitted storage bytes differ from replay"
    );
    let mut wrong_role: Value = serde_json::from_slice(&cert).unwrap();
    wrong_role["stableSource"]["theorem"] = json!("AeneasTodoRestoreObservations.live_lookup");
    let wrong_role = serde_json::to_vec(&wrong_role).unwrap();
    // Exercise role validation after byte comparison. These forged bytes are
    // used as their own references only in the negative test.
    assert_eq!(
        prepare(scoped::Scope {
            storage_certificate: trusted(&wrong_role),
            ..scope
        })
        .err()
        .unwrap(),
        "scoped mount stable source role or evidence differs from replay"
    );
    assert_eq!(
        prepare(scoped::Scope {
            first_render: Replay {
                witness: b"{}",
                trusted: &first_render
            },
            ..scope
        })
        .err()
        .unwrap(),
        "first render requires its exact source witness bytes"
    );
    let out = PathBuf::from(env::var_os("AENEAS_MOUNT_OUT").unwrap());
    match assembly {
        Assembly::Preflight => {}
        Assembly::Mount => checked_assembly(&checked, &out),
        Assembly::Application => checked_application(&checked, &out),
    }
    fs::write(
        out.join("scoped-preflight.json"),
        serde_json::to_vec_pretty(&json!({
            "mount": checked.root(),
            "wholeDocumentSha256": sha256_hex(&exact),
            "storageCertificateSha256": sha256_hex(&cert),
            "ownedFirstRenderSha256": sha256_hex(&first_render),
            "ordinaryHelperLoweringRefused": refusal,
        }))
        .unwrap(),
    )
    .unwrap();
}

fn checked_assembly(checked: &scoped::CheckedScope<'_>, out: &std::path::Path) {
    let (report, checked_report) = read_closure();
    let proof = Replay {
        witness: &report,
        trusted: &checked_report,
    };
    let selected = [
        SelectedExport {
            declaration: checked.root(),
            public_name: "mount",
        },
        SelectedExport {
            declaration: "TodoMvcModel.unmount",
            public_name: "unmount",
        },
    ];
    let mut wrong: Value = serde_json::from_slice(&report).unwrap();
    wrong["functions"].as_array_mut().unwrap().pop();
    let wrong = serde_json::to_vec(&wrong).unwrap();
    assert_eq!(
        checked
            .assemble(
                Replay {
                    witness: &wrong,
                    ..proof
                },
                &selected
            )
            .err()
            .unwrap(),
        "scoped mount requires independently replayed source and byte claims",
    );
    assert_eq!(
        checked
            .assemble(
                Replay {
                    witness: &wrong,
                    trusted: &wrong
                },
                &selected
            )
            .err()
            .unwrap(),
        "scoped mount proof coverage differs from its original closure",
    );
    assert_eq!(
        checked
            .assemble(
                proof,
                &[
                    SelectedExport {
                        declaration: "TodoMvcModel.view.render",
                        public_name: "mount"
                    },
                    SelectedExport {
                        declaration: "TodoMvcModel.unmount",
                        public_name: "unmount"
                    }
                ]
            )
            .err()
            .unwrap(),
        "scoped renderer may only be reached by its checked mount closure",
    );
    emit_repeat(out, &["mount", "unmount"], || {
        checked.assemble(proof, &selected)
    });
}

fn checked_application(checked: &scoped::CheckedScope<'_>, out: &std::path::Path) {
    let (report, checked_report) = read_closure();
    let proof = Replay {
        witness: &report,
        trusted: &checked_report,
    };
    crate::aeneas_change_apply::tests::with_event_replays(|change, _, event| {
        let selected = [
            SelectedExport {
                declaration: checked.root(),
                public_name: "mount",
            },
            SelectedExport {
                declaration: change.checked_dispatch().declaration(),
                public_name: "on_event",
            },
            SelectedExport {
                declaration: "TodoMvcModel.unmount",
                public_name: "unmount",
            },
        ];
        assert!(
            checked
                .assemble_application(proof, change, event, &selected[..2])
                .is_err()
        );
        emit_repeat(out, &["mount", "on_event", "unmount"], || {
            checked.assemble_application(proof, change, event, &selected)
        });
    });
}

fn read_closure() -> (Vec<u8>, Vec<u8>) {
    (
        fs::read(env::var_os("AENEAS_MOUNT_CLOSURE").unwrap()).unwrap(),
        fs::read(env::var_os("AENEAS_MOUNT_CHECKED_CLOSURE").unwrap()).unwrap(),
    )
}

fn emit_repeat(
    out: &std::path::Path,
    exports: &[&str],
    assemble: impl Fn() -> Result<(c::CompilationUnit, HostTargets), String>,
) {
    let lower = || {
        let (unit, targets) = assemble().unwrap();
        assert!(
            unit.exports()
                .iter()
                .map(|entry| entry.name.as_str())
                .eq(exports.iter().copied())
        );
        emit_artifacts(&unit, targets)
    };
    let (js, dts) = lower();
    let again = lower();
    assert_eq!(js, again.0);
    assert_eq!(dts, again.1);
    fs::write(out.join("repeat.mjs"), again.0).unwrap();
    fs::write(out.join("repeat.d.mts"), again.1).unwrap();
    fs::write(out.join("todo-dom.mjs"), js).unwrap();
    fs::write(out.join("todo-dom.d.mts"), dts).unwrap();
}
