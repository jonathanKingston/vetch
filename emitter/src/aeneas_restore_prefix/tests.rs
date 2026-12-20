use super::*;

mod borrow;
mod live;
use crate::{aeneas_core::lower_hosted_program, llbc};
use backend_js::{CheckedWireImport, WireFieldTarget, lower_unit_with_wire_targets};
use live::{CheckedTrace, Recording, Stop};
use serde_json::{Value, json};
use std::{collections::BTreeMap, fs, path::PathBuf};

fn file(key: &str) -> Vec<u8> {
    fs::read(std::env::var_os(key).unwrap()).unwrap()
}

fn nominal(layouts: &[Value]) -> BTreeMap<String, usize> {
    layouts
        .iter()
        .enumerate()
        .map(|(id, layout)| (layout["name"].as_str().unwrap().into(), id))
        .collect()
}

#[test]
#[ignore = "requires exact imported Aeneas mount and LLBC browser artifacts"]
fn unchanged_mount_wire_restore_prefix_uses_shared_targets() {
    let witness = file("AENEAS_RESTORE_WITNESS");
    let lean = file("AENEAS_RESTORE_LEAN");
    let object = file("AENEAS_RESTORE_LEAN_OBJECT");
    let llbc = file("AENEAS_RESTORE_LLBC");
    let bindings = file("AENEAS_RESTORE_BINDINGS");
    let inputs = SourceFiles {
        lean: &lean,
        lean_object: &object,
        llbc: &llbc,
        bindings: &bindings,
    };
    let mut swapped: Value = serde_json::from_slice(&witness).unwrap();
    swapped["restore"] = json!("TodoMvcModel.todo.new_model");
    assert!(prepare(&serde_json::to_vec(&swapped).unwrap(), &witness, inputs).is_err());
    let mut stale = lean.clone();
    stale.push(b' ');
    assert!(
        prepare(
            &witness,
            &witness,
            SourceFiles {
                lean: &stale,
                ..inputs
            }
        )
        .is_err()
    );
    let checked = prepare(&witness, &witness, inputs).unwrap();
    let mut stale_bindings = bindings.clone();
    stale_bindings.push(b' ');
    assert!(
        prepare(
            &witness,
            &witness,
            SourceFiles {
                bindings: &stale_bindings,
                ..inputs
            }
        )
        .is_err()
    );

    // The layouts, reader, and match are from the retained private app
    // artifact. This registry probe takes its text as a parameter. The checked
    // prefix supplies the replayed literal and both real branches.
    let private: Value = serde_json::from_slice(&file("AENEAS_RESTORE_DOCUMENT")).unwrap();
    let mut document = private["private_aeneas_result"].clone();
    let mount = &document["functions"][0];
    assert_eq!(mount["name"], "TodoMvcModel.mount");
    let body = mount["body"].as_array().unwrap();
    assert_eq!(body[0], "bind");
    assert_eq!(body[2][1], "TodoMvcModel.dom_read_json");
    let selected = body[3][2].as_array().unwrap();
    assert_eq!(selected[0], "match_optional_record");
    assert_eq!(selected[4][1], "TodoMvcModel.todo.restore");
    assert_eq!(selected[5][1], "TodoMvcModel.todo.new_model");
    let probe = "TodoMvcModel.restore_registry_probe".to_string();
    document["functions"] = json!([{
        "name": probe, "parameters": ["str"], "result": "u32",
        "body": ["bind", body[1], ["call", body[2][1], [["param", 0]]],
            [selected[0], selected[1], selected[2], selected[3],
                ["ret", ["literal", 1]], ["ret", ["literal", 0]]]]
    }]);
    document["hosts"]
        .as_array_mut()
        .unwrap()
        .retain(|host| host["name"] == "TodoMvcModel.dom_read_json");
    // The storage prefix never receives App. Keep the checked layout numbers
    // of its own types while this probe excludes the separately gated App ABI.
    assert_eq!(document["records"][0]["name"], "TodoMvcModel.App");
    document["records"][0] = json!({"name": "RestoreRegistryProbe.Unused",
        "fields": [{"name": "marker", "ty": "u32"}]});
    let source: llbc::Source = serde_json::from_slice(&llbc).unwrap();
    let (program, capabilities, mut targets) = lower_hosted_program(
        &serde_json::to_vec(&document).unwrap(),
        &[probe],
        &source,
        &bindings,
    )
    .unwrap();
    let records = nominal(document["records"].as_array().unwrap())
        .into_iter()
        .map(|(name, id)| (name, c::RecordId(id)))
        .collect::<BTreeMap<_, _>>();
    let enums = nominal(document["enums"].as_array().unwrap())
        .into_iter()
        .map(|(name, id)| (name, c::EnumId(id)))
        .collect::<BTreeMap<_, _>>();
    let layouts = LayoutTables {
        record_ids: &records,
        enum_ids: &enums,
        records: &program.records,
        enums: &program.enums,
    };
    let mut wrong_nominal = records.clone();
    wrong_nominal.remove("TodoMvcModel.todo.SavedTask");
    assert!(
        checked
            .lower(
                &LayoutTables {
                    record_ids: &wrong_nominal,
                    ..layouts
                },
                &capabilities,
                &targets,
                c::FunctionId(1)
            )
            .is_err()
    );
    let first = c::FunctionId(program.functions.len());
    let wrong_target = std::mem::take(&mut targets.wire_imports);
    assert!(
        checked
            .lower(&layouts, &capabilities, &targets, first)
            .is_err()
    );
    targets.wire_imports = wrong_target;
    let original_field = targets.wire_fields[0].field;
    targets.wire_fields[0].field = 17;
    assert!(
        checked
            .lower(&layouts, &capabilities, &targets, first)
            .is_err()
    );
    targets.wire_fields[0].field = original_field;

    let mut registry = Registry {
        program,
        profile: c::PointerWidth::Bits64,
        declarations: BTreeMap::new(),
        record_ids: &records,
        enum_ids: &enums,
        capabilities,
        targets,
    };
    registry.profile = c::PointerWidth::Bits32;
    assert!(checked.append_to(&mut registry).is_err());
    assert_eq!(registry.program.functions.len(), first.0);
    registry.profile = c::PointerWidth::Bits64;
    assert_eq!(checked.append_to(&mut registry).unwrap(), first);
    assert!(registry.declarations.is_empty());
    let Registry {
        program,
        capabilities,
        targets,
        ..
    } = registry;
    let bodies = &program.functions[first.0..];
    assert_eq!(bodies.len(), 4);
    assert_eq!(
        bodies[0].result,
        c::Type::Record(records["TodoMvcModel.todo.Model"])
    );
    assert_eq!(
        bodies[1].parameters,
        [c::Type::WireRecord(records["TodoMvcModel.todo.Snapshot"])]
    );
    let matched = borrow::check(
        &bodies[1],
        &capabilities,
        &targets,
        records["TodoMvcModel.todo.Snapshot"],
        records["TodoMvcModel.todo.SavedTask"],
    );
    let model = records["TodoMvcModel.todo.Model"];
    let mut escaped = program.records.clone();
    escaped[model.0].fields[0].ty = c::Type::WireRecord(records["TodoMvcModel.todo.Snapshot"]);
    assert_eq!(
        check_storage(bodies, &capabilities, &escaped, first, model),
        Err("storage must return a closed owned Model")
    );
    let mut escaped = bodies.to_vec();
    escaped[1].parameters.push(c::Type::Record(model));
    assert_eq!(
        check_storage(&escaped, &capabilities, &program.records, first, model),
        Err("storage helper would import owned model storage")
    );
    let unit = c::CompilationUnit::validate_with_hosts(
        program.functions,
        vec![c::Export {
            name: "mount_restore_prefix".into(),
            function: first,
        }],
        c::Boundary::CheckedRustScalars,
        c::PointerWidth::Bits64,
        program.records,
        program.enums,
        capabilities,
    )
    .unwrap();
    let wires: Vec<_> = targets
        .wire_imports
        .iter()
        .map(|wire| CheckedWireImport {
            capability: wire.capability,
            specifier: &wire.specifier,
            exported_name: &wire.exported_name,
        })
        .collect();
    let fields: Vec<_> = targets
        .wire_fields
        .iter()
        .map(|wire| WireFieldTarget {
            capability: wire.capability,
            field: wire.field,
        })
        .collect();
    let emitted = lower_unit_with_wire_targets(&unit, &[], &wires, &fields).unwrap();
    let identical = lower_unit_with_wire_targets(&unit, &[], &wires, &fields).unwrap();
    assert_eq!(emitted.source(), identical.source());
    let declarations = crate::declarations::emit(&unit).unwrap();
    assert_eq!(declarations, crate::declarations::emit(&unit).unwrap());
    assert!(declarations.contains("export function mount_restore_prefix(): $Record1;"));

    let relation = CheckedTrace::new(
        &unit,
        &matched,
        first,
        records["TodoMvcModel.todo.Snapshot"],
        records["TodoMvcModel.todo.SavedTask"],
    );
    let storage = || unit.record_storage();
    let mut host = Recording::default();
    let model = unit
        .execute_with_host(first, &[], 2500, &mut storage(), &mut host)
        .unwrap();
    let word = |value| c::Value::UInt {
        ty: c::UInt::U32,
        value,
    };
    let row = records["TodoMvcModel.todo.Task"];
    assert_eq!(
        model,
        c::Value::record(
            records["TodoMvcModel.todo.Model"],
            vec![
                c::Value::vector(
                    c::VectorElement::Record(row),
                    vec![c::Value::record(
                        row,
                        vec![
                            word(4),
                            c::Value::Bool(true),
                            c::Value::String("λ\0🚀".into()),
                        ]
                    )]
                ),
                word(15),
                c::Value::Enum {
                    layout: enums["TodoMvcModel.todo.Filter"],
                    discriminant: 0
                },
            ]
        )
    );
    assert_eq!(
        host.host.trace,
        [
            "read",
            "version",
            "next_id",
            "tasks",
            "length",
            "tasks",
            "length",
            "index",
            "title",
            "id",
            "id",
            "next_id",
            "id",
            "completed",
            "id",
            "tasks",
            "length",
            "next_id"
        ]
    );
    let returned = relation.observe(&host.events, Stop::Return).unwrap();
    let mut failures = Vec::new();
    for (index, &site) in host.host.trace.iter().enumerate() {
        let mut failed = Recording::default();
        failed.host.fail_at = Some(index + 1);
        let failure = unit
            .execute_with_host(first, &[], 2500, &mut storage(), &mut failed)
            .unwrap_err();
        let (c::ExecutionError::HostFailure { error, .. }
        | c::ExecutionError::WireObservation(error)) = failure
        else {
            panic!("expected the original observation failure at {site}: {failure:?}")
        };
        assert_eq!(error.message, site);
        assert_eq!(failed.host.trace, host.host.trace[..=index]);
        failures.push(relation.observe(&failed.events, Stop::HostFailure).unwrap());
    }
    let mut stale_bound = Recording::default();
    stale_bound.host.close_lookup = true;
    assert!(matches!(
        unit.execute_with_host(first, &[], 2500, &mut storage(), &mut stale_bound),
        Err(c::ExecutionError::Trap(c::Trap::IndexOutOfBounds))
    ));
    assert_eq!(stale_bound.host.trace, host.host.trace[..7]);
    let bounds = relation.observe(&stale_bound.events, Stop::Bounds).unwrap();
    let mut stale = host.events.clone();
    stale[6]["request"]["receiver"] = json!("2");
    assert_eq!(
        relation.observe(&stale, Stop::Return),
        Err("compiled observation differs from the original typed capture or location"),
    );
    let mut forged = Host {
        wrong_schema: true,
        ..Host::default()
    };
    assert!(matches!(
        unit.execute_with_host(first, &[], 2500, &mut storage(), &mut forged),
        Err(c::ExecutionError::HostResultShape(_))
    ));
    assert_eq!(forged.trace, ["read"]);

    let output = PathBuf::from(std::env::var_os("AENEAS_RESTORE_OUTPUT").unwrap());
    fs::write(output.join("restore-prefix.mjs"), emitted.source()).unwrap();
    fs::write(output.join("restore-prefix.d.mts"), &declarations).unwrap();
    fs::write(
        output.join("live-observations.json"),
        serde_json::to_vec_pretty(&json!({
            "sourceSha256": sha256_hex(&llbc),
            "leanSha256": sha256_hex(&lean),
            "leanObjectSha256": sha256_hex(&object),
            "hostBindingsSha256": sha256_hex(&bindings),
            "javascriptSha256": sha256_hex(emitted.source()),
            "declarationsSha256": sha256_hex(&declarations),
            "returned": returned, "hostFailures": failures, "bounds": bounds,
        }))
        .unwrap(),
    )
    .unwrap();
    fs::write(
        output.join("borrow-match.json"),
        serde_json::to_vec_pretty(&json!({
            "sourceSha256": sha256_hex(&llbc),
            "leanSha256": sha256_hex(&lean),
            "hostBindingsSha256": sha256_hex(&bindings),
            "paths": matched,
        }))
        .unwrap(),
    )
    .unwrap();
}

#[derive(Default)]
struct Host {
    trace: Vec<&'static str>,
    ids: usize,
    next: usize,
    lengths: usize,
    fail_at: Option<usize>,
    close_lookup: bool,
    wrong_schema: bool,
}

impl Host {
    fn observe(&mut self, site: &'static str) -> Result<(), c::HostFailure> {
        self.trace.push(site);
        if self.fail_at == Some(self.trace.len()) {
            return Err(c::HostFailure {
                message: site.into(),
            });
        }
        Ok(())
    }
}

impl c::Host for Host {
    fn call(
        &mut self,
        capability: &c::HostCapability,
        args: &[c::Value],
    ) -> Result<c::Value, c::HostFailure> {
        let word = |value| c::Value::UInt {
            ty: c::UInt::U32,
            value,
        };
        match (capability.result, args) {
            (c::Type::OptionalWireRecord(record), [c::Value::Str(key)]) => {
                assert_eq!(key.as_ref(), "todos-rust-llbc");
                self.observe("read")?;
                Ok(c::Value::OptionalWireRecord {
                    record: if self.wrong_schema {
                        c::RecordId(record.0 + 1)
                    } else {
                        record
                    },
                    token: Some(1),
                })
            }
            (c::Type::WireVector(element), [c::Value::WireRecord { token: 1, .. }]) => {
                self.observe("tasks")?;
                Ok(c::Value::WireVector {
                    element,
                    token: [2, 4, 5][self.lengths],
                })
            }
            (c::Type::UInt(_), [c::Value::WireRecord { token: 1, .. }])
                if capability.name.ends_with("/0") =>
            {
                self.observe("version")?;
                Ok(word(1))
            }
            (c::Type::UInt(_), [c::Value::WireRecord { token: 1, .. }])
                if capability.name.ends_with("/1") =>
            {
                self.observe("next_id")?;
                let value = [3, 12, 15][self.next];
                self.next += 1;
                Ok(word(value))
            }
            (c::Type::UInt(_), [c::Value::WireRecord { token: 3, .. }]) => {
                self.observe("id")?;
                self.ids += 1;
                Ok(word([1, 2, 4, 9][self.ids - 1]))
            }
            (c::Type::String, [c::Value::WireRecord { token: 3, .. }]) => {
                self.observe("title")?;
                Ok(c::Value::String(" \u{85}λ\0🚀\u{3000} ".into()))
            }
            (c::Type::Bool, [c::Value::WireRecord { token: 3, .. }]) => {
                self.observe("completed")?;
                Ok(c::Value::Bool(true))
            }
            unexpected => panic!("{unexpected:?}"),
        }
    }

    fn wire_vector_length(&mut self, _: c::RecordId, token: u64) -> Result<u64, c::HostFailure> {
        assert_eq!(token, [2, 4, 5][self.lengths]);
        self.observe("length")?;
        self.lengths += 1;
        Ok(
            if self.lengths == 1 || (self.lengths == 2 && !self.close_lookup) {
                1u64 << 32
            } else {
                0
            },
        )
    }

    fn wire_vector_element(
        &mut self,
        _: c::RecordId,
        token: u64,
        index: u64,
    ) -> Result<u64, c::HostFailure> {
        assert_eq!((token, index), (4, 0));
        self.observe("index")?;
        Ok(3)
    }
}
