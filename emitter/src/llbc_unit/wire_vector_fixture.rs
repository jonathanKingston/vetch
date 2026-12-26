//! Opt-in regression of the ordinary closed Rust wire-length module.
use super::l;
use crate::compilation::{HostTargets, compile_hosted_llbc_wire};
use core_ir::{
    CompilationUnit, ExecutionError, FunctionId, Host, HostCapability, HostFailure, Operation,
    PointerWidth, RecordId, Type, UInt, Value,
};
use serde_json::{Value as Json, json};
use std::{fs, path::Path, process::Command};

const TABLE: &[u8] = br#"{
    "imports":{"open_snapshot":["./wire-length-fixture-host.mjs","open_snapshot"]},
    "host_signatures":{"open_snapshot":[["text"],"?{marker:u32,items:[{id:u32,title:text}]}"]}
}"#;

fn compile(input: &Json, root: &str) -> Result<(CompilationUnit, HostTargets), String> {
    let manifest = json!({"roots":[root],"exports":[{"name":root,"function":0}],
        "boundary":"checked_rust_scalars"});
    compile_hosted_llbc_wire(
        &serde_json::to_vec(input).unwrap(),
        &serde_json::to_vec(&manifest).unwrap(),
        TABLE,
    )
}

fn usize_value(value: u64) -> Value {
    Value::UInt {
        ty: UInt::Usize,
        value,
    }
}

struct Oracle {
    supplied: bool,
    length: Result<u64, HostFailure>,
    trace: Vec<&'static str>,
}
impl Host for Oracle {
    fn call(&mut self, cap: &HostCapability, arguments: &[Value]) -> Result<Value, HostFailure> {
        match cap.result {
            Type::OptionalWireRecord(record) => {
                assert!(matches!(arguments, [Value::Str(key)] if key.as_ref() == "fixture-count"));
                self.trace.push("producer");
                Ok(Value::OptionalWireRecord {
                    record,
                    token: self.supplied.then_some(11),
                })
            }
            Type::WireVector(element) => {
                assert!(matches!(arguments, [Value::WireRecord { token: 11, .. }]));
                self.trace.push("items");
                Ok(Value::WireVector { element, token: 12 })
            }
            _ => panic!("unexpected host read"),
        }
    }
    fn wire_vector_length(&mut self, _element: RecordId, token: u64) -> Result<u64, HostFailure> {
        assert_eq!(token, 12);
        self.trace.push("length");
        self.length.clone()
    }
}

fn verify(input: &Json, profile: PointerWidth, stages: &Path, lengths: &[u64]) {
    let (unit, targets) = compile(input, "read_count").unwrap();
    assert_eq!(unit.profile(), profile);
    let [_, leaf] = unit.functions() else {
        panic!("closed export and one source leaf")
    };
    assert!(matches!(
        leaf.ir().parameters.as_slice(),
        [Type::WireRecord(_)]
    ));
    let ops = leaf
        .ir()
        .blocks
        .iter()
        .flat_map(|block| block.instructions.iter());
    assert_eq!(
        ops.clone()
            .filter(|i| matches!(i.operation, Operation::WireVectorLength(_)))
            .count(),
        1
    );
    assert!(ops.clone().all(|i| !matches!(
        i.operation,
        Operation::VectorLength(_) | Operation::RecordField { .. } | Operation::RecordSnapshot(_)
    )));
    let field = targets
        .wire_fields
        .iter()
        .find(|target| {
            matches!(
                unit.host_capabilities()[target.capability.0].result,
                Type::WireVector(_)
            )
        })
        .unwrap();
    assert_eq!(field.field, 1);
    assert_eq!(
        ops.filter(|i| matches!(i.operation,
        Operation::HostCall { capability, .. } if capability == field.capability))
            .count(),
        1
    );

    let mut storage = unit.record_storage();
    for (index, &length) in lengths.iter().enumerate() {
        let mut host = Oracle {
            supplied: index != 0,
            length: Ok(length),
            trace: vec![],
        };
        assert_eq!(
            unit.execute_with_host(FunctionId(0), &[], 100, &mut storage, &mut host),
            Ok(usize_value(length)),
        );
        let expected = if index == 0 {
            &["producer"][..]
        } else {
            &["producer", "items", "length"][..]
        };
        assert_eq!(host.trace, expected);
    }
    let cause = HostFailure {
        message: "length failed".into(),
    };
    let mut host = Oracle {
        supplied: true,
        length: Err(cause.clone()),
        trace: vec![],
    };
    assert_eq!(
        unit.execute_with_host(FunctionId(0), &[], 100, &mut storage, &mut host),
        Err(ExecutionError::WireObservation(cause)),
    );
    assert_eq!(host.trace, ["producer", "items", "length"]);

    let imports: Vec<_> = targets
        .wire_imports
        .iter()
        .map(|import| backend_js::CheckedWireImport {
            capability: import.capability,
            specifier: &import.specifier,
            exported_name: &import.exported_name,
        })
        .collect();
    let fields: Vec<_> = targets
        .wire_fields
        .iter()
        .map(|field| backend_js::WireFieldTarget {
            capability: field.capability,
            field: field.field,
        })
        .collect();
    let module = backend_js::lower_unit_with_wire_targets(&unit, &[], &imports, &fields).unwrap();
    let output = stages.join(format!("closed-{profile:?}.mjs"));
    fs::write(&output, module.source()).unwrap();
    fs::write(stages.join("wire-length-fixture-host.mjs"),
        "export function open_snapshot(key){ if(key !== 'fixture-count') throw Error('unexpected host key'); return globalThis.fixture; }"
    ).unwrap();
    let controls = r#"
        import assert from 'node:assert/strict';
        import {pathToFileURL} from 'node:url';
        const {read_count: read} = await import(pathToFileURL(process.argv[1]));
        globalThis.fixture = null;
        assert.equal(read(), 0);
        for (const length of JSON.parse(process.argv[2]).slice(1)) {
            const items = Object.freeze(Array.from({length}, (_, id) => Object.freeze({id,title:String(id)})));
            const snapshot = Object.freeze({items, get marker(){throw Error('unexpected field');}});
            fixture = {value: snapshot};
            assert.equal(read(), length);
            assert.equal(snapshot.items, items);
        }
        const trace = [], lengths = [2, 5];
        const cause = new TypeError('length getter failed');
        const target = new Proxy([], { get(_target, key) {
            trace.push(key); assert.equal(key, 'length');
            if (!lengths.length) throw cause;
            return lengths.shift();
        }});
        fixture = {get value() {
            trace.push('value');
            return {get items() { trace.push('items'); return target; }};
        }};
        assert.equal(read(), 2);
        assert.equal(read(), 5);
        assert.throws(read, error => error === cause);
        assert.deepEqual(trace, ['value','items','length','value','items','length','value','items','length']);
        const fieldFailure = new TypeError('field getter failed');
        fixture = {value:{get items(){ throw fieldFailure; }}};
        assert.throws(read, error => error === fieldFailure);
        fixture = {value:{items:new Array(0xffffffff)}};
        assert.equal(read(), 0xffffffff);
    "#;
    let result = Command::new("node")
        .args(["--input-type=module", "--eval", controls])
        .arg(output)
        .arg(serde_json::to_string(lengths).unwrap())
        .output()
        .unwrap();
    assert!(
        result.status.success(),
        "{}",
        String::from_utf8_lossy(&result.stderr)
    );
}

fn leaf_body(doc: &mut Json) -> &mut Vec<Json> {
    let leaf = doc["translated"]["fun_decls"]
        .as_array_mut()
        .unwrap()
        .iter_mut()
        .filter_map(|slot| slot.get_mut("Ok"))
        .find(|item| {
            item["item_meta"]["name"]
                .pointer("/Untagged/elem")
                .is_some_and(|part| part["Ident"][0] == "count")
        })
        .unwrap();
    leaf["body"]["Structured"]["body"]["statements"]
        .as_array_mut()
        .unwrap()
}

#[test]
#[ignore = "requires fixture extraction by pinned Charon and the native Rust oracle"]
fn wire_vector_len_uses_the_borrowed_checked_field() {
    let stage = std::path::PathBuf::from(std::env::var_os("LLBC_WIRE_VECTOR_FIXTURE").unwrap());
    let native = Command::new(stage.join("native")).output().unwrap();
    assert!(native.status.success());
    assert!(native.stderr.is_empty());
    let rows: Vec<u64> = String::from_utf8(native.stdout)
        .unwrap()
        .lines()
        .map(|line| line.parse().unwrap())
        .collect();
    assert_eq!(rows, [0, 0, 1, 2, 17, 127]);
    for (source, profile) in [
        ("host.llbc", PointerWidth::Bits64),
        ("wasm32.llbc", PointerWidth::Bits32),
    ] {
        let input: Json = serde_json::from_slice(&fs::read(stage.join(source)).unwrap()).unwrap();
        verify(&input, profile, &stage, &rows);

        assert_eq!(
            compile(&input, "count").err().as_deref(),
            Some("record/scalar frontend refuses reference or unsupported type")
        );
        type Control = (&'static str, fn(&mut Vec<Json>));
        let controls: &[Control] = &[
            ("Vec::len call instantiation mismatch", |body| {
                let types = body[3]["kind"]["Call"]["call"]["func"]["Regular"]["generics"]["types"]
                    .as_array_mut()
                    .unwrap();
                types[1] = types[0].clone();
            }),
            (
                "wire Vec field requires one direct shared record loan",
                |body| {
                    body[2]["kind"]["Assign"][1]["Ref"]["place"]["kind"]["Projection"][0]["kind"]
                        ["Projection"][0]["ty"]["Untagged"]["Ref"][0]["Body"] = json!(99999);
                },
            ),
            ("Vec loan requires unit pointer metadata", |body| {
                body[2]["kind"]["Assign"][1]["Ref"]
                    .as_object_mut()
                    .unwrap()
                    .remove("ptr_metadata");
            }),
            ("Vec loan escapes or is not consumed exactly once", |body| {
                body.remove(4);
            }),
            ("wire Vec::len requires a local result", |body| {
                body[3]["kind"]["Call"]["dest"]["kind"] =
                    body[2]["kind"]["Assign"][1]["Ref"]["place"]["kind"].clone();
            }),
            ("wire Vec::len refuses unwind effects", |body| {
                body[3]["kind"]["Call"]["on_unwind"]["statements"][0]["kind"] =
                    json!("UndefinedBehavior");
            }),
            ("LLBC projected field type mismatch", |body| {
                body[2]["kind"]["Assign"][1]["Ref"]["place"]["kind"]["Projection"][1]["Field"][1] =
                    json!(0);
            }),
            ("wire use requires a live owner or shared loan", |body| {
                let dead = body.remove(5);
                body.insert(1, dead);
            }),
        ];
        for (expected, change) in controls {
            let mut changed = input.clone();
            change(leaf_body(&mut changed));
            assert_ne!(changed, input);
            assert_eq!(
                compile(&changed, "read_count").err().as_deref(),
                Some(*expected)
            );
        }
    }
}

// This diagnostic selects restore's checked Snapshot layout before unrelated
// app discovery. It does not admit the composite application.
#[test]
#[ignore = "requires the unchanged full TodoMVC Charon input"]
fn unchanged_restore_retains_its_live_model_cleanup() {
    let input = std::env::var_os("LLBC_WIRE_VECTOR_RESTORE").unwrap();
    let source: l::Source = serde_json::from_slice(&fs::read(input).unwrap()).unwrap();
    assert!(!source.has_errors);
    assert_eq!(source.charon_version, "0.1.343");
    assert_eq!(source.translated.preset, "Aeneas");
    let snapshot = source
        .translated
        .type_decls
        .iter()
        .flatten()
        .find(|decl| decl.item_meta.name.last().and_then(l::PathPart::ident) == Some("Snapshot"))
        .expect("unchanged TodoMVC Snapshot");
    let restore = source
        .translated
        .fun_decls
        .iter()
        .flatten()
        .find(|decl| decl.item_meta.name.last().and_then(l::PathPart::ident) == Some("restore"))
        .expect("unchanged TodoMVC restore");
    let l::Body::Structured(body) = serde_json::from_value(restore.body.clone()).unwrap() else {
        panic!("unchanged structured restore");
    };
    let records = super::RecordContext {
        vectors: super::vectors::Intrinsics::identify(&source).unwrap(),
        wire_scope: true,
        wire_records: std::collections::BTreeSet::from([snapshot.def_id]),
        ..super::RecordContext::default()
    };
    assert_eq!(
        super::vectors::length::Plan::build(&body, &restore.body, &records, &Default::default())
            .err()
            .as_deref(),
        Some("wire Vec::len refuses unwind effects"),
    );
}
