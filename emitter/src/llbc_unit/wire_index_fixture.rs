//! Ordinary hosted source fixture. The checked producer is a test-owned adapter.
use super::l;
use crate::compilation::{HostTargets, compile_hosted_llbc_wire};
use core_ir::{
    CompilationUnit, ExecutionError, FunctionId, Host, HostCapability, HostFailure, Operation,
    PointerWidth, RecordId, Trap, Type, UInt, Value,
};
use serde_json::{Value as Json, json};
use std::{fs, path::Path, process::Command};

const TABLE: &[u8] = br#"{
    "imports":{"open_snapshot":["./wire-index-host.mjs","open_snapshot"]},
    "host_signatures":{"open_snapshot":[["text"],"?{items:[{id:u32,title:text}]}"]}
}"#;
const CASES: [(i32, u32); 7] = [
    (-1, u32::MAX),
    (0, 0),
    (3, 0),
    (3, 2),
    (3, 3),
    (3, u32::MAX),
    (128, 127),
];
fn compile(input: &Json) -> Result<(CompilationUnit, HostTargets), String> {
    let manifest = json!({"roots":["read_index"],"exports":[{"name":"read_index","function":0}],
        "boundary":"checked_rust_scalars"});
    compile_hosted_llbc_wire(
        &serde_json::to_vec(input).unwrap(),
        &serde_json::to_vec(&manifest).unwrap(),
        TABLE,
    )
}
fn word(value: u64) -> Value {
    Value::UInt {
        ty: UInt::U32,
        value,
    }
}
struct Oracle {
    length: i32,
    actions: Vec<&'static str>,
}
impl Host for Oracle {
    fn call(&mut self, cap: &HostCapability, args: &[Value]) -> Result<Value, HostFailure> {
        match cap.result {
            Type::OptionalWireRecord(record) => {
                assert!(matches!(args,[Value::Str(key)] if key.as_ref()=="fixture-index"));
                self.actions.push("producer");
                Ok(Value::OptionalWireRecord {
                    record,
                    token: (self.length >= 0).then_some(1),
                })
            }
            Type::WireVector(element) => {
                assert!(matches!(args, [Value::WireRecord { token: 1, .. }]));
                self.actions.push("items");
                Ok(Value::WireVector { element, token: 2 })
            }
            Type::UInt(UInt::U32) => {
                let [Value::WireRecord { token, .. }] = args else {
                    panic!("captured element")
                };
                self.actions.push("id");
                Ok(word(token + 17))
            }
            _ => panic!("unexpected checked field"),
        }
    }
    fn wire_vector_length(&mut self, _element: RecordId, token: u64) -> Result<u64, HostFailure> {
        assert_eq!(token, 2);
        self.actions.push("length");
        Ok(self.length as u64)
    }
    fn wire_vector_element(
        &mut self,
        _element: RecordId,
        token: u64,
        index: u64,
    ) -> Result<u64, HostFailure> {
        assert_eq!(token, 2);
        self.actions.push("element");
        Ok(index)
    }
}
fn verify(input: &Json, profile: PointerWidth, expected: &[&str], stage: &Path) {
    let (unit, targets) = compile(input).unwrap();
    assert_eq!(unit.profile(), profile);
    let [_, leaf] = unit.functions() else {
        panic!("one closed export and one checked source callee");
    };
    let mut ops = leaf.ir().blocks.iter().flat_map(|b| b.instructions.iter());
    assert_eq!(
        ops.clone()
            .filter(|i| matches!(i.operation, Operation::WireVectorIndex { .. }))
            .count(),
        1
    );
    assert!(ops.all(|i| !matches!(
        i.operation,
        Operation::RecordField { .. } | Operation::RecordSnapshot(_)
    )));
    let mut storage = unit.record_storage();
    for (i, (length, index)) in CASES.into_iter().enumerate() {
        let mut oracle = Oracle {
            length,
            actions: vec![],
        };
        let outcome = unit.execute_with_host(
            FunctionId(0),
            &[word(index.into())],
            1000,
            &mut storage,
            &mut oracle,
        );
        match expected[i] {
            "bounds" => {
                assert_eq!(outcome, Err(ExecutionError::Trap(Trap::IndexOutOfBounds)));
                assert_eq!(oracle.actions, ["producer", "items", "length"]);
            }
            value => {
                assert_eq!(outcome, Ok(word(value.parse().unwrap())));
                if length < 0 {
                    assert_eq!(oracle.actions, ["producer"]);
                } else {
                    assert_eq!(
                        oracle.actions,
                        ["producer", "items", "length", "element", "id"]
                    );
                }
            }
        }
    }
    let imports = targets
        .wire_imports
        .iter()
        .map(|m| backend_js::CheckedWireImport {
            capability: m.capability,
            specifier: &m.specifier,
            exported_name: &m.exported_name,
        })
        .collect::<Vec<_>>();
    let fields = targets
        .wire_fields
        .iter()
        .map(|m| backend_js::WireFieldTarget {
            capability: m.capability,
            field: m.field,
        })
        .collect::<Vec<_>>();
    let module = backend_js::lower_unit_with_wire_targets(&unit, &[], &imports, &fields).unwrap();
    let output = stage.join(format!("{profile:?}.mjs"));
    fs::write(&output, module.source()).unwrap();
    fs::write(stage.join("wire-index-host.mjs"),
        "export function open_snapshot(key){if(key!=='fixture-index')throw Error('wrong key');return globalThis.fixture;}"
    ).unwrap();
    let controls = r#"
        import assert from 'node:assert/strict';
        import {pathToFileURL} from 'node:url';
        const {read_index:read} = await import(pathToFileURL(process.argv[1]));
        const cases=JSON.parse(process.argv[2]), expected=JSON.parse(process.argv[3]);
        for(const [i,[length,index]] of cases.entries()){
            const trace=[];
            const target = new Proxy([], {get(_target,key){
                trace.push(key);
                if(key==='length')return length;
                assert.equal(key,String(index));
                return {get id(){trace.push('id');return index+17;},get title(){throw Error('unused field');}};
            }});
            globalThis.fixture=length<0?null:{get value(){
                trace.push('value');return {get items(){trace.push('items');return target;}};
            }};
            if(expected[i]==='bounds'){
                assert.throws(()=>read(index),{name:'Error',message:'Rust panic'});
                assert.deepEqual(trace,['value','items','length']);
            }else{
                assert.equal(read(index),Number(expected[i]));
                assert.deepEqual(trace,length<0?[]:['value','items','length',String(index),'id']);
            }
        }
        const err=new TypeError('index observer');
        fixture={value:{items:new Proxy([],{get(_target,key){if(key==='length')return 3;throw err;}})}};
        assert.throws(()=>read(1),error=>error===err);
        const idErr=new RangeError('element field observer');
        fixture={value:{items:[{get id(){throw idErr;}}]}};
        assert.throws(()=>read(0),error=>error===idErr);
    "#;
    let result = Command::new("node")
        .args(["--input-type=module", "--eval", controls])
        .arg(output)
        .arg(serde_json::to_string(&CASES).unwrap())
        .arg(serde_json::to_string(expected).unwrap())
        .output()
        .unwrap();
    assert!(
        result.status.success(),
        "{}",
        String::from_utf8_lossy(&result.stderr)
    );
}

fn body(doc: &mut Json) -> &mut Vec<Json> {
    doc["translated"]["fun_decls"]
        .as_array_mut()
        .unwrap()
        .iter_mut()
        .filter_map(|slot| slot.get_mut("Ok"))
        .find(|f| {
            f["item_meta"]["name"]
                .pointer("/Untagged/elem")
                .is_some_and(|item| item["Ident"][0] == "read_element")
        })
        .unwrap()["body"]["Structured"]["body"]["statements"]
        .as_array_mut()
        .unwrap()
}

#[test]
#[ignore = "requires pinned host/wasm32 Charon fixtures and a native oracle"]
fn wire_index_captures_one_checked_element_before_its_field_read() {
    let stage = std::path::PathBuf::from(std::env::var_os("LLBC_WIRE_INDEX_FIXTURE").unwrap());
    let native = Command::new(stage.join("native")).output().unwrap();
    assert!(native.status.success());
    assert!(native.stderr.is_empty());
    let answers = String::from_utf8(native.stdout).unwrap();
    let answers = answers.lines().collect::<Vec<_>>();
    assert_eq!(
        answers,
        ["0", "bounds", "17", "19", "bounds", "bounds", "144"]
    );
    for (file, profile) in [
        ("host.llbc", PointerWidth::Bits64),
        ("wasm32.llbc", PointerWidth::Bits32),
    ] {
        let input: Json = serde_json::from_slice(&fs::read(stage.join(file)).unwrap()).unwrap();
        verify(&input, profile, &answers, &stage);
        type Control = (&'static str, fn(&mut Vec<Json>));
        let controls: &[Control] = &[
            (
                "wire Vec::index requires exact shared usize and Global allocator instantiation",
                |body| {
                    let types = &mut body[10]["kind"]["Call"]["call"]["func"]["Regular"]["generics"]
                        ["types"];
                    types[2] = types[1].clone();
                },
            ),
            (
                "wire Vec::index requires exact shared usize and Global allocator instantiation",
                |body| {
                    body[10]["kind"]["Call"]["call"]["func"]["Regular"]["generics"]["trait_refs"]
                        [0]["skip_binder"]["Untagged"]["kind"]["TraitImpl"]["id"] = json!(99999);
                },
            ),
            ("Vec loan requires unit pointer metadata", |body| {
                body[4]["kind"]["Assign"][1]["Ref"]
                    .as_object_mut()
                    .unwrap()
                    .remove("ptr_metadata");
            }),
            (
                "wire Vec::index requires one scoped receiver and pure u32-to-usize preparation",
                |body| {
                    body[8]["kind"]["Assign"][1]["UnaryOp"][0]["Cast"]["Scalar"]["Integer"]["Unsigned"] =
                        json!("U32");
                },
            ),
            ("wire Vec::index refuses unwind effects", |body| {
                body[10]["kind"]["Call"]["on_unwind"]["statements"][0]["kind"] =
                    json!("UndefinedBehavior");
            }),
            ("checked wire records require a shared borrow", |body| {
                body[13]["kind"]["Assign"][1]["Ref"]["kind"] = json!("Mut");
            }),
            (
                "wire Vec::index requires one immediate shared element observation without escapes",
                |body| {
                    body.insert(16, body[14].clone());
                },
            ),
            (
                "wire Vec::index requires one immediate shared element observation without escapes",
                |body| {
                    body[15]["kind"]["Assign"][1]["Use"][0]["Copy"][0]["kind"] =
                        body[14]["kind"]["Borrowck"]["FakeRead"]["kind"].clone();
                },
            ),
        ];
        for (diagnostic, mutate) in controls {
            let mut changed = input.clone();
            mutate(body(&mut changed));
            assert_ne!(changed, input);
            assert_eq!(compile(&changed).err().as_deref(), Some(*diagnostic));
        }
        let mut forged_declaration = input.clone();
        let method = body(&mut forged_declaration)[10]["kind"]["Call"]["call"]["func"]["Regular"]["kind"]["Fun"].clone();
        let definition = forged_declaration["translated"]["fun_decls"]
            .as_array_mut()
            .unwrap()
            .iter_mut()
            .filter_map(|slot| slot.get_mut("Ok"))
            .find(|f| f["def_id"] == method)
            .unwrap();
        definition["signature"]["is_unsafe"] = json!(true);
        assert_eq!(
            compile(&forged_declaration).err().as_deref(),
            Some("Vec::index declaration or standard trait implementation mismatch")
        );
    }
}

#[test]
#[ignore = "requires the exact unchanged TodoMVC LLBC"]
fn unchanged_restore_index_refuses_its_occupied_model_cleanup() {
    let path = std::env::var_os("LLBC_WIRE_INDEX_RESTORE").unwrap();
    let source: l::Source = serde_json::from_slice(&fs::read(path).unwrap()).unwrap();
    assert!(!source.has_errors);
    assert_eq!(source.charon_version, "0.1.343");
    assert_eq!(source.translated.preset, "Aeneas");
    let snapshot = source
        .translated
        .type_decls
        .iter()
        .flatten()
        .find(|d| d.item_meta.name.last().and_then(l::PathPart::ident) == Some("Snapshot"))
        .unwrap();
    let restore = source
        .translated
        .fun_decls
        .iter()
        .flatten()
        .find(|d| d.item_meta.name.last().and_then(l::PathPart::ident) == Some("restore"))
        .unwrap();
    let l::Body::Structured(body) = serde_json::from_value(restore.body.clone()).unwrap() else {
        panic!("structured restore")
    };
    let records = super::RecordContext {
        vectors: super::vectors::Intrinsics::identify(&source).unwrap(),
        wire_scope: true,
        wire_records: std::collections::BTreeSet::from([snapshot.def_id]),
        ..super::RecordContext::default()
    };
    assert_eq!(
        super::vectors::index::Plan::build(&body, &restore.body, &records)
            .err()
            .as_deref(),
        Some("wire Vec::index refuses unwind effects")
    );
}
