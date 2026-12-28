//! The ordinary hosted compiler uses the same occupied Model cleanup witness
//! on both native wire operations. The fixture is independent of App storage.
use super::l;
use crate::compilation::{HostTargets, compile_hosted_llbc_wire};
use core_ir::{
    CompilationUnit, ExecutionError, FunctionId, Host, HostCapability, HostFailure, PointerWidth,
    RecordId, Trap, Type, UInt, Value,
};
use serde_json::{Value as Json, json};
use std::{fs, path::Path, process::Command};

const TABLE: &[u8] = br#"{"imports":{"open_snapshot":["./host.mjs","open_snapshot"]},
    "host_signatures":{"open_snapshot":[["text"],"?{items:[{id:u32,done:bool,title:text}]}"]}}"#;
const ROWS: [(bool, i32, u32); 9] = [
    (false, -1, 0),
    (false, 0, 0),
    (false, 3, 0),
    (false, 128, 0),
    (true, -1, u32::MAX),
    (true, 0, 0),
    (true, 3, 2),
    (true, 3, 3),
    (true, 3, u32::MAX),
];

fn compile(input: &Json) -> Result<(CompilationUnit, HostTargets), String> {
    let manifest = json!({"roots":["read_length","read_index"],
        "exports":[{"name":"read_length","function":0},{"name":"read_index","function":1}],
        "boundary":"checked_rust_scalars"});
    compile_hosted_llbc_wire(
        &serde_json::to_vec(input).unwrap(),
        &serde_json::to_vec(&manifest).unwrap(),
        TABLE,
    )
}

struct Observer {
    length: i32,
    failing_length: bool,
    trace: Vec<&'static str>,
}
impl Host for Observer {
    fn call(&mut self, capability: &HostCapability, args: &[Value]) -> Result<Value, HostFailure> {
        match capability.result {
            Type::OptionalWireRecord(record) => {
                assert!(matches!(args,[Value::Str(key)] if key.as_ref()=="model-cleanup"));
                self.trace.push("producer");
                Ok(Value::OptionalWireRecord {
                    record,
                    token: (self.length >= 0).then_some(1),
                })
            }
            Type::WireVector(element) => {
                assert!(matches!(args, [Value::WireRecord { token: 1, .. }]));
                self.trace.push("items");
                Ok(Value::WireVector { element, token: 2 })
            }
            Type::UInt(UInt::U32) => {
                let [Value::WireRecord { token, .. }] = args else {
                    panic!("one captured element")
                };
                self.trace.push("id");
                Ok(word(token + 23))
            }
            _ => panic!("unexpected observation"),
        }
    }
    fn wire_vector_length(&mut self, _: RecordId, token: u64) -> Result<u64, HostFailure> {
        assert_eq!(token, 2);
        self.trace.push("length");
        if self.failing_length {
            Err(HostFailure {
                message: "original length error".into(),
            })
        } else {
            Ok(self.length as u64)
        }
    }
    fn wire_vector_element(
        &mut self,
        _: RecordId,
        token: u64,
        index: u64,
    ) -> Result<u64, HostFailure> {
        assert_eq!(token, 2);
        self.trace.push("index");
        Ok(index)
    }
}
fn word(value: u64) -> Value {
    Value::UInt {
        ty: UInt::U32,
        value,
    }
}
fn model(value: Value, expected: u64) {
    let Value::Record(record) = value else {
        panic!("owned result")
    };
    let [
        Value::Vector { elements, .. },
        actual,
        Value::Enum {
            discriminant: 1, ..
        },
    ] = record.fields()
    else {
        panic!("tasks, next ID, active filter")
    };
    assert!(elements.is_empty());
    assert_eq!(*actual, word(expected));
}
fn verify(input: &Json, profile: PointerWidth, expected: &[&str], stage: &Path) {
    let (unit, targets) = compile(input).unwrap();
    assert_eq!(unit.profile(), profile);
    let mut storage = unit.record_storage();
    for (row, (index_mode, length, index)) in ROWS.into_iter().enumerate() {
        let mut host = Observer {
            length,
            failing_length: false,
            trace: vec![],
        };
        let input = if index_mode {
            vec![word(index.into())]
        } else {
            vec![]
        };
        let result = unit.execute_with_host(
            FunctionId(usize::from(index_mode)),
            &input,
            1000,
            &mut storage,
            &mut host,
        );
        let expected_trace = match (length < 0, expected[row], index_mode) {
            (true, _, _) => &["producer"][..],
            (false, "bounds", _) | (false, _, false) => &["producer", "items", "length"][..],
            (false, _, true) => &["producer", "items", "length", "index", "id"][..],
        };
        assert_eq!(host.trace, expected_trace);
        match expected[row] {
            "bounds" => assert_eq!(result, Err(ExecutionError::Trap(Trap::IndexOutOfBounds))),
            id => model(result.unwrap(), id.parse().unwrap()),
        }
    }
    for f in [0, 1] {
        let mut host = Observer {
            length: 3,
            failing_length: true,
            trace: vec![],
        };
        let arguments = if f == 0 { vec![] } else { vec![word(1)] };
        assert_eq!(
            unit.execute_with_host(FunctionId(f), &arguments, 1000, &mut storage, &mut host),
            Err(ExecutionError::WireObservation(HostFailure {
                message: "original length error".into()
            }))
        );
        assert_eq!(host.trace, ["producer", "items", "length"]);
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
    let output = stage.join(format!("{profile:?}.mjs"));
    let module = backend_js::lower_unit_with_wire_targets(&unit, &[], &imports, &fields).unwrap();
    fs::write(&output, module.source()).unwrap();
    fs::write(stage.join("host.mjs"),
        "export function open_snapshot(key){if(key!=='model-cleanup')throw Error('bad key');return globalThis.snap;}"
    ).unwrap();
    let script = r#"
        import assert from 'node:assert/strict';
        import {pathToFileURL} from 'node:url';
        const {read_length,read_index}=await import(pathToFileURL(process.argv[1]));
        const cases=JSON.parse(process.argv[2]),expected=JSON.parse(process.argv[3]);
        for(const [i,[indexed,length,index]] of cases.entries()){
            const items=Array.from({length:Math.max(length,0)},(_,i)=>({id:i+23,done:false,title:String(i)}));
            globalThis.snap=length<0?null:{value:{items}};
            const read=indexed?()=>read_index(index):read_length;
            if(expected[i]==='bounds')assert.throws(read,{name:'Error',message:'Rust panic'});
            else assert.deepEqual(read(),{tasks:[],next_id:Number(expected[i]),filter:1});
        }
        for(const read of [read_length,()=>read_index(1)]){
            const cause=new TypeError('length getter');
            const trace=[];
            snap={get value(){trace.push('value');return {get items(){
                trace.push('items');
                return new Proxy([],{get(_array,key){trace.push(key);throw cause;}});
            }};}};
            assert.throws(read,error=>error===cause);
            assert.deepEqual(trace,['value','items','length']);
        }
        const cause=new RangeError('element getter');
        snap={value:{items:new Proxy([],{get(_array,key){if(key==='length')return 3;throw cause;}})}};
        assert.throws(()=>read_index(1),error=>error===cause);
    "#;
    let child = Command::new("node")
        .args(["--input-type=module", "--eval", script])
        .arg(output)
        .arg(serde_json::to_string(&ROWS).unwrap())
        .arg(serde_json::to_string(expected).unwrap())
        .output()
        .unwrap();
    assert!(
        child.status.success(),
        "{}",
        String::from_utf8_lossy(&child.stderr)
    );
}

fn declarations(doc: &mut Json) -> &mut Vec<Json> {
    doc["translated"]["fun_decls"].as_array_mut().unwrap()
}
fn last_name(value: &Json) -> Option<&str> {
    value["item_meta"]["name"]["Untagged"]["elem"]["Ident"][0].as_str()
}
fn caller(doc: &mut Json) -> &mut Vec<Json> {
    declarations(doc)
        .iter_mut()
        .filter_map(|slot| slot.get_mut("Ok"))
        .find(|value| last_name(value) == Some("occupied_length"))
        .unwrap()["body"]["Structured"]["body"]["statements"]
        .as_array_mut()
        .unwrap()
}

#[test]
#[ignore = "requires pinned Charon host/wasm32 and native fixture extracts"]
fn closed_wire_observations_retire_an_unborrowed_occupied_model() {
    let stage = std::path::PathBuf::from(std::env::var_os("LLBC_MODEL_CLEANUP_FIXTURE").unwrap());
    let native = Command::new(stage.join("native")).output().unwrap();
    assert!(native.status.success() && native.stderr.is_empty());
    let rows = String::from_utf8(native.stdout).unwrap();
    let rows = rows.lines().collect::<Vec<_>>();
    assert_eq!(
        rows,
        [
            "7", "0", "3", "128", "7", "bounds", "25", "bounds", "bounds"
        ]
    );
    for (profile, file) in [
        (PointerWidth::Bits64, "host.llbc"),
        (PointerWidth::Bits32, "wasm32.llbc"),
    ] {
        let doc: Json = serde_json::from_slice(&fs::read(stage.join(file)).unwrap()).unwrap();
        verify(&doc, profile, &rows, &stage);
        type Control = (&'static str, fn(&mut Json));
        let controls: &[Control] = &[
            (
                "wire release requires exact generated drop instantiation",
                |d| {
                    caller(d)[7]["kind"]["Call"]["on_unwind"]["statements"][0]["kind"]["Drop"]["fn_ptr"]
                        ["generics"]["regions"][0]["Body"] = json!(99999);
                },
            ),
            (
                "private wire cleanup requires one generated drop followed by known storage ends and resume",
                |d| {
                    let edge = caller(d)[7]["kind"]["Call"]["on_unwind"]["statements"]
                        .as_array_mut()
                        .unwrap();
                    edge.insert(1, edge[0].clone());
                },
            ),
            ("known empty Option cleanup termination mismatch", |d| {
                caller(d)[7]["kind"]["Call"]["on_unwind"]["statements"][0]["kind"]["Drop"]["on_unwind"]
                    ["statements"][0]["kind"] = json!("UndefinedBehavior");
            }),
            ("wire Vec::len refuses unwind effects", |d| {
                let body = caller(d);
                let dead = body.remove(13);
                body.insert(4, dead);
            }),
            ("unexpected generated wire drop body", |d| {
                let glue=caller(d)[7]["kind"]["Call"]["on_unwind"]["statements"][0]["kind"]["Drop"]["fn_ptr"]["kind"]["Fun"].clone();
                let decl = declarations(d)
                    .iter_mut()
                    .filter_map(|slot| slot.get_mut("Ok"))
                    .find(|f| f["def_id"] == glue)
                    .unwrap();
                decl["body"]["Structured"]["body"]["statements"][1]["kind"]["Drop"]["place"]["kind"]
                    ["Projection"][1]["Field"][1] = json!(1);
            }),
        ];
        for (expected, modify) in controls {
            let mut forged = doc.clone();
            modify(&mut forged);
            assert_ne!(forged, doc);
            assert_eq!(compile(&forged).err().as_deref(), Some(*expected));
        }
    }
}

#[test]
#[ignore = "requires the exact retained TodoMVC LLBC"]
fn retained_restore_retires_its_live_private_accumulator_on_wire_exceptions() {
    let file = std::env::var_os("LLBC_MODEL_CLEANUP_RESTORE").unwrap();
    let source: l::Source = serde_json::from_slice(&fs::read(file).unwrap()).unwrap();
    assert!(!source.has_errors);
    assert_eq!(source.charon_version, "0.1.343");
    assert_eq!(source.translated.preset, "Aeneas");
    let option = l::option_schema::identify(&source).unwrap();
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
    let mut records = super::RecordContext {
        vectors: super::vectors::Intrinsics::identify(&source).unwrap(),
        enums: super::fieldless_enums::Enums::identify(&source),
        owned_text: super::owned_text::Intrinsics::identify(&source).unwrap(),
        option_drops: super::optional_drops::Intrinsics::identify(&source, option).unwrap(),
        wire_scope: true,
        wire_records: std::collections::BTreeSet::from([snapshot.def_id]),
        ..super::RecordContext::default()
    };
    records.wire_releases = crate::scalar_core::wire_drop::Releases::identify(&source, &records);
    let raw = &restore.body["Structured"];
    let retained = &raw["body"]["statements"][8]["kind"]["Switch"]["branches"][1]["statements"][6]
        ["kind"]["Switch"]["branches"][1]["statements"][12]["kind"]["Loop"]["statements"];
    let region_count = raw["bound_body_regions"].as_u64().unwrap();
    for (site, function) in [(9, 159), (24, 170)] {
        let call = &retained[site]["kind"]["Call"];
        assert_eq!(call["call"]["func"]["Regular"]["kind"]["Fun"], function);
        let drop = &call["on_unwind"]["statements"][0]["kind"]["Drop"];
        assert_eq!(drop["place"]["kind"]["Local"], 7);
        let consumed: l::Place = serde_json::from_value(drop["place"].clone()).unwrap();
        let l::Type::Adt(owned) = consumed.ty.get() else {
            panic!("occupied Model");
        };
        assert!(
            records
                .wire_releases
                .accepts(owned, &drop["fn_ptr"], &drop["kind"], region_count)
                .unwrap()
        );
    }
    let l::Body::Structured(body) = serde_json::from_value(restore.body.clone()).unwrap() else {
        panic!("structured restore")
    };
    // These witnesses cover the original lazy accesses and one occupied
    // Model cleanup. They do not authorize the projected append.
    let loan = super::vectors::index::check_loans_independently(&body, &restore.body, &records)
        .expect("exact retained index and element uses");
    assert!(loan.element_type(15).is_some());
    assert_eq!(loan.element_type(15), loan.element_type(16));
    let text = super::owned_text::view::Plan::build(&body, &restore.body, &records, &loan)
        .expect("exact retained conditional String view");
    assert!(text.loans.contains(&23));
    super::vectors::index::Plan::build(&body, &restore.body, &records)
        .expect("occupied private Model on the original wire index unwind");
    let wire =
        crate::scalar_core::wire_drop::Cleanup::build(&body, &restore.body, &records).unwrap();
    fn sites<'a>(
        body: &'a l::Block,
        original: &Json,
        output: &mut std::collections::BTreeMap<u64, &'a l::Statement>,
    ) {
        for (statement, raw) in body
            .statements
            .iter()
            .zip(original["statements"].as_array().unwrap())
        {
            output.insert(raw["id"].as_u64().unwrap(), statement);
            match &statement.kind {
                l::StatementKind::Switch(switch) => {
                    for (index, branch) in switch.branches.iter().enumerate() {
                        sites(branch, &raw["kind"]["Switch"]["branches"][index], output);
                    }
                }
                l::StatementKind::Loop(block) => sites(block, &raw["kind"]["Loop"], output),
                _ => {}
            }
        }
    }
    let mut authenticated = std::collections::BTreeMap::new();
    sites(
        &body.body,
        &restore.body["Structured"]["body"],
        &mut authenticated,
    );
    assert_eq!(wire.owned_member_move(authenticated[&3418]), Some(37));
    let cleanup = super::optional_drops::Plan::build(&body, &restore.body, &records, None).unwrap();
    fn collect<'a>(
        block: &'a l::Block,
        calls: &mut Vec<&'a l::CallStatement>,
        reservations: &mut Vec<&'a l::Statement>,
    ) {
        for statement in &block.statements {
            match &statement.kind {
                l::StatementKind::Call(call) => calls.push(call),
                l::StatementKind::Assign(_, l::Rvalue::Ref(borrow))
                    if matches!(borrow.kind, l::BorrowKind::TwoPhaseMut) =>
                {
                    reservations.push(statement);
                }
                l::StatementKind::Switch(switch) => {
                    for branch in &switch.branches {
                        collect(branch, calls, reservations);
                    }
                }
                l::StatementKind::Loop(block) => collect(block, calls, reservations),
                _ => {}
            }
        }
    }
    let mut calls = vec![];
    let mut reservations = vec![];
    collect(&body.body, &mut calls, &mut reservations);
    let [reservation] = reservations.as_slice() else {
        panic!("single original projected reservation");
    };
    let mut checked = vec![];
    let mut observations = vec![];
    for call in calls {
        let l::Function::Regular(target) = &call.call.func;
        let l::FunctionKind::Fun(id) = target.kind;
        if matches!(id, 159 | 170) && wire.certified(&call.on_unwind).unwrap() {
            observations.push(id);
        }
        if id == 156 {
            assert_eq!(wire.loop_push(reservation), Some(std::ptr::from_ref(call)));
        }
        if cleanup.call_has_elidable_cleanup(call) {
            checked.push(id);
        }
    }
    assert_eq!(observations, [159, 170]);
    assert_eq!(checked, [143, 166, 167, 165, 156, 113]);
    let (_, quiet_drops) = wire.into_quiet_sites();
    for id in [3284, 3433, 3494] {
        assert!(
            quiet_drops.contains(&std::ptr::from_ref(authenticated[&id])),
            "drop s{id}"
        );
    }

    const LOOP: &str = concat!(
        "/Structured/body/statements/8/kind/Switch/branches/1/statements/6",
        "/kind/Switch/branches/1/statements/12/kind/Loop/statements"
    );
    const REFUSAL: &str = "wire Vec::index refuses unwind effects";
    const APPEND_RELEASE: &str =
        "private loop append requires ordered allocation-only element and owner cleanup";
    type Control = (&'static str, fn(&mut Vec<Json>));
    fn row(rows: &mut [Json], id: u64) -> &mut Json {
        rows.iter_mut().find(|row| row["id"] == id).unwrap()
    }
    fn dropped_model(rows: &mut [Json]) -> &mut Json {
        &mut row(rows, 3311)["kind"]["Call"]["on_unwind"]["statements"][0]["kind"]["Drop"]
    }
    let controls: &[Control] = &[
        (REFUSAL, |rows| {
            dropped_model(rows)["place"]["kind"]["Local"] = json!(0);
        }),
        (REFUSAL, |rows| {
            let backedge = rows.iter().position(|row| row["id"] == 3467).unwrap();
            rows.insert(backedge, json!({"id":7000,"kind":{"StorageDead":7}}));
        }),
        (REFUSAL, |rows| {
            let destination = &mut row(rows, 3398)["kind"]["Assign"][1]["Ref"]["place"];
            destination["kind"]["Projection"][1]["Field"][1] = json!(1);
        }),
        (REFUSAL, |rows| {
            row(rows, 3398)["kind"]["Assign"][1]["Ref"]["kind"] = json!("Shared");
        }),
        (REFUSAL, |rows| {
            row(rows, 3451)["kind"]["Call"]["call"]["func"]["Regular"]["kind"]["Fun"] = json!(7000);
        }),
        (REFUSAL, |rows| {
            let insert = rows.iter().position(|row| row["id"] == 3454).unwrap();
            rows.insert(insert, json!({"id":7000,"kind":{"StorageLive":33}}));
            rows.swap(insert, insert - 1);
        }),
        (
            "wire release requires exact generated drop instantiation",
            |rows| {
                dropped_model(rows)["fn_ptr"]["kind"]["Fun"] = json!(7000);
            },
        ),
        (
            "private loop wire cleanup requires identical ordered storage ends",
            |rows| {
                dropped_model(rows)["on_unwind"]["statements"]
                    .as_array_mut()
                    .unwrap()
                    .swap(0, 1);
            },
        ),
        ("known empty Option cleanup termination mismatch", |rows| {
            dropped_model(rows)["on_unwind"]["statements"][2]["kind"]["UnwindTerminate"][1]["id"] =
                json!(7000);
        }),
        (APPEND_RELEASE, |rows| {
            row(rows, 3451)["kind"]["Call"]["on_unwind"]["statements"]
                .as_array_mut()
                .unwrap()
                .swap(0, 1);
        }),
        (APPEND_RELEASE, |rows| {
            row(rows, 3433)["kind"]["Drop"]["on_unwind"]["statements"]
                .as_array_mut()
                .unwrap()
                .swap(0, 1);
        }),
        (APPEND_RELEASE, |rows| {
            row(rows, 3416)["kind"]["Call"]["call"]["func"]["Regular"]["kind"]["Fun"] = json!(7000);
        }),
        (APPEND_RELEASE, |rows| {
            let drop = rows.iter().position(|row| row["id"] == 3433).unwrap();
            rows.insert(drop, json!({"id":7000,"kind":{"StorageDead":34}}));
        }),
        (APPEND_RELEASE, |rows| {
            rows.retain(|row| row["id"] != 3452);
        }),
        (
            "wire release requires exact generated drop instantiation",
            |rows| {
                row(rows, 3433)["kind"]["Drop"]["fn_ptr"]["kind"]["Fun"] = json!(7000);
            },
        ),
    ];
    for (index, (diagnostic, change)) in controls.iter().enumerate() {
        let mut original = restore.body.clone();
        change(original.pointer_mut(LOOP).unwrap().as_array_mut().unwrap());
        let l::Body::Structured(body) = serde_json::from_value(original.clone()).unwrap() else {
            panic!("structured restore control");
        };
        assert_eq!(
            super::vectors::index::Plan::build(&body, &original, &records)
                .err()
                .as_deref(),
            Some(*diagnostic)
        );
        if (1..6).contains(&index) {
            let wire =
                crate::scalar_core::wire_drop::Cleanup::build(&body, &original, &records).unwrap();
            let mut reservations = vec![];
            collect(&body.body, &mut vec![], &mut reservations);
            assert!(
                reservations
                    .iter()
                    .all(|reservation| wire.loop_push(reservation).is_none())
            );
        }
    }

    for lost in [3284, 3494] {
        let mut original = restore.body.clone();
        let loop_rows = original.pointer_mut(LOOP).unwrap().as_array_mut().unwrap();
        if lost == 3284 {
            let branch = &mut row(loop_rows, 3290)["kind"]["Switch"]["branches"][1]["statements"];
            row(branch.as_array_mut().unwrap(), 3277)["kind"]["Assign"][1]["Use"][1] = json!("No");
        } else {
            let branches = row(loop_rows, 3357)["kind"]["Switch"]["branches"]
                .as_array_mut()
                .unwrap();
            let branch = branches
                .iter_mut()
                .find_map(|branch| {
                    let statements = branch["statements"].as_array_mut()?;
                    let exit = statements.iter().position(|row| row["id"] == 3356)?;
                    Some((statements, exit))
                })
                .unwrap();
            branch
                .0
                .insert(branch.1, json!({"id":7000,"kind":{"StorageDead":7}}));
        }
        let l::Body::Structured(body) = serde_json::from_value(original.clone()).unwrap() else {
            panic!("structured terminal cleanup control");
        };
        let wire =
            crate::scalar_core::wire_drop::Cleanup::build(&body, &original, &records).unwrap();
        let mut authenticated = std::collections::BTreeMap::new();
        sites(
            &body.body,
            &original["Structured"]["body"],
            &mut authenticated,
        );
        let (_, quiet_drops) = wire.into_quiet_sites();
        assert!(!quiet_drops.contains(&std::ptr::from_ref(authenticated[&lost])));
        assert!(quiet_drops.contains(&std::ptr::from_ref(authenticated[&3433])));
    }

    // A distinct branch can keep the loop invariant while a terminating
    // branch loses its owner between reservation and activation.
    let mut original = restore.body.clone();
    let loop_rows = original.pointer_mut(LOOP).unwrap().as_array_mut().unwrap();
    let branches = row(loop_rows, 3357)["kind"]["Switch"]["branches"]
        .as_array_mut()
        .unwrap();
    let other_backedge = branches
        .iter_mut()
        .find_map(|branch| {
            branch["statements"]
                .as_array_mut()?
                .iter_mut()
                .find(|row| row["id"] == 3356)
        })
        .unwrap();
    other_backedge["kind"] = json!({"Continue":0});
    let after_reservation = loop_rows.iter().position(|row| row["id"] == 3404).unwrap();
    loop_rows.insert(
        after_reservation,
        json!({"id":7000,"kind":{"StorageDead":7}}),
    );
    row(loop_rows, 3467)["kind"] = json!("Return");
    let l::Body::Structured(body) = serde_json::from_value(original.clone()).unwrap() else {
        panic!("structured activation control");
    };
    let wire = crate::scalar_core::wire_drop::Cleanup::build(&body, &original, &records).unwrap();
    let mut authenticated = std::collections::BTreeMap::new();
    sites(
        &body.body,
        &original["Structured"]["body"],
        &mut authenticated,
    );
    let l::StatementKind::Call(index) = &authenticated[&3311].kind else {
        panic!("wire index call");
    };
    assert!(wire.certified(&index.on_unwind).unwrap());
    assert!(
        wire.loop_push(authenticated[&3398]).is_none(),
        "owner was dead at activation"
    );
    assert!(wire.owned_member_move(authenticated[&3418]).is_none());
    let l::StatementKind::Call(append) = &authenticated[&3451].kind else {
        panic!("projected append");
    };
    let (quiet_calls, quiet_drops) = wire.into_quiet_sites();
    assert!(!quiet_calls.contains(&std::ptr::from_ref(append)));
    assert!(!quiet_drops.contains(&std::ptr::from_ref(authenticated[&3433])));
}
