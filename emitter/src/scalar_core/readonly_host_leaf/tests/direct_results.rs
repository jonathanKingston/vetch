use super::*;
use crate::scalar_core::owned_text;
use c::{FunctionId, HostCapabilityId, Type, Value as CoreValue, ValueId};
use std::{
    io::Write,
    process::{Command, Stdio},
};

const CASES: [(&str, &str, &str); 3] = [
    ("value", "dom_value", "text"),
    ("key", "dom_key", "text"),
    ("checked", "dom_checked", "bool"),
];
const WORD: Type = Type::UInt(c::UInt::U32);
const FIXTURE_BINDINGS: &[u8] = br#"{
    "imports":{"dom_value":["./test-host.mjs","dom_value"],"dom_key":["./test-host.mjs","dom_key"],"dom_checked":["./test-host.mjs","dom_checked"]},
    "host_signatures":{"dom_value":[["u32"],"text"],"dom_key":[["u32"],"text"],"dom_checked":[["u32"],"bool"]}
}"#;

fn manifest(roots: &[&str]) -> Vec<u8> {
    serde_json::to_vec(&json!({"roots":roots,"boundary":"checked_rust_scalars",
        "exports":roots.iter().enumerate().map(|(index,name)| json!({"name":name,"function":index})).collect::<Vec<_>>()
    })).unwrap()
}

fn ty(result: &str) -> Type {
    if result == "text" {
        Type::String
    } else {
        Type::Bool
    }
}

fn context<'a>(source: &'a l::Source, doc: &[u8], idl: &[u8]) -> RecordContext<'a> {
    let host_source = serde_json::from_slice(doc).unwrap();
    RecordContext {
        owned_text: owned_text::Intrinsics::identify(source).unwrap(),
        host_regions: llbc_host_capabilities::resolve(&host_source, idl)
            .unwrap()
            .into_iter()
            .map(|cap| (cap.declaration, cap.readonly_regions))
            .collect(),
        ..RecordContext::default()
    }
}

fn name_for_getter(slot: usize) -> String {
    format!("read_{}", CASES[slot].0)
}

fn shell(function: FunctionId, record: c::RecordId, result: Type) -> c::Function {
    use c::Operation::*;
    let v = ValueId;
    c::Function {
        parameters: vec![WORD],
        result,
        blocks: vec![c::Block {
            parameters: vec![(v(0), WORD)],
            instructions: [
                Record {
                    record,
                    fields: vec![v(0)],
                },
                RecordAllocate {
                    value: v(1),
                    access: c::RecordAccess::ReadOnly,
                },
                Call {
                    function,
                    arguments: vec![v(2)],
                },
            ]
            .into_iter()
            .enumerate()
            .map(|(i, operation)| c::Instruction {
                result: v(i + 1),
                operation,
            })
            .collect(),
            terminator: c::Terminator::Return(v(3)),
        }],
    }
}

fn leaf_unit(source: &l::Source, mut ctx: RecordContext<'_>) -> c::CompilationUnit {
    let mut hosts = Vec::new();
    let mut functions = Vec::new();
    let mut exports = Vec::new();
    for (index, (method, symbol, schema)) in CASES.into_iter().enumerate() {
        let leaf = check(source, named(source, method), &ctx).unwrap();
        let result = ty(schema);
        let record = *ctx.ids.entry(leaf.receiver).or_insert_with(|| {
            let record = c::RecordId(ctx.layouts.len());
            ctx.layouts.push(c::RecordLayout {
                fields: vec![c::RecordField {
                    name: "raw".into(),
                    ty: WORD,
                }],
            });
            record
        });
        let host = c::HostCapabilityId(index);
        hosts.push(c::HostCapability {
            name: symbol.into(),
            parameters: vec![WORD],
            result,
        });
        ctx.host_signatures.insert(
            leaf.host,
            host_calls::HostSignature {
                capability: host,
                parameters: vec![WORD],
                result,
            },
        );
        let sig = CallSignature {
            function: FunctionId(functions.len()),
            parameters: vec![Type::RecordRef {
                record,
                access: c::RecordAccess::ReadOnly,
            }],
            result,
        };
        let lowered = lower(&leaf, &sig, &ctx, &BTreeMap::new()).unwrap();
        assert!(matches!(lowered.blocks[0].instructions.as_slice(), [
            c::Instruction { operation: c::Operation::RecordRead {field:0,..},..},
            c::Instruction { operation: c::Operation::HostCall {capability,..}, result }
        ] if *capability==host && matches!(lowered.blocks[0].terminator, c::Terminator::Return(returned) if returned == *result)));
        functions.push(lowered);
        exports.push(c::Export {
            name: name_for_getter(index),
            function: FunctionId(functions.len()),
        });
        functions.push(shell(sig.function, record, result));

        // A borrowed Str capability or a different scalar at this binding must
        // never be confused with the witnessed Rust return type.
        ctx.host_signatures.get_mut(&leaf.host).unwrap().result =
            if schema == "text" { Type::Str } else { WORD };
        assert_eq!(
            lower(&leaf, &sig, &ctx, &BTreeMap::new()).err().as_deref(),
            Some("readonly leaf result does not match its signature")
        );
    }
    c::CompilationUnit::validate_with_hosts(
        functions,
        exports,
        c::Boundary::CheckedRustScalars,
        source.translated.pointer_width().unwrap(),
        ctx.layouts,
        vec![],
        hosts,
    )
    .unwrap()
}

fn returns(index: usize, raw: u32) -> CoreValue {
    match (index, raw) {
        (0 | 1, 0) => CoreValue::String("".into()),
        (0, _) => CoreValue::String("\0 e\u{301} 🚀 \n".into()),
        (1, _) => CoreValue::String("Enter🦀".into()),
        (2, 0) => CoreValue::Bool(false),
        (2, _) => CoreValue::Bool(true),
        _ => unreachable!(),
    }
}

const FAILURE: &str = "original mock DOM exception";
struct MockHost {
    raw: u32,
    seen: Vec<(String, Vec<CoreValue>)>,
    fail: Option<usize>,
    bad_type: bool,
}
impl c::Host for MockHost {
    fn call(
        &mut self,
        capability: &c::HostCapability,
        arguments: &[CoreValue],
    ) -> std::result::Result<CoreValue, c::HostFailure> {
        self.seen
            .push((capability.name.clone(), arguments.to_vec()));
        let index = CASES
            .iter()
            .position(|(_, symbol, _)| *symbol == capability.name)
            .unwrap();
        if Some(index) == self.fail {
            return Err(c::HostFailure {
                message: FAILURE.into(),
            });
        }
        Ok(if self.bad_type {
            CoreValue::Unit
        } else {
            returns(index, self.raw)
        })
    }
}

fn runtime(unit: &c::CompilationUnit) {
    let capability = |index: usize| {
        HostCapabilityId(
            unit.host_capabilities()
                .iter()
                .position(|cap| cap.name == CASES[index].1)
                .unwrap(),
        )
    };
    for raw in [0, u32::MAX] {
        let word = CoreValue::UInt {
            ty: c::UInt::U32,
            value: raw.into(),
        };
        for failure in [None, Some(0), Some(1), Some(2)] {
            let mut host = MockHost {
                raw,
                seen: vec![],
                fail: failure,
                bad_type: false,
            };
            let mut storage = unit.record_storage();
            let results = unit
                .exports()
                .iter()
                .map(|out| {
                    unit.execute_with_host(
                        out.function,
                        std::slice::from_ref(&word),
                        100,
                        &mut storage,
                        &mut host,
                    )
                })
                .collect::<std::result::Result<Vec<_>, _>>();
            if let Some(index) = failure {
                assert_eq!(
                    results,
                    Err(c::ExecutionError::HostFailure {
                        capability: capability(index),
                        error: c::HostFailure {
                            message: FAILURE.into()
                        },
                    })
                );
            } else {
                assert_eq!(
                    results,
                    Ok((0..3).map(|index| returns(index, raw)).collect())
                );
            }
            let expected = CASES[..failure.map_or(CASES.len(), |index| index + 1)]
                .iter()
                .map(|(_, symbol, _)| (symbol.to_string(), vec![word.clone()]))
                .collect::<Vec<_>>();
            assert_eq!(host.seen, expected);
        }
        for (index, export) in unit.exports().iter().enumerate() {
            let mut host = MockHost {
                raw,
                seen: vec![],
                fail: None,
                bad_type: true,
            };
            assert_eq!(
                unit.execute_with_host(
                    export.function,
                    std::slice::from_ref(&word),
                    100,
                    &mut unit.record_storage(),
                    &mut host
                ),
                Err(c::ExecutionError::HostResultShape(capability(index)))
            );
            assert_eq!(host.seen.len(), 1);
        }
    }
    let modules = unit
        .host_capabilities()
        .iter()
        .map(|cap| {
            format!(
                "data:text/javascript,export const {}=raw=>globalThis.getter('{}',raw)",
                cap.name, cap.name
            )
        })
        .collect::<Vec<_>>();
    let imports = unit
        .host_capabilities()
        .iter()
        .zip(&modules)
        .enumerate()
        .map(|(i, (host, specifier))| backend_js::HostImport {
            capability: HostCapabilityId(i),
            specifier,
            exported_name: &host.name,
        })
        .collect::<Vec<_>>();
    let program = backend_js::lower_unit_with_host_imports(unit, &imports).unwrap();
    let script = r#"
        import assert from 'node:assert/strict';
        let code='';
        for await (const chunk of process.stdin) code+=chunk;
        const app=await import('data:text/javascript,'+encodeURIComponent(code));
        const original=Object.freeze({kind:'original'});
        const calls=['dom_value','dom_key','dom_checked'];
        for (const raw of [0,4294967295]) {
            const expected=raw===0?['','',false]:['\0 e\u0301 🚀 \n','Enter🦀',true];
            for (const fail of [-1,0,1,2]) {
                const seen=[];
                globalThis.getter=(host,id)=>{
                    seen.push([host,id]);
                    const index=calls.indexOf(host);
                    if (fail===index) throw original;
                    return expected[index];
                };
                const run=()=>[app.read_value(raw),app.read_key(raw),app.read_checked(raw)];
                if (fail===-1) assert.deepEqual(run(),expected);
                else assert.throws(run,error=>error===original);
                assert.deepEqual(seen,calls.slice(0,fail===-1?3:fail+1).map(host=>[host,raw]));
            }
        }
    "#;
    let mut process = Command::new("node")
        .args(["--input-type=module", "-e", script])
        .stdin(Stdio::piped())
        .stderr(Stdio::piped())
        .spawn()
        .unwrap();
    process
        .stdin
        .take()
        .unwrap()
        .write_all(program.source().as_bytes())
        .unwrap();
    let result = process.wait_with_output().unwrap();
    assert!(
        result.status.success(),
        "{}",
        String::from_utf8_lossy(&result.stderr)
    );
}

fn observe(path: &Path, bindings: &[u8], is_actual: bool) {
    let bytes = fs::read(path).unwrap();
    let source: l::Source = serde_json::from_slice(&bytes).unwrap();
    let ctx = context(&source, &bytes, bindings);
    for (index, (method, symbol, schema)) in CASES.into_iter().enumerate() {
        let leaf = check(&source, named(&source, method), &ctx).unwrap();
        assert_eq!(leaf.host, named(&source, symbol).def_id);
        assert_eq!(leaf.arguments, vec![Input::ReceiverField(0)]);
        assert_eq!(
            leaf.result,
            if schema == "text" {
                Output::OwnedString
            } else {
                Output::ScalarBool
            }
        );
        if is_actual {
            assert_eq!(
                (named(&source, method).def_id, leaf.host),
                [(68, 44), (74, 47), (66, 42)][index]
            );
        }
    }
    source_controls(&bytes, &source, &ctx);
    if is_actual {
        let event = manifest(&["on_event"]);
        let (unit, targets) =
            llbc_emit_js::compilation::compile_hosted_llbc_external(&bytes, &event, bindings)
                .expect("the event root enrolls its checked dependencies without mount");
        assert_eq!(unit.exports()[0].name, "on_event");
        assert_eq!(targets.external.unwrap().roots, [FunctionId(0)]);

        let mut missing: Value = serde_json::from_slice(bindings).unwrap();
        for key in ["imports", "host_signatures"] {
            assert!(
                missing[key]
                    .as_object_mut()
                    .unwrap()
                    .remove("dom_focus")
                    .is_some()
            );
        }
        let refused = llbc_emit_js::compilation::compile_hosted_llbc_external(
            &bytes,
            &event,
            &serde_json::to_vec(&missing).unwrap(),
        )
        .err()
        .expect("the event root must have the original checked focus host");
        assert_eq!(refused, "unauthorized host symbol");
    }
    runtime(&leaf_unit(&source, ctx));
}

#[test]
#[ignore = "requires retained TodoMVC and freshly pinned native/Wasm direct DOM result LLBC"]
fn original_direct_string_and_bool_dom_results() {
    let path = std::env::var_os("LLBC_GETTER_ACTUAL").unwrap();
    let bindings = fs::read(std::env::var_os("LLBC_GETTER_BINDINGS").unwrap()).unwrap();
    observe(Path::new(&path), &bindings, true);
    let fixture = std::env::var_os("LLBC_GETTER_FIXTURE").unwrap();
    for file in ["host.llbc", "wasm32.llbc"] {
        observe(&Path::new(&fixture).join(file), FIXTURE_BINDINGS, false);
    }
}
fn raw_function(doc: &mut Value, id: l::Id) -> &mut Value {
    doc["translated"]["fun_decls"]
        .as_array_mut()
        .unwrap()
        .iter_mut()
        .filter_map(|slot| slot.get_mut("Ok"))
        .find(|decl| decl["def_id"] == id)
        .unwrap()
}

fn source_controls(bytes: &[u8], source: &l::Source, ctx: &RecordContext<'_>) {
    let raw: Value = serde_json::from_slice(bytes).unwrap();
    let getter = named(source, "value").def_id;
    let host = named(source, "dom_value").def_id;
    let bool_getter = named(source, "checked").def_id;
    let wrong_result = named(source, "dom_checked").signature["output"].clone();
    let fake_nominal = named(source, "value").signature["inputs"][0]["Untagged"]["Ref"][1].clone();
    for (mutation, expected) in [
        ("unapproved callee", "approved host declaration"),
        ("nonexternal callee", "original unlinked host declaration"),
        (
            "wrong host result",
            "owned String return place type mismatch",
        ),
        (
            "forged lookalike result",
            "owned String return place type mismatch",
        ),
        ("wrong destination", "place identity/type mismatch"),
        ("repeated host call", "result or argument scope escapes"),
        ("effectful unwind", "refuses call unwind effects"),
        ("missing argument end", "result or argument scope escapes"),
        ("unrelated Bool local", "readonly leaf type is unsupported"),
    ] {
        let mut altered = raw.clone();
        let selected = if mutation == "unrelated Bool local" {
            bool_getter
        } else {
            getter
        };
        match mutation {
            "nonexternal callee" => {
                raw_function(&mut altered, host)["item_meta"]["is_extern"] = json!(false)
            }
            "wrong host result" => {
                raw_function(&mut altered, host)["signature"]["output"] = wrong_result.clone()
            }
            "unrelated Bool local" => raw_function(&mut altered, bool_getter)["body"]["Structured"]
                ["locals"]["locals"]
                .as_array_mut()
                .unwrap()
                .push(json!({"index":77,"ty":wrong_result})),
            _ => {
                let decl = raw_function(&mut altered, getter);
                let body = &mut decl["body"]["Structured"];
                if mutation == "forged lookalike result" {
                    let place = body["locals"]["locals"]
                        .as_array_mut()
                        .unwrap()
                        .iter_mut()
                        .find(|slot| slot["index"] == 0)
                        .unwrap();
                    place["ty"] = fake_nominal.clone();
                } else {
                    let rows = body["body"]["statements"].as_array_mut().unwrap();
                    let index = rows
                        .iter()
                        .position(|stmt| stmt["kind"].get("Call").is_some())
                        .unwrap();
                    match mutation {
                        "unapproved callee" => {
                            rows[index]["kind"]["Call"]["call"]["func"]["Regular"]["kind"]["Fun"] =
                                json!(getter)
                        }
                        "wrong destination" => {
                            rows[index]["kind"]["Call"]["dest"]["kind"]["Local"] = json!(2)
                        }
                        "repeated host call" => rows.insert(index + 2, rows[index].clone()),
                        "effectful unwind" => {
                            rows[index]["kind"]["Call"]["on_unwind"]["statements"][0]["kind"] =
                                json!("UndefinedBehavior")
                        }
                        "missing argument end" => {
                            rows.remove(index + 2);
                        }
                        _ => unreachable!(),
                    }
                }
            }
        }
        let mutated: l::Source = serde_json::from_value(altered).unwrap();
        let decl = mutated
            .translated
            .fun_decls
            .iter()
            .flatten()
            .find(|d| d.def_id == selected)
            .unwrap();
        let refused = check(&mutated, decl, ctx).unwrap_err();
        assert!(
            refused.contains(expected),
            "{mutation}: expected {expected}, got {refused}"
        );
    }
}

fn caller_refusals(bytes: &[u8]) {
    let raw: Value = serde_json::from_slice(bytes).unwrap();
    let source: l::Source = serde_json::from_slice(bytes).unwrap();
    let caller = named(&source, "read_value").def_id;
    let manifest = manifest(&["read_value"]);
    let refuse = |input: &Value, diagnostic: &str| {
        let error = llbc_emit_js::compilation::compile_hosted_llbc_wire(
            &serde_json::to_vec(input).unwrap(),
            &manifest,
            FIXTURE_BINDINGS,
        )
        .err()
        .expect("caller mutation must refuse");
        assert!(
            error.contains(diagnostic),
            "expected {diagnostic}, found {error}"
        );
    };
    for (mutation, expected) in [
        (
            "overwrite",
            "owned String getter requires a vacant live local",
        ),
        ("reset", "cannot renew a live owned String getter result"),
        (
            "end",
            "cannot end storage for a live owned String getter result",
        ),
        (
            "unopened",
            "owned String getter requires a vacant live local",
        ),
        (
            "interrupt",
            "readonly argument requires an active writable reservation",
        ),
        ("cleanup", "nontrivial unwind effects"),
    ] {
        let mut edited = raw.clone();
        let rows = raw_function(&mut edited, caller)["body"]["Structured"]["body"]["statements"]
            .as_array_mut()
            .unwrap();
        let target = rows
            .iter()
            .position(|row| row["kind"].get("Call").is_some())
            .unwrap();
        match mutation {
            "overwrite" | "reset" | "end" => {
                let mut reuse = rows[target - 2..target + 2].to_vec();
                for (index, row) in reuse.iter_mut().enumerate() {
                    row["id"] = json!(20_000 + index);
                }
                if mutation == "end" {
                    reuse.insert(0, json!({"id": 31_000, "kind":{"StorageDead":0}}));
                } else if mutation == "reset" {
                    reuse.insert(0, json!({"id": 30_000, "kind":{"StorageLive":0}}));
                }
                rows.splice(target + 2..target + 2, reuse);
            }
            "unopened" => {
                rows.remove(0);
            }
            "interrupt" => rows.insert(target, json!({"id":40_000,"kind":{"StorageLive":3}})),
            "cleanup" => {
                rows[target]["kind"]["Call"]["on_unwind"]["statements"][0]["kind"] =
                    json!("UndefinedBehavior")
            }
            _ => unreachable!(),
        }
        refuse(&edited, expected);
    }
}

#[test]
#[ignore = "requires freshly pinned native and Wasm getter callers"]
fn fresh_direct_getter_callers() {
    let fixture = std::env::var_os("LLBC_GETTER_FIXTURE").unwrap();
    let roots = ["read_value", "read_key", "read_checked"];
    for file in ["host.llbc", "wasm32.llbc"] {
        let bytes = fs::read(Path::new(&fixture).join(file)).unwrap();
        let (unit, _) = llbc_emit_js::compilation::compile_hosted_llbc_wire(
            &bytes,
            &manifest(&roots),
            FIXTURE_BINDINGS,
        )
        .unwrap();
        runtime(&unit);
        caller_refusals(&bytes);
        assert!(
            llbc_emit_js::compilation::compile_hosted_llbc(
                &bytes,
                &manifest(&roots),
                FIXTURE_BINDINGS
            )
            .is_err()
        );

        let error = llbc_emit_js::compilation::compile_hosted_llbc_wire(
            &bytes,
            &manifest(&["read_value", "read_unwitnessed"]),
            FIXTURE_BINDINGS,
        )
        .err()
        .expect("a reachable authenticated getter must not admit an unrelated owned result");
        assert!(
            error.contains("ordinary storage String requires an authenticated getter destination"),
            "{error}"
        );
    }
}
