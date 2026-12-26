mod support;
use core_ir::{FunctionId, UInt, Value};
use llbc_emit_js::compilation;
use serde_json::{Value as Json, json};
fn uint() -> Json {
    json!({"Untagged":{"Scalar":{"Integer":{"Unsigned":"U32"}}}})
}
fn place(id: usize) -> Json {
    json!({"kind":{"Local":id},"ty":uint()})
}
fn statement(kind: Json) -> Json {
    json!({"kind":kind})
}
fn function(id: usize, name: &str, statements: Vec<Json>) -> Json {
    json!({"def_id":id,"item_meta":{"name":[{"Ident":["sample",0]},{"Ident":[name,0]}],"is_local":true,"is_extern":false,"lang_item":null,"attr_info":{"attributes":[],"inline":null,"public":true}},"generics":{},"src":"Normal","signature":{"is_variadic":false,"inputs":[uint()],"output":uint()},"body":{"Structured":{"locals":{"arg_count":1,"locals":[{"index":0,"name":null,"ty":uint()},{"index":1,"name":null,"ty":uint()}]},"body":{"statements":statements}}}})
}
fn call(id: usize) -> Json {
    statement(
        json!({"Call":{"call":{"func":{"Regular":{"kind":{"Fun":id},"generics":{}}},"args":[{"Copy":[place(1),null]}]},"dest":place(0),"on_unwind":{"statements":[statement(json!("UnwindResume"))]}}}),
    )
}
fn fixture() -> Json {
    json!({"charon_version":"0.1.343","translated":{"preset":"Aeneas","target_information":[{"key":"synthetic64","value":{"target_pointer_size":8}}],"fun_decls":[
        function(41,"root",vec![call(3),statement(json!("Return"))]),
        function(3,"helper",vec![statement(json!({"Assign":[place(0),{"Use":[{"Copy":[place(1),null]},null]}]})),statement(json!("Return"))])
    ],"type_decls":[],"global_decls":[]}})
}
fn compile(
    source: &Json,
    roots: &[&str],
    export: usize,
) -> Result<core_ir::CompilationUnit, String> {
    compilation::compile("llbc", &support::synthetic_llbc(source), &serde_json::to_vec(&json!({"roots":roots,"exports":[{"name":"run","function":export}],"boundary":"checked_rust_scalars"})).unwrap())
}
#[test]
fn sparse_declaration_ids_are_linked_without_exposing_dependencies() {
    let source = fixture();
    let unit = compile(&source, &["root"], 0).unwrap();
    assert_eq!(unit.functions().len(), 2);
    assert_eq!(unit.exports().len(), 1);
    let n = Value::UInt {
        ty: UInt::U32,
        value: 4294967295,
    };
    assert_eq!(
        unit.execute(FunctionId(0), std::slice::from_ref(&n), 100),
        Ok(n.clone())
    );
    // Selected roots always precede discovered dependencies, in manifest order.
    let unit = compile(&source, &["helper", "root"], 1).unwrap();
    assert_eq!(unit.functions().len(), 2);
    assert_eq!(
        unit.execute(FunctionId(1), std::slice::from_ref(&n), 100),
        Ok(n.clone())
    );
    assert!(
        compile(&source, &["root"], 1)
            .unwrap_err()
            .contains("selected root")
    );
    let generated = backend_js::lower_unit(&unit).unwrap();
    assert!(generated.source().contains("run"));
}
#[test]
fn self_calls_are_discovered_once_and_keep_the_explicit_fuel_policy() {
    let mut source = fixture();
    source["translated"]["fun_decls"][0]["body"]["Structured"]["body"]["statements"][0] = call(41);
    let unit = compile(&source, &["root"], 0).unwrap();
    assert_eq!(unit.functions().len(), 1);
    assert_eq!(
        unit.execute(
            FunctionId(0),
            &[Value::UInt {
                ty: UInt::U32,
                value: 0
            }],
            5000
        ),
        Err(core_ir::ExecutionError::StepLimit)
    );
}
#[test]
fn forged_identity_signatures_effects_and_external_dependencies_refuse() {
    for mutation in 0..14 {
        let mut s = fixture();
        match mutation {
            0 => s["translated"]["fun_decls"][1]["def_id"] = json!(41),
            1 => s["translated"]["fun_decls"][1]["item_meta"]["is_local"] = json!(false),
            2 => s["translated"]["fun_decls"][1]["item_meta"]["is_extern"] = json!(true),
            3 => s["translated"]["fun_decls"][1]["generics"] = json!({"types":["T"]}),
            4 => s["translated"]["fun_decls"][1]["signature"]["inputs"] = json!([]),
            5 => {
                s["translated"]["fun_decls"][1]["signature"]["output"] =
                    json!({"Untagged":{"Scalar":"Bool"}})
            }
            6 => s["translated"]["fun_decls"][1]["src"] = json!("TraitImpl"),
            n => {
                let c = &mut s["translated"]["fun_decls"][0]["body"]["Structured"]["body"]["statements"]
                    [0]["kind"]["Call"];
                match n {
                    7 => c["call"]["func"]["Regular"]["kind"]["Fun"] = json!(999),
                    8 => c["on_unwind"]["statements"] = json!([]),
                    9 => {
                        c["on_unwind"]["statements"] = json!([
                            statement(
                                json!({"Assign":[place(0),{"Use":[{"Copy":[place(1),null]},null]}]})
                            ),
                            statement(json!("UnwindResume"))
                        ])
                    }
                    10 => c["call"]["func"]["Regular"]["generics"] = json!({"types":["T"]}),
                    12 => c["call"]["args"] = json!([]),
                    13 => c["dest"] = place(99),
                    _ => {
                        c["on_unwind"]["statements"] = json!([
                            statement(json!({"StorageDead":99})),
                            statement(json!("UnwindResume"))
                        ])
                    }
                }
            }
        }
        assert!(
            compile(&s, &["root"], 0).is_err(),
            "accepted mutation {mutation}"
        );
    }
}

#[test]
fn reachable_function_budget_counts_each_dependency_once() {
    let mut source = fixture();
    let identity = source["translated"]["fun_decls"][1].clone();
    let mut declarations = Vec::new();
    for i in 0..256 {
        let id = 1000 + i;
        let mut declaration = if i == 255 {
            identity.clone()
        } else {
            function(
                id,
                &format!("f_{i}"),
                vec![call(id + 1), statement(json!("Return"))],
            )
        };
        declaration["def_id"] = json!(id);
        declarations.push(declaration);
    }
    source["translated"]["fun_decls"] = json!(declarations);
    let unit = compile(&source, &["f_0"], 0).unwrap();
    assert_eq!(unit.functions().len(), 256);
    let n = Value::UInt {
        ty: UInt::U32,
        value: 7,
    };
    assert_eq!(
        unit.execute(FunctionId(0), std::slice::from_ref(&n), 2000),
        Ok(n.clone())
    );
    let mut extra = identity;
    extra["def_id"] = json!(1256);
    source["translated"]["fun_decls"]
        .as_array_mut()
        .unwrap()
        .push(extra);
    // Unselected bodies do not count against the reachable graph's budget.
    assert!(compile(&source, &["f_0"], 0).is_ok());
    source["translated"]["fun_decls"][255] =
        function(1255, "tail", vec![call(1256), statement(json!("Return"))]);
    assert!(
        compile(&source, &["f_0"], 0)
            .unwrap_err()
            .contains("function budget")
    );
}

// Synthetic LLBC admission fixtures: a call after two returning branches is
// structurally present but removed by CPS lowering. It still needs validation.
fn both_returning_branches() -> Json {
    let mut source = fixture();
    let returned = vec![
        statement(json!({"Assign":[place(0),{"Use":[{"Copy":[place(1),null]},null]}]})),
        statement(json!("Return")),
    ];
    let boolean = json!({"Untagged":{"Scalar":"Bool"}});
    let tag = json!({"Untagged":{"kind":{"Bool":true},"ty":boolean}});
    let subject = json!({"Const":tag});
    source["translated"]["fun_decls"][0]["body"]["Structured"]["body"]["statements"] = json!([
        statement(
            json!({"Switch":{"data":{"scrutinee":{"Value":subject},"branches":[[tag,0]],"fallback":1},"branches":[{"statements":returned},{"statements":returned}]}})
        ),
        call(3),
        statement(json!("Return")),
    ]);
    source
}
fn source_call(source: &mut Json) -> &mut Json {
    &mut source["translated"]["fun_decls"][0]["body"]["Structured"]["body"]["statements"]
        .as_array_mut()
        .unwrap()
        .iter_mut()
        .find(|s| s["kind"].get("Call").is_some())
        .unwrap()["kind"]["Call"]
}
#[test]
fn calls_in_dead_cps_suffixes_still_use_actual_source_signatures() {
    for dead in [false, true] {
        for mutation in 0..8 {
            let mut source = if dead {
                both_returning_branches()
            } else {
                fixture()
            };
            let call = source_call(&mut source);
            match mutation {
                0 => call["call"]["args"] = json!([]),
                1 => {
                    call["call"]["args"] = json!([{"Const":{"Untagged":{"kind":{"Bool":true},"ty":{"Untagged":{"Scalar":"Bool"}}}}}])
                }
                2 => call["dest"] = place(99),
                3 => call["dest"]["ty"] = json!({"Untagged":{"Scalar":"Bool"}}),
                4 => {
                    call["on_unwind"]["statements"] = json!([
                        statement(json!({"StorageDead":99})),
                        statement(json!("UnwindResume"))
                    ])
                }
                5 => call["call"]["args"] = json!([{"Copy":[place(99),null]}]),
                6 => {
                    call["call"]["args"][0]["Copy"][0]["ty"] = json!({"Untagged":{"Scalar":"Bool"}})
                }
                _ => {
                    call["call"]["args"] = json!([{"Const":{"Untagged":{"kind":{"Integer":{"Unsigned":["U32","4294967296"]}},"ty":uint()}}}])
                }
            }
            assert!(
                compile(&source, &["root"], 0).is_err(),
                "dead={dead}, mutation={mutation}"
            );
        }
    }
    // A valid suffix stays admitted and does not execute; its syntactically
    // referenced helper is still discovered and checked in the closed table.
    let unit = compile(&both_returning_branches(), &["root"], 0).unwrap();
    assert_eq!(unit.functions().len(), 2);
    let value = Value::UInt {
        ty: UInt::U32,
        value: 7,
    };
    assert_eq!(
        unit.execute(FunctionId(0), std::slice::from_ref(&value), 100),
        Ok(value)
    );
    assert!(unit.functions()[0].ir().blocks.iter().all(|b| {
        b.instructions
            .iter()
            .all(|i| !matches!(i.operation, core_ir::Operation::Call { .. }))
    }));
}
#[test]
fn source_call_preflight_uses_the_callees_parameter_and_result_types() {
    for dead in [false, true] {
        let mut source = if dead {
            both_returning_branches()
        } else {
            fixture()
        };
        let helper = &mut source["translated"]["fun_decls"][1];
        let boolean = json!({"Untagged":{"Scalar":"Bool"}});
        helper["signature"]["inputs"] = json!([boolean]);
        helper["body"]["Structured"]["locals"]["locals"][1]["ty"] = boolean.clone();
        helper["body"]["Structured"]["body"]["statements"][0]["kind"]["Assign"][1] = json!({"Use":[{"Const":{"Untagged":{"kind":{"Integer":{"Unsigned":["U32","7"]}},"ty":uint()}}},null]});
        assert!(
            compile(&source, &["root"], 0)
                .unwrap_err()
                .contains("call argument type")
        );

        let mut source = if dead {
            both_returning_branches()
        } else {
            fixture()
        };
        let helper = &mut source["translated"]["fun_decls"][1];
        helper["signature"]["output"] = boolean.clone();
        helper["body"]["Structured"]["locals"]["locals"][0]["ty"] = boolean.clone();
        helper["body"]["Structured"]["body"]["statements"][0] = statement(
            json!({"Assign":[{"kind":{"Local":0},"ty":boolean},{"Use":[{"Const":{"Untagged":{"kind":{"Bool":true},"ty":boolean}}},null]}]}),
        );
        assert!(
            compile(&source, &["root"], 0)
                .unwrap_err()
                .contains("destination/result")
        );
    }
}
#[test]
fn synthetic_call_preflight_never_initializes_real_source_locals() {
    for killed in [false, true] {
        let mut source = fixture();
        if killed {
            source["translated"]["fun_decls"][0]["body"]["Structured"]["body"]["statements"]
                .as_array_mut()
                .unwrap()
                .insert(0, statement(json!({"StorageDead":1})));
        } else {
            source_call(&mut source)["call"]["args"] = json!([{"Copy":[place(0),null]}]);
        }
        let error = compile(&source, &["root"], 0).unwrap_err();
        assert!(
            error.contains("uninitialized record/scalar local"),
            "{error}"
        );
    }
    // Known unwind markers do not require their slots to be initialized.
    let mut source = fixture();
    source_call(&mut source)["on_unwind"]["statements"] = json!([
        statement(json!({"StorageDead":0})),
        statement(json!("UnwindResume"))
    ]);
    assert!(compile(&source, &["root"], 0).is_ok());
}

#[test]
fn discarded_preflight_keeps_existing_call_ir_and_generated_bytes() {
    use core_ir::{
        Block, Boundary, CompilationUnit, Export, Function, Instruction, Operation, PointerWidth,
        Terminator, Type, ValueId,
    };
    let mut source = fixture();
    source_call(&mut source)["call"]["args"] =
        json!([{"Const":{"Untagged":{"kind":{"Integer":{"Unsigned":["U32","7"]}},"ty":uint()}}}]);
    let observed = compile(&source, &["root"], 0).unwrap();
    let instructions = &observed.functions()[0].ir().blocks[0].instructions;
    assert_eq!(instructions.len(), 2);
    assert_eq!(instructions[0].result, ValueId(1));
    assert_eq!(instructions[1].result, ValueId(2));
    // The original source lowering has an argument, literal, call and return;
    // the helper has an argument, copy and return. Construct that independent
    // baseline Core fixture and compare the complete generated module bytes.
    let ty = Type::UInt(UInt::U32);
    let function = |instructions, returned| Function {
        parameters: vec![ty],
        result: ty,
        blocks: vec![Block {
            parameters: vec![(ValueId(0), ty)],
            instructions,
            terminator: Terminator::Return(ValueId(returned)),
        }],
    };
    let baseline = CompilationUnit::validate(
        vec![
            function(
                vec![
                    Instruction {
                        result: ValueId(1),
                        operation: Operation::Literal(Value::UInt {
                            ty: UInt::U32,
                            value: 7,
                        }),
                    },
                    Instruction {
                        result: ValueId(2),
                        operation: Operation::Call {
                            function: FunctionId(1),
                            arguments: vec![ValueId(1)],
                        },
                    },
                ],
                2,
            ),
            function(
                vec![Instruction {
                    result: ValueId(1),
                    operation: Operation::Copy(ValueId(0)),
                }],
                1,
            ),
        ],
        vec![Export {
            name: "run".into(),
            function: FunctionId(0),
        }],
        Boundary::CheckedRustScalars,
        PointerWidth::Bits64,
    )
    .unwrap();
    assert_eq!(
        backend_js::lower_unit(&observed).unwrap().source(),
        backend_js::lower_unit(&baseline).unwrap().source()
    );
}
