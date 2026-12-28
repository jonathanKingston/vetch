mod support;
use core_ir::{FunctionId, Type, UInt, Value};
use llbc_emit_js::compilation;
use serde_json::{Value as Json, json};
fn u() -> Json {
    json!({"Untagged":{"Scalar":{"Integer":{"Unsigned":"U32"}}}})
}
fn b() -> Json {
    json!({"Untagged":{"Scalar":"Bool"}})
}
fn a(id: usize) -> Json {
    json!({"Untagged":{"Adt":{"id":id,"builtin":null,"generics":{}}}})
}
fn local(id: usize, ty: Json) -> Json {
    json!({"kind":{"Local":id},"ty":ty})
}
fn field(base: Json, index: usize, ty: Json) -> Json {
    json!({"kind":{"Projection":[base,{"Field":[null,index]}]},"ty":ty})
}
fn stmt(kind: Json) -> Json {
    json!({"kind":kind})
}
fn meta(name: &str) -> Json {
    json!({"name":[{"Ident":["module",0]},{"Ident":[name,0]}],"is_local":true,"is_extern":false,"lang_item":null,"attr_info":{"attributes":[],"inline":null,"public":true}})
}
fn fixture() -> Json {
    let count = field(field(local(4, a(5)), 0, a(41)), 0, u());
    json!({"charon_version":"0.1.343","translated":{"preset":"Aeneas","target_information":[{"key":"synthetic64","value":{"target_pointer_size":8}}],"trait_impls":[],"global_decls":[],"type_decls":[
     {"def_id":5,"item_meta":meta("Outer"),"generics":{},"kind":{"Struct":[{"name":"inner","ty":a(41)}]}},
     {"def_id":41,"item_meta":meta("Inner"),"generics":{},"kind":{"Struct":[{"name":"count","ty":u()},{"name":"enabled","ty":b()}]}}
    ],"fun_decls":[{"def_id":17,"item_meta":meta("root"),"src":"Normal","generics":{},"signature":{"is_variadic":false,"inputs":[u(),b()],"output":a(5)},"body":{"Structured":{"locals":{"arg_count":2,"locals":[
     {"index":0,"ty":a(5),"name":null},{"index":1,"ty":u(),"name":null},{"index":2,"ty":b(),"name":null},{"index":3,"ty":a(41),"name":null},{"index":4,"ty":a(5),"name":null}
    ]},"body":{"statements":[
     stmt(json!({"Assign":[local(3,a(41)),{"Aggregate":[{"Adt":[{"id":41,"builtin":null,"generics":{}},null,null]},[{"Copy":[local(1,u()),null]},{"Copy":[local(2,b()),null]}]]}]})),
     stmt(json!({"Assign":[local(4,a(5)),{"Aggregate":[{"Adt":[{"id":5,"builtin":null,"generics":{}},null,null]},[{"Move":local(3,a(41))}]]}]})),
     stmt(json!({"Assign":[count.clone(),{"BinaryOp":[{"Add":"Panic"},{"Copy":[count,null]},{"Const":{"Untagged":{"ty":u(),"kind":{"Integer":{"Unsigned":["U32","1"]}}}}}]}]})),
     stmt(json!({"Assign":[local(0,a(5)),{"Use":[{"Move":local(4,a(5))},null]}]})),stmt(json!("Return"))
    ]}}}}]}})
}
fn compile(source: &Json) -> Result<core_ir::CompilationUnit, String> {
    compilation::compile("llbc",&support::synthetic_llbc(source),br#"{"roots":["root"],"exports":[{"name":"run","function":0}],"boundary":"checked_rust_scalars"}"#)
}
#[test]
fn nested_field_update_uses_nominal_layouts_and_preserves_siblings() {
    let unit = compile(&fixture()).unwrap();
    assert_eq!(unit.records().len(), 2);
    let outer = match unit.functions()[0].ir().result {
        Type::Record(id) => id,
        _ => panic!("record result"),
    };
    let inner = match unit.records()[outer.0].fields[0].ty {
        Type::Record(id) => id,
        _ => panic!("nested record"),
    };
    let value = unit
        .execute(
            FunctionId(0),
            &[
                Value::UInt {
                    ty: UInt::U32,
                    value: 7,
                },
                Value::Bool(true),
            ],
            100,
        )
        .unwrap();
    assert_eq!(
        value,
        Value::record(
            outer,
            vec![Value::record(
                inner,
                vec![
                    Value::UInt {
                        ty: UInt::U32,
                        value: 8
                    },
                    Value::Bool(true)
                ]
            )]
        )
    );
    assert!(backend_js::lower_unit(&unit).is_ok());
}
#[test]
fn malformed_record_metadata_paths_and_unsupported_source_forms_refuse() {
    for mutation in 0..12 {
        let mut source = fixture();
        match mutation {
            0 => source["translated"]["type_decls"][1]["def_id"] = json!(5),
            1 => source["translated"]["type_decls"][1]["item_meta"]["is_local"] = json!(false),
            2 => source["translated"]["type_decls"][1]["generics"] = json!({"types":["T"]}),
            3 => source["translated"]["type_decls"][1]["kind"] = json!({"Enum":[]}),
            4 => {
                source["translated"]["type_decls"][1]["kind"]["Struct"][1]["name"] = json!("count")
            }
            5 => {
                source["translated"]["type_decls"][1]["kind"]["Struct"][0]["name"] =
                    json!("__proto__")
            }
            6 => source["translated"]["type_decls"][1]["kind"]["Struct"][0]["ty"] = a(999),
            7 => {
                source["translated"]["fun_decls"][0]["body"]["Structured"]["body"]["statements"]
                    [2]["kind"]["Assign"][0] = field(local(4, a(5)), 99, u())
            }
            8 => {
                source["translated"]["fun_decls"][0]["body"]["Structured"]["body"]["statements"]
                    [2]["kind"]["Assign"][0] = field(field(local(4, a(5)), 0, a(41)), 0, b())
            }
            9 => {
                source["translated"]["fun_decls"][0]["body"]["Structured"]["body"]["statements"]
                    [3]["kind"]["Assign"][1] = json!({"Use":[{"Copy":[local(4,a(5)),null]},null]})
            }
            10 => source["translated"]["type_decls"][1]["kind"]["Struct"][0]["ty"] = a(5),
            _ => {
                source["translated"]["type_decls"][1]["kind"]["Struct"][0]["ty"] =
                    json!({"Untagged":{"Ref":[null,a(5),"Mut"]}})
            }
        }
        assert!(compile(&source).is_err(), "accepted mutation {mutation}");
    }
}

#[test]
fn record_trait_metadata_is_not_erased_even_for_a_return_only_root() {
    let mut source = fixture();
    let mut method = source["translated"]["fun_decls"][0].clone();
    method["def_id"] = json!(99);
    method["src"] = json!({"TraitImpl":{"trait_ref":{"id":7,"generics":{"types":[a(41)]}},"reuses_default":false}});
    source["translated"]["fun_decls"]
        .as_array_mut()
        .unwrap()
        .push(method);
    assert!(
        compile(&source)
            .unwrap_err()
            .contains("trait implementations on admitted records")
    );
}

#[test]
fn reserved_property_names_do_not_use_binding_name_admission() {
    let mut source = fixture();
    source["translated"]["type_decls"][1]["kind"]["Struct"][0]["name"] = json!("type");
    source["translated"]["type_decls"][1]["kind"]["Struct"][1]["name"] = json!("default");
    let unit = compile(&source).unwrap();
    assert!(backend_js::lower_unit(&unit).is_ok());
    assert!(
        llbc_emit_js::declarations::emit(&unit)
            .unwrap()
            .contains("\"type\": number")
    );
}

// Synthetic schema/admission controls, not newly extracted Rust source cohorts.
fn statements(source: &mut Json) -> &mut Vec<Json> {
    source["translated"]["fun_decls"][0]["body"]["Structured"]["body"]["statements"]
        .as_array_mut()
        .unwrap()
}
fn after_returning_branches(mut source: Json, suffix: Json) -> Json {
    let original = statements(&mut source).clone();
    let returned = vec![original[3].clone(), stmt(json!("Return"))];
    let tag = json!({"Untagged":{"kind":{"Bool":true},"ty":b()}});
    let switch = stmt(
        json!({"Switch":{"data":{"scrutinee":{"Value":{"Copy":[local(2,b()),null]}},"branches":[[tag,0]],"fallback":1},"branches":[{"statements":returned},{"statements":returned}]}}),
    );
    *statements(&mut source) = vec![
        original[0].clone(),
        original[1].clone(),
        original[2].clone(),
        switch,
        suffix,
    ];
    source
}
#[test]
fn live_and_dead_record_aggregate_and_place_metadata_are_checked_identically() {
    for mutation in 0..10 {
        let original = fixture();
        let mut invalid =
            original["translated"]["fun_decls"][0]["body"]["Structured"]["body"]["statements"][0]
                .clone();
        match mutation {
            0 => invalid["kind"]["Assign"][1]["Aggregate"][0]["Adt"][0]["id"] = json!(999),
            1 => {
                invalid["kind"]["Assign"][1]["Aggregate"][0]["Adt"][0]["generics"] =
                    json!({"types":[u()]})
            }
            2 => invalid["kind"]["Assign"][1]["Aggregate"][0]["Adt"][0]["builtin"] = json!("Box"),
            3 => invalid["kind"]["Assign"][1]["Aggregate"][1] = json!([]),
            4 => {
                invalid["kind"]["Assign"][1]["Aggregate"][1][0] =
                    json!({"Copy":[local(2,b()),null]})
            }
            5 => invalid["kind"]["Assign"][0] = local(4, a(5)),
            6 => invalid["kind"]["Assign"][0] = field(local(4, a(5)), 99, a(41)),
            7 => invalid["kind"]["Assign"][0] = field(local(4, a(5)), 0, a(5)),
            8 => {
                invalid["kind"]["Assign"][1]["Aggregate"][1][0] =
                    json!({"Copy":[local(99,u()),null]})
            }
            _ => {
                invalid["kind"]["Assign"][1]["Aggregate"][1][0] =
                    json!({"Copy":[field(local(4,a(5)),99,u()),null]})
            }
        }
        let mut live = original.clone();
        statements(&mut live)[0] = invalid.clone();
        let live_error = compile(&live).unwrap_err();
        let dead_error = compile(&after_returning_branches(original, invalid)).unwrap_err();
        assert_eq!(live_error, dead_error, "mutation {mutation}");
    }
}
#[test]
fn preflight_does_not_initialize_live_locals_or_emit_dead_work() {
    let mut source = fixture();
    statements(&mut source).remove(0);
    assert!(compile(&source).unwrap_err().contains("uninitialized"));
    let mut source = fixture();
    statements(&mut source).insert(1, stmt(json!({"StorageDead":3})));
    assert!(compile(&source).unwrap_err().contains("uninitialized"));
    let original = fixture();
    let valid_dead =
        original["translated"]["fun_decls"][0]["body"]["Structured"]["body"]["statements"][0]
            .clone();
    let with_dead = after_returning_branches(original, valid_dead);
    let mut without_dead = with_dead.clone();
    statements(&mut without_dead).pop();
    let source = |s: &Json| {
        backend_js::lower_unit(&compile(s).unwrap())
            .unwrap()
            .source()
            .to_string()
    };
    assert_eq!(source(&with_dead), source(&without_dead));
    let mut after_return = fixture();
    statements(&mut after_return).push(stmt(json!({"StorageDead":99})));
    assert!(
        compile(&after_return)
            .unwrap_err()
            .contains("unknown storage local")
    );
    statements(&mut after_return).push(stmt(
        json!({"Assign":[local(3,a(41)),{"Use":[{"Move":local(3,a(41))},null]}]}),
    ));
    assert!(
        compile(&after_return)
            .unwrap_err()
            .contains("statement after LLBC return")
    );
}
fn implementation(self_type: Json) -> Json {
    json!({"def_id":70,"item_meta":meta("Implementation"),"generics":{},"src":"Normal","impl_trait":{"id":7,"generics":{"types":[self_type],"regions":[],"const_generics":[],"trait_refs":[]}},"methods":[]})
}
#[test]
fn selected_record_traits_refuse_without_any_retained_method() {
    for self_type in [
        a(41),
        json!({"Untagged":{"Ref":[null,a(41),"Shared"]}}),
        json!({"Untagged":{"TypeVar":{"Free":0}}}),
        json!({"Untagged":{"Adt":{"id":5,"builtin":null,"generics":{"types":[a(41)]}}}}),
    ] {
        for methods in [json!([]), json!([{"name":"opaque","function_id":999}])] {
            let mut source = fixture();
            let mut entry = implementation(self_type.clone());
            entry["methods"] = methods;
            source["translated"]["trait_impls"] = json!([entry]);
            assert!(compile(&source).is_err());
        }
    }
}
#[test]
fn trait_table_presence_shape_and_known_type_arguments_are_required() {
    for mutation in 0..14 {
        let mut source = fixture();
        let entry = implementation(u());
        source["translated"]["trait_impls"] = json!([entry]);
        match mutation {
            0 => {
                source["translated"]
                    .as_object_mut()
                    .unwrap()
                    .remove("trait_impls");
            }
            1 => source["translated"]["trait_impls"] = Json::Null,
            2 => source["translated"]["trait_impls"] = json!({}),
            3 => {
                source["translated"]["trait_impls"][0]
                    .as_object_mut()
                    .unwrap()
                    .remove("impl_trait");
            }
            4 => {
                source["translated"]["trait_impls"][0]
                    .as_object_mut()
                    .unwrap()
                    .remove("methods");
            }
            5 => source["translated"]["trait_impls"][0]["src"] = json!("Unknown"),
            6 => {
                source["translated"]["trait_impls"][0]["impl_trait"]["generics"]["types"] =
                    json!([])
            }
            7 => {
                source["translated"]["trait_impls"][0]["impl_trait"]["generics"]["types"] =
                    json!([a(999)])
            }
            8 => {
                source["translated"]["trait_impls"][0]["impl_trait"]["generics"]["types"] =
                    json!([{"Untagged":{"TypeVar":{"Free":"bad"}}}])
            }
            9 => {
                source["translated"]["trait_impls"][0]["impl_trait"]["generics"]["types"] =
                    json!([{"Untagged":{"Opaque":0}}])
            }
            10 => {
                source["translated"]["trait_impls"][0]["impl_trait"]["generics"]["unknown"] =
                    json!([])
            }
            11 => {
                let entry = source["translated"]["trait_impls"][0].clone();
                source["translated"]["trait_impls"]
                    .as_array_mut()
                    .unwrap()
                    .push(entry);
            }
            12 => source["translated"]["trait_impls"][0]["generics"] = json!({"types":["T"]}),
            _ => {
                source["translated"]["trait_impls"][0]["impl_trait"]["generics"]["types"] = json!([{"Untagged":{"Adt":{"id":41,"builtin":null,"generics":{"types":[{"Untagged":{"Unknown":0}}]}}}}])
            }
        }
        assert!(compile(&source).is_err(), "trait mutation {mutation}");
    }
}
#[test]
fn unrelated_trait_metadata_changes_no_generated_bytes_and_cannot_admit_source_typevars() {
    let source = fixture();
    let expected = backend_js::lower_unit(&compile(&source).unwrap())
        .unwrap()
        .source()
        .to_string();
    let mut unrelated = source.clone();
    unrelated["translated"]["trait_impls"] = json!([implementation(u())]);
    assert_eq!(
        expected,
        backend_js::lower_unit(&compile(&unrelated).unwrap())
            .unwrap()
            .source()
    );
    unrelated["translated"]["fun_decls"][0]["body"]["Structured"]["locals"]["locals"][3]["ty"] =
        json!({"Untagged":{"TypeVar":{"Free":0}}});
    assert!(compile(&unrelated).is_err());
}

// Synthetic integration fixture for the shared call/place validators. This is
// not a Rust extraction or a general reference/heap preservation claim.
fn record_field_call_fixture() -> Json {
    let mut source = fixture();
    source["translated"]["type_decls"][0]["kind"]["Struct"]
        .as_array_mut()
        .unwrap()
        .push(json!({"name":"saved","ty":u()}));
    source["translated"]["fun_decls"][0]["body"]["Structured"]["locals"]["locals"]
        .as_array_mut()
        .unwrap()
        .push(json!({"index":5,"ty":a(5),"name":null}));
    source["translated"]["fun_decls"][0]["body"]["Structured"]["locals"]["locals"]
        .as_array_mut()
        .unwrap()
        .push(json!({"index":6,"ty":a(41),"name":null}));
    let original = statements(&mut source).clone();
    let mut outer = original[1].clone();
    outer["kind"]["Assign"][1]["Aggregate"][1]
        .as_array_mut()
        .unwrap()
        .push(json!({"Const":{"Untagged":{"ty":u(),"kind":{"Integer":{"Unsigned":["U32","0"]}}}}}));
    let count = field(field(local(4, a(5)), 0, a(41)), 0, u());
    let saved_count = field(field(local(5, a(5)), 0, a(41)), 0, u());
    *statements(&mut source) = vec![
        original[0].clone(),
        outer,
        // Construct an independent owned snapshot from scalar fields. Whole
        // record Copy remains refused by the existing LLBC source subset.
        stmt(
            json!({"Assign":[local(6,a(41)),{"Aggregate":[{"Adt":[{"id":41,"builtin":null,"generics":{}},null,null]},[{"Copy":[count.clone(),null]},{"Copy":[field(field(local(4,a(5)),0,a(41)),1,b()),null]}]]}]}),
        ),
        stmt(
            json!({"Assign":[local(5,a(5)),{"Aggregate":[{"Adt":[{"id":5,"builtin":null,"generics":{}},null,null]},[{"Move":local(6,a(41))},{"Copy":[field(local(4,a(5)),1,u()),null]}]]}]}),
        ),
        stmt(
            json!({"Call":{"call":{"func":{"Regular":{"kind":{"Fun":23},"generics":{}}},"args":[{"Copy":[count.clone(),null]}]},"dest":count,"on_unwind":{"statements":[stmt(json!("UnwindResume"))]}}}),
        ),
        stmt(
            json!({"Assign":[field(local(4,a(5)),1,u()),{"Use":[{"Copy":[saved_count,null]},null]}]}),
        ),
        original[3].clone(),
        stmt(json!("Return")),
    ];
    source["translated"]["fun_decls"].as_array_mut().unwrap().push(json!({
        "def_id":23,"item_meta":meta("helper"),"src":"Normal","generics":{},
        "signature":{"is_variadic":false,"inputs":[u()],"output":u()},
        "body":{"Structured":{"locals":{"arg_count":1,"locals":[{"index":0,"ty":u(),"name":null},{"index":1,"ty":u(),"name":null}]},
        "body":{"statements":[stmt(json!({"Assign":[local(0,u()),{"BinaryOp":[{"Add":"Panic"},{"Copy":[local(1,u()),null]},{"Const":{"Untagged":{"ty":u(),"kind":{"Integer":{"Unsigned":["U32","1"]}}}}}]}]})),stmt(json!("Return"))]}}}
    }));
    source
}
#[test]
fn call_to_nested_record_field_preserves_siblings_and_saved_snapshot() {
    let unit = compile(&record_field_call_fixture()).unwrap();
    let result = unit
        .execute(
            FunctionId(0),
            &[
                Value::UInt {
                    ty: UInt::U32,
                    value: 7,
                },
                Value::Bool(true),
            ],
            100,
        )
        .unwrap();
    let Type::Record(outer) = unit.functions()[0].ir().result else {
        panic!("record result")
    };
    let Type::Record(inner) = unit.records()[outer.0].fields[0].ty else {
        panic!("nested record")
    };
    assert_eq!(
        result,
        Value::record(
            outer,
            vec![
                Value::record(
                    inner,
                    vec![
                        Value::UInt {
                            ty: UInt::U32,
                            value: 8
                        },
                        Value::Bool(true)
                    ]
                ),
                Value::UInt {
                    ty: UInt::U32,
                    value: 7
                }
            ]
        )
    );
    let module = backend_js::lower_unit(&unit).unwrap();
    let path = std::env::temp_dir().join(format!("record-field-call-{}.mjs", std::process::id()));
    std::fs::write(&path, module.source()).unwrap();
    let script = format!(
        "import assert from 'node:assert/strict';import * as m from {};assert.deepEqual(m.run(7,true),{{inner:{{count:8,enabled:true}},saved:7}});assert.throws(()=>m.run(4294967295,false),e=>e.constructor===Error&&e.message==='Rust panic');",
        serde_json::to_string(&path.to_string_lossy()).unwrap()
    );
    let output = std::process::Command::new("node")
        .args(["--input-type=module", "--eval", &script])
        .output()
        .unwrap();
    std::fs::remove_file(path).unwrap();
    assert!(
        output.status.success(),
        "{}{}",
        String::from_utf8_lossy(&output.stdout),
        String::from_utf8_lossy(&output.stderr)
    );
}
#[test]
fn field_call_trap_precedes_dependent_record_updates() {
    let unit = compile(&record_field_call_fixture()).unwrap();
    assert_eq!(
        unit.execute(
            FunctionId(0),
            &[
                Value::UInt {
                    ty: UInt::U32,
                    value: u64::from(u32::MAX)
                },
                Value::Bool(false)
            ],
            100
        ),
        Err(core_ir::ExecutionError::Trap(core_ir::Trap::Overflow))
    );
    let instructions = &unit.functions()[0].ir().blocks[0].instructions;
    let call = instructions
        .iter()
        .position(|i| matches!(i.operation, core_ir::Operation::Call { .. }))
        .unwrap();
    assert!(
        instructions[..call]
            .iter()
            .all(|i| !matches!(i.operation, core_ir::Operation::RecordUpdate { .. }))
    );
    assert!(
        instructions[call + 1..]
            .iter()
            .any(|i| matches!(i.operation, core_ir::Operation::RecordUpdate { .. }))
    );
}
#[test]
fn dead_field_call_paths_and_arity_are_checked_before_cps() {
    for mutation in 0..3 {
        let mut source = record_field_call_fixture();
        let original = statements(&mut source).clone();
        let returned = vec![original[6].clone(), stmt(json!("Return"))];
        let tag = json!({"Untagged":{"kind":{"Bool":true},"ty":b()}});
        let switch = stmt(
            json!({"Switch":{"data":{"scrutinee":{"Value":{"Copy":[local(2,b()),null]}},"branches":[[tag,0]],"fallback":1},"branches":[{"statements":returned},{"statements":returned}]}}),
        );
        let mut call = original[4].clone();
        match mutation {
            0 => call["kind"]["Call"]["call"]["args"] = json!([]),
            1 => call["kind"]["Call"]["dest"]["kind"]["Projection"][1]["Field"][1] = json!(99),
            _ => call["kind"]["Call"]["dest"]["ty"] = b(),
        }
        *statements(&mut source) = vec![
            original[0].clone(),
            original[1].clone(),
            original[2].clone(),
            original[3].clone(),
            switch,
            call,
            stmt(json!("Return")),
        ];
        assert!(
            compile(&source).is_err(),
            "dead field-call mutation {mutation}"
        );
        let body = std::mem::take(statements(&mut source));
        *statements(&mut source) = vec![stmt(json!({"Loop":{"statements":body}}))];
        assert!(
            compile(&source).is_err(),
            "CFG-dead field-call mutation {mutation}"
        );
    }
}
#[test]
fn live_field_call_requires_initialized_record_base() {
    let mut source = record_field_call_fixture();
    let original = statements(&mut source).clone();
    let mut call = original[4].clone();
    call["kind"]["Call"]["call"]["args"] = json!([{"Copy":[local(1,u()),null]}]);
    *statements(&mut source) = vec![
        original[0].clone(),
        call,
        original[6].clone(),
        stmt(json!("Return")),
    ];
    assert!(
        compile(&source)
            .unwrap_err()
            .contains("partial record initialization requires storage lowering")
    );
}

#[test]
fn known_alias_or_opaque_self_cannot_hide_a_selected_record() {
    for kind in [
        json!({"Alias":a(41)}),
        json!("Opaque"),
        json!({"Unknown":[]}),
        json!({"Struct":[],"Alias":a(41)}),
        json!({"Enum":[],"Unknown":[]}),
    ] {
        let mut source = fixture();
        source["translated"]["type_decls"]
            .as_array_mut()
            .unwrap()
            .push(json!({"def_id":91,"item_meta":meta("Alias"),"generics":{},"kind":kind}));
        source["translated"]["trait_impls"] = json!([implementation(a(91))]);
        assert!(
            compile(&source)
                .unwrap_err()
                .contains("alias or opaque nominal trait argument")
        );
    }
}

#[test]
fn selected_record_kind_rejects_mixed_constructor_metadata() {
    let mut source = fixture();
    source["translated"]["type_decls"][1]["kind"]["Alias"] = a(5);
    assert!(compile(&source).unwrap_err().contains("record shape"));
}

#[test]
fn cfg_field_calls_reuse_typed_calls_and_immutable_destination_writes() {
    let source = record_field_call_fixture();
    let expected = compile(&source).unwrap();
    let wrap = |mut input: Json| {
        let body = std::mem::take(statements(&mut input));
        *statements(&mut input) = vec![stmt(json!({"Loop":{"statements":body}}))];
        input
    };
    let unit = compile(&wrap(source.clone())).unwrap();
    for n in [7, u64::from(u32::MAX)] {
        let args = [
            Value::UInt {
                ty: UInt::U32,
                value: n,
            },
            Value::Bool(true),
        ];
        assert_eq!(
            unit.execute(FunctionId(0), &args, 1000),
            expected.execute(FunctionId(0), &args, 1000)
        );
    }
    for mutation in 0..3 {
        let mut invalid = source.clone();
        match mutation {
            0 => statements(&mut invalid)[4]["kind"]["Call"]["call"]["args"] = json!([]),
            1 => {
                statements(&mut invalid)[4]["kind"]["Call"]["dest"]["kind"]["Projection"][1]["Field"]
                    [1] = json!(99)
            }
            _ => {
                statements(&mut invalid).remove(1);
            }
        }
        assert!(
            compile(&wrap(invalid)).is_err(),
            "CFG field-call mutation {mutation}"
        );
    }
}

// Synthetic metadata-only joins; no generated method body is executed.
fn generated_record_metadata_fixture() -> Json {
    let mut source = fixture();
    let data: Json =
        serde_json::from_str(include_str!("fixtures/generated-destruct/metadata.json")).unwrap();
    source["translated"]["trait_impls"] = json!([data["entry"].clone()]);
    source["translated"]["trait_decls"] = json!([data["trait"].clone()]);
    source["translated"]["type_decls"]
        .as_array_mut()
        .unwrap()
        .push(data["unit"].clone());
    source["translated"]["fun_decls"]
        .as_array_mut()
        .unwrap()
        .push(data["method"].clone());
    source
}
#[test]
fn checked_generated_destruct_metadata_is_inert_but_not_a_general_trait_exemption() {
    let source = fixture();
    let generated = generated_record_metadata_fixture();
    let bytes = |s: &Json| {
        backend_js::lower_unit(&compile(s).unwrap())
            .unwrap()
            .source()
            .to_string()
    };
    assert_eq!(bytes(&source), bytes(&generated));
    // Every old selected and blanket refusal remains applicable alongside the generated row.
    for self_ty in [
        a(41),
        json!({"Untagged":{"Ref":[null,a(41),"Shared"]}}),
        json!({"Untagged":{"TypeVar":{"Free":0}}}),
        json!({"Untagged":{"Adt":{"id":5,"builtin":null,"generics":{"types":[a(41)]}}}}),
    ] {
        let mut changed = generated.clone();
        let mut entry = implementation(self_ty);
        entry["def_id"] = json!(71);
        changed["translated"]["trait_impls"]
            .as_array_mut()
            .unwrap()
            .push(entry);
        assert!(compile(&changed).is_err());
    }
}
#[test]
fn generated_destruct_join_refuses_forged_metadata() {
    for mutation in 0..23 {
        let mut s = generated_record_metadata_fixture();
        match mutation {
            0 => s["translated"]["trait_impls"][0]["src"] = json!("Unknown"),
            1 => s["translated"]["trait_decls"][0]["item_meta"]["is_local"] = json!(true),
            2 => {
                s["translated"]["trait_decls"][0]["item_meta"]["name"][2] =
                    json!({"Ident":["Drop",0]})
            }
            3 => s["translated"]["trait_impls"][0]["methods"] = json!([]),
            4 => s["translated"]["trait_impls"][0]["methods"][0]["skip_binder"]["id"] = json!(9999),
            5 => {
                s["translated"]["trait_impls"][0]["methods"][0]["kind"] =
                    json!({"TraitMethod":[7,1]})
            }
            6 => {
                s["translated"]["fun_decls"][1]["item_meta"]["name"][3] =
                    json!({"Ident":["drop_glue",0]})
            }
            7 => s["translated"]["fun_decls"][1]["src"]["TraitImpl"]["impl_ref"]["id"] = json!(71),
            8 => s["translated"]["fun_decls"][1]["src"]["TraitImpl"]["trait_ref"]["id"] = json!(99),
            9 => {
                s["translated"]["fun_decls"][1]["src"]["TraitImpl"]["reuses_default"] = json!(true)
            }
            10 => s["translated"]["fun_decls"][1]["signature"]["inputs"] = json!([]),
            11 => s["translated"]["fun_decls"][1]["signature"]["is_unsafe"] = json!(false),
            12 => s["translated"]["fun_decls"][1]["signature"]["abi"] = json!("C"),
            13 => s["translated"]["fun_decls"][1]["generics"]["regions"] = json!([]),
            14 => {
                s["translated"]["trait_impls"][0]["item_meta"]["name"][2]["Impl"]["Trait"]["impl_id"] =
                    json!(71)
            }
            15 => s["translated"]["trait_impls"][0]["is_negative"] = json!(true),
            16 => {
                s["translated"]["trait_impls"][0]["generics"]["types"] =
                    json!([{"index":0,"name":"T","variance":"Covariant"}])
            }
            17 => {
                s["translated"]["trait_impls"][0]["impl_trait"]["generics"]["types"] =
                    json!([{"Untagged":{"Ref":[null,a(41),"Shared"]}}])
            }
            18 => {
                s["translated"]["trait_decls"][0]["methods"][0]["skip_binder"]["signature"]["abi"] =
                    json!("C")
            }
            19 => s["translated"]["fun_decls"][1]["src"]["TraitImpl"]["item_id"] = json!(1),
            21 => {
                s["translated"]["type_decls"][1]["item_meta"]["name"] =
                    json!([{"Ident":["Other",0]}])
            }
            22 => s["translated"]["type_decls"][2]["src"] = json!("Normal"),
            _ => {
                s["translated"]["trait_impls"][0]["methods"][0]["skip_binder"]["generics"]["regions"] =
                    json!([])
            }
        }
        assert!(
            compile(&s).is_err(),
            "generated metadata mutation {mutation}"
        );
    }
}
