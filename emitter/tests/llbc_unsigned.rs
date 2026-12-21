//! Synthetic LLBC decoder/admission tests, distinct from freshly extracted Rust.
mod support;
use core_ir::{FunctionId, PointerWidth, UInt, Value};
use llbc_emit_js::{compilation, llbc, scalar_core};
use serde_json::{Value as Json, json};
fn ty(width: &str) -> Json {
    json!({"Untagged":{"Scalar":{"Integer":{"Unsigned":width}}}})
}
fn bool_ty() -> Json {
    json!({"Untagged":{"Scalar":"Bool"}})
}
fn place(id: usize, ty: Json) -> Json {
    json!({"kind":{"Local":id},"ty":ty})
}
fn copy(id: usize, ty: Json) -> Json {
    json!({"Copy":[place(id,ty),null]})
}
fn statement(kind: Json) -> Json {
    json!({"kind":kind})
}
fn literal(width: &str, text: &str) -> Json {
    json!({"Const":{"Untagged":{"ty":ty(width),"kind":{"Integer":{"Unsigned":[width,text]}}}}})
}
fn function(name: &str, parameters: Vec<Json>, result: Json, rvalue: Json) -> Json {
    let mut locals = vec![json!({"index":0,"name":null,"ty":result})];
    locals.extend(
        parameters
            .iter()
            .enumerate()
            .map(|(n, ty)| json!({"index":n+1,"name":null,"ty":ty})),
    );
    json!({"def_id":0,"item_meta":{"name":[{"Ident":["synthetic",0]},{"Ident":[name,0]}],"is_local":true,"is_extern":false,"lang_item":null,"attr_info":{"public":true}},"generics":{},"src":"Normal","signature":{"is_variadic":false,"inputs":parameters,"output":result},"body":{"Structured":{"locals":{"arg_count":parameters.len(),"locals":locals},"body":{"statements":[statement(json!({"Assign":[place(0,result),rvalue]})),statement(json!("Return"))]}}}})
}
fn source(functions: Vec<Json>, bytes: u8) -> Json {
    json!({"charon_version":"0.1.343","has_errors":false,"translated":{"preset":"Aeneas","trait_impls":[],"target_information":[{"key":"synthetic-profile","value":{"target_pointer_size":bytes}}],"fun_decls":functions,"type_decls":[],"global_decls":[]}})
}
fn compile(s: &Json, roots: &[String]) -> Result<core_ir::CompilationUnit, String> {
    compilation::compile("llbc",&support::synthetic_llbc(s),&serde_json::to_vec(&json!({"roots":roots,"exports":roots.iter().enumerate().map(|(n,name)|json!({"name":name,"function":n})).collect::<Vec<_>>(),"boundary":"checked_rust_scalars"})).unwrap())
}
fn identity(width: &str) -> Json {
    function(
        "run",
        vec![ty(width)],
        ty(width),
        json!({"Use":[copy(1,ty(width)),null]}),
    )
}
#[test]
fn target_profile_is_explicit_unique_and_measured_in_bytes() {
    for (bytes, profile) in [(4, PointerWidth::Bits32), (8, PointerWidth::Bits64)] {
        let u = compile(&source(vec![identity("Usize")], bytes), &["run".into()]).unwrap();
        assert_eq!(u.profile(), profile);
    }
    let original = source(vec![identity("U32")], 8);
    for mutation in 0..10 {
        let mut s = original.clone();
        match mutation {
            0 => {
                s["translated"]
                    .as_object_mut()
                    .unwrap()
                    .remove("target_information");
            }
            1 => s["translated"]["target_information"] = json!([]),
            2 => {
                let target = s["translated"]["target_information"][0].clone();
                s["translated"]["target_information"]
                    .as_array_mut()
                    .unwrap()
                    .push(target);
            }
            3 => s["translated"]["target_information"][0]["key"] = json!(""),
            4 => {
                s["translated"]["target_information"][0]["value"]["target_pointer_size"] = json!(1)
            }
            5 => {
                s["translated"]["target_information"][0]["value"]["target_pointer_size"] = json!(16)
            }
            6 => {
                s["translated"]["target_information"][0]["value"]["target_pointer_size"] =
                    json!("8")
            }
            7 => s["translated"]["target_information"][0]["value"] = json!({}),
            8 => s["has_errors"] = json!(true),
            _ => s["translated"]["target_information"]
                .as_array_mut()
                .unwrap()
                .push(json!({"key":"other","value":{"target_pointer_size":4}})),
        }
        assert!(
            compile(&s, &["run".into()]).is_err(),
            "accepted metadata mutation {mutation}"
        );
    }
}
#[test]
fn exact_unsigned_literals_and_all_casts_use_selected_profile() {
    for bytes in [4, 8] {
        let widths = [
            ("U8", UInt::U8, 255),
            ("U32", UInt::U32, u32::MAX.into()),
            (
                "Usize",
                UInt::Usize,
                if bytes == 4 {
                    u32::MAX.into()
                } else {
                    u64::MAX
                },
            ),
        ];
        let mut functions = vec![];
        let mut names = vec![];
        for (a, (width, _, maximum)) in widths.iter().enumerate() {
            let name = format!("literal{a}");
            functions.push(function(
                &name,
                vec![],
                ty(width),
                json!({"Use":[literal(width,&maximum.to_string()),null]}),
            ));
            names.push(name);
            for (b, (target, _, _)) in widths.iter().enumerate() {
                let name = format!("cast{a}{b}");
                functions.push(function(
                    &name,
                    vec![ty(width)],
                    ty(target),
                    json!({"UnaryOp":[{"Cast":ty(target)["Untagged"]},copy(1,ty(width))]}),
                ));
                names.push(name);
            }
        }
        for (n, f) in functions.iter_mut().enumerate() {
            f["def_id"] = json!(n);
        }
        let unit = compile(&source(functions, bytes), &names).unwrap();
        let mut index = 0;
        for (_, kind, maximum) in widths {
            assert_eq!(
                unit.execute(FunctionId(index), &[], 100),
                Ok(Value::UInt {
                    ty: kind,
                    value: maximum
                })
            );
            index += 1;
            for (_, target, mask) in widths {
                assert_eq!(
                    unit.execute(
                        FunctionId(index),
                        &[Value::UInt {
                            ty: kind,
                            value: maximum
                        }],
                        100
                    ),
                    Ok(Value::UInt {
                        ty: target,
                        value: maximum & mask
                    })
                );
                index += 1;
            }
        }
        let declarations = llbc_emit_js::declarations::emit(&unit).unwrap();
        assert!(declarations.contains(if bytes == 4 {
            "export function literal2(): number;"
        } else {
            "export function literal2(): number | bigint;"
        }));
        assert!(declarations.contains("export function literal0(): number;"));
        backend_js::lower_unit(&unit).unwrap();
    }
    for (width, text, bytes) in [
        ("U8", "256", 8),
        ("U32", "4294967296", 8),
        ("Usize", "4294967296", 4),
        ("Usize", "18446744073709551616", 8),
        ("U8", "-1", 8),
        ("U8", "+1", 8),
        ("U8", "", 8),
        ("U16", "1", 8),
    ] {
        let f = function(
            "run",
            vec![],
            ty(width),
            json!({"Use":[literal(width,text),null]}),
        );
        assert!(compile(&source(vec![f], bytes), &["run".into()]).is_err());
    }
    let mut f = function(
        "run",
        vec![],
        ty("U8"),
        json!({"Use":[literal("U8","1"),null]}),
    );
    f["body"]["Structured"]["body"]["statements"][0]["kind"]["Assign"][1]["Use"][0]["Const"]["Untagged"]
        ["kind"]["Integer"]["Unsigned"][0] = json!("U32");
    assert!(compile(&source(vec![f], 8), &["run".into()]).is_err());
}
#[test]
fn all_six_comparisons_admit_unsigned_and_boolean_order_still_refuses() {
    for (width, kind) in [("U8", UInt::U8), ("U32", UInt::U32), ("Usize", UInt::Usize)] {
        for op in ["Eq", "Ne", "Lt", "Le", "Gt", "Ge"] {
            let f = function(
                "run",
                vec![ty(width), ty(width)],
                bool_ty(),
                json!({"BinaryOp":[op,copy(1,ty(width)),copy(2,ty(width))]}),
            );
            let unit = compile(&source(vec![f], 8), &["run".into()]).unwrap();
            let expected = matches!(op, "Ne" | "Lt" | "Le");
            assert_eq!(
                unit.execute(
                    FunctionId(0),
                    &[
                        Value::UInt { ty: kind, value: 1 },
                        Value::UInt { ty: kind, value: 2 }
                    ],
                    100
                ),
                Ok(Value::Bool(expected))
            );
            backend_js::lower_unit(&unit).unwrap();
        }
    }
    let f = function(
        "run",
        vec![bool_ty(), bool_ty()],
        bool_ty(),
        json!({"BinaryOp":["Ge",copy(1,bool_ty()),copy(2,bool_ty())]}),
    );
    assert!(compile(&source(vec![f], 8), &["run".into()]).is_err());
}
#[test]
fn pre_cfg_admission_checks_unused_and_unreachable_width_arithmetic() {
    for width in ["U8", "Usize"] {
        for op in ["Add", "Sub"] {
            for dead in [false, true] {
                let mut f = identity(width);
                let mut statements = vec![];
                if dead {
                    statements.push(statement(
                        json!({"Loop":{"statements":[statement(json!({"Continue":0}))]}}),
                    ));
                }
                statements.extend([statement(json!({"Assign":[place(0,ty(width)),{"BinaryOp":[{op:"Panic"},copy(1,ty(width)),literal(width,"1")]}]})),statement(json!({"Assign":[place(0,ty(width)),{"Use":[copy(1,ty(width)),null]}]})),statement(json!("Return"))]);
                f["body"]["Structured"]["body"]["statements"] = json!(statements);
                if width == "U8" {
                    use core_ir::{ExecutionError, Trap};
                    // Even though a later assignment discards the result, the
                    // operation can trap. A preceding endless loop prevents it.
                    for bytes in [4, 8] {
                        let unit =
                            compile(&source(vec![f.clone()], bytes), &["run".into()]).unwrap();
                        let run = |value| {
                            unit.execute(
                                FunctionId(0),
                                &[Value::UInt {
                                    ty: UInt::U8,
                                    value,
                                }],
                                128,
                            )
                        };
                        let (edge, trap) = if op == "Add" {
                            (255, Trap::Overflow)
                        } else {
                            (0, Trap::Underflow)
                        };
                        if dead {
                            assert_eq!(run(edge), Err(ExecutionError::StepLimit));
                        } else {
                            assert_eq!(run(edge), Err(ExecutionError::Trap(trap)));
                            assert_eq!(
                                run(7),
                                Ok(Value::UInt {
                                    ty: UInt::U8,
                                    value: 7
                                })
                            );
                        }
                    }
                    // Type-check the original operation even behind the loop.
                    let assign = &mut f["body"]["Structured"]["body"]["statements"]
                        [usize::from(dead)]["kind"]["Assign"][1]["BinaryOp"];
                    assign[2] = literal("U32", "1");
                    assert!(
                        compile(&source(vec![f], 8), &["run".into()])
                            .unwrap_err()
                            .contains("operand type mismatch")
                    );
                    continue;
                }
                assert!(
                    compile(&source(vec![f], 8), &["run".into()])
                        .unwrap_err()
                        .contains("binary operation")
                );
            }
        }
    }
    // The type-only pass does not initialize real locals.
    let mut f = identity("U8");
    f["body"]["Structured"]["body"]["statements"][0]["kind"]["Assign"][1] =
        json!({"Use":[copy(0,ty("U8")),null]});
    assert!(
        compile(&source(vec![f], 8), &["run".into()])
            .unwrap_err()
            .contains("uninitialized")
    );
}
#[test]
fn legacy_selected_kernel_keeps_its_existing_width_and_cast_admission() {
    for f in [
        identity("U8"),
        identity("Usize"),
        function(
            "run",
            vec![ty("U32")],
            ty("U32"),
            json!({"UnaryOp":[{"Cast":ty("U32")["Untagged"]},copy(1,ty("U32"))]}),
        ),
    ] {
        let declaration: llbc::Declaration = serde_json::from_value(f).unwrap();
        assert!(scalar_core::lower(&declaration).is_err());
    }
    let declaration: llbc::Declaration = serde_json::from_value(identity("U32")).unwrap();
    assert!(scalar_core::lower(&declaration).is_ok());
}

#[test]
fn pre_cfg_admission_checks_dead_literals_casts_and_invalid_unsigned_switches() {
    let divergent = statement(json!({"Loop":{"statements":[statement(json!({"Continue":0}))]}}));
    for rvalue in [
        json!({"Use":[literal("U8","256"),null]}),
        json!({"UnaryOp":[{"Cast":ty("U8")["Untagged"]},{"Const":{"Untagged":{"ty":bool_ty(),"kind":{"Bool":true}}}}]}),
    ] {
        let mut f = identity("U8");
        f["body"]["Structured"]["body"]["statements"] = json!([
            divergent.clone(),
            statement(json!({"Assign":[place(0,ty("U8")),rvalue]})),
            statement(json!("Return")),
        ]);
        assert!(compile(&source(vec![f], 8), &["run".into()]).is_err());
    }
    // U8 now reaches live return initialization checks; usize switches still refuse.
    for width in ["U8", "Usize"] {
        let mut f = identity(width);
        f["body"]["Structured"]["body"]["statements"] = json!([statement(
            json!({"Switch":{"data":{"scrutinee":{"Value":copy(1,ty(width))},"branches":[],"fallback":0},"branches":[{"statements":[statement(json!("Return"))]}]}})
        ),]);
        assert!(compile(&source(vec![f], 8), &["run".into()]).is_err());
    }
}
