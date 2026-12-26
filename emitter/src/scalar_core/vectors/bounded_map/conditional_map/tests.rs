use super::*;
use crate::scalar_core::RecordContext;
use core_ir as c;
use std::{fs, path::Path};

fn find(source: &l::Source) -> &l::Declaration {
    source
        .translated
        .fun_decls
        .iter()
        .flatten()
        .find(|d| d.item_meta.name.last().and_then(l::PathPart::ident) == Some("view"))
        .unwrap()
}

fn context<'a>(source: &'a l::Source, decl: &l::Declaration) -> RecordContext<'a> {
    let body = &decl.body["Structured"];
    let model =
        id(&decl.signature["inputs"][0]["Untagged"]["Ref"][1]["Untagged"]["Adt"]["id"]).unwrap();
    let page = id(&decl.signature["output"]["Untagged"]["Adt"]["id"]).unwrap();
    let definition = |id| {
        source
            .translated
            .type_decls
            .iter()
            .flatten()
            .find(|d| d.def_id == id)
            .unwrap()
    };
    let task = id(&definition(model).kind["Struct"][0]["ty"]["Untagged"]["Adt"]["generics"]["types"][0]
        ["Untagged"]["Adt"]["id"]).unwrap();
    let mut context = RecordContext {
        ids: BTreeMap::from([
            (task, c::RecordId(0)),
            (model, c::RecordId(1)),
            (page, c::RecordId(2)),
        ]),
        layouts: vec![c::RecordLayout { fields: vec![] }; 3],
        enums: Enums::identify(source),
        vectors: Intrinsics::identify(source).unwrap(),
        owned_text: owned_text::Intrinsics::identify(source).unwrap(),
        option_drops: crate::scalar_core::optional_drops::Intrinsics::identify(
            source,
            l::option_schema::identify(source).unwrap(),
        )
        .unwrap(),
        shared_profile: Some(source.translated.pointer_width().unwrap()),
        ..RecordContext::default()
    };
    for nominal in [task, model, page] {
        for field in definition(nominal).kind["Struct"].as_array().unwrap() {
            if let l::Type::Adt(adt) = parsed_type(&field["ty"]).unwrap().get() {
                context.enums.select(adt).unwrap();
            }
        }
    }
    for nominal in [task, model, page] {
        let fields = definition(nominal).kind["Struct"]
            .as_array()
            .unwrap()
            .iter()
            .map(|field| {
                let ty = parsed_type(&field["ty"]).unwrap();
                c::RecordField {
                    name: field["name"].as_str().unwrap().into(),
                    ty: context.ty(ty.get()).unwrap(),
                }
            })
            .collect();
        context.layouts[context.ids[&nominal].0] = c::RecordLayout { fields };
    }
    assert_eq!(body["locals"]["arg_count"], 1);
    context.storage_plans.insert(
        decl.def_id,
        crate::llbc_storage_plan::FunctionPlan::traversal_test(decl.def_id, model, page),
    );
    context
}

fn certify(source: &l::Source, decl: &l::Declaration) -> Result<Conditional> {
    let mut ctx = context(source, decl);
    check(source, decl, &ctx.vectors, &ctx.owned_text, &mut ctx.enums)
}

fn run(path: &Path, exact: bool) {
    let bytes = fs::read(path).unwrap();
    let source: l::Source = serde_json::from_slice(&bytes).unwrap();
    let declaration = find(&source);
    let mut ctx = context(&source, declaration);
    let baseline = crate::scalar_core::lower_raw(declaration, &BTreeMap::new(), &ctx)
        .expect_err("current standalone producer must still require the checked path");
    if exact {
        assert_eq!(baseline, "Vec::len cleanup termination mismatch");
    }
    let enrolled =
        super::super::observations::ConditionalObservation::certify(&source, declaration, &ctx)
            .unwrap();
    ctx.conditional_vec_producers
        .insert(declaration.def_id, enrolled);
    let compiled = crate::scalar_core::lower_raw(declaration, &BTreeMap::new(), &ctx).unwrap();
    run_generated(&source, ctx, compiled, exact);
    let witness = certify(&source, declaration).unwrap();
    if exact {
        assert_eq!(witness.length.statement_id, 2833);
        assert_eq!(witness.index.statement_id, 2863);
        assert_eq!(witness.active_increment.statement_id, 2872);
        assert_eq!(witness.enum_switch.statement_id, 2892);
        assert_eq!(witness.clone.declaration, 123);
        assert_eq!(witness.append.statement_id, 2938);
    }
    let loop_path = format!(
        "/body/Structured/body/statements/{}/kind/Loop/statements",
        witness.traversal.position
    );
    let selector = format!(
        "{loop_path}/{}/kind/Switch/data",
        witness.enum_switch.position
    );
    let bool_branch = format!(
        "{loop_path}/{}/kind/Switch/data",
        witness.selection_switch.position
    );
    let length_cleanup = format!(
        "{loop_path}/{}/kind/Call/on_unwind",
        witness.length.position
    );
    let index = format!("{loop_path}/{}/kind/Call/call", witness.index.position);
    let increment = format!(
        "{loop_path}/{}/kind/Assign/1/BinaryOp/0",
        witness.increment.position
    );
    let cleanup = format!(
        "{loop_path}/{}/kind/Switch/branches/0/statements/{}/kind/Call/on_unwind",
        witness.selection_switch.position, witness.append.position
    );
    let cases = [
        (format!("{selector}/fallback"), json!(0)),
        (format!("{selector}/branches/0/1"), json!(1)),
        (format!("{bool_branch}/branches/0/1"), json!(0)),
        (
            format!("{length_cleanup}/statements/0/kind/Drop/on_unwind/statements/0/kind"),
            json!({"StorageDead":1}),
        ),
        (format!("{index}/args/1/Move/kind/Local"), json!(1)),
        (increment, json!({"Add":"Wrap"})),
        (
            format!("{cleanup}/statements/1/kind/Drop/place/kind/Local"),
            json!(1),
        ),
    ];
    for (pointer, replacement) in cases {
        let mut raw: Value = serde_json::from_slice(&bytes).unwrap();
        let functions = raw["translated"]["fun_decls"].as_array_mut().unwrap();
        let original = functions
            .iter_mut()
            .filter_map(|slot| slot.get_mut("Ok"))
            .find(|d| d["def_id"] == declaration.def_id)
            .unwrap();
        let atom = original.pointer_mut(&pointer).unwrap();
        assert_ne!(*atom, replacement);
        *atom = replacement;
        let mutant: l::Source = serde_json::from_value(raw).unwrap();
        assert!(
            certify(&mutant, find(&mutant)).is_err(),
            "accepted {pointer}"
        );
    }

    let mut raw: Value = serde_json::from_slice(&bytes).unwrap();
    let helper = raw["translated"]["fun_decls"]
        .as_array_mut()
        .unwrap()
        .iter_mut()
        .filter_map(|slot| slot.get_mut("Ok"))
        .find(|d| d["def_id"] == witness.clone.declaration)
        .unwrap();
    let helper_body = helper["body"]["Structured"]["body"]["statements"]
        .as_array_mut()
        .unwrap();
    let first = helper_body
        .iter_mut()
        .find(|row| row["kind"].get("Assign").is_some())
        .unwrap();
    first["kind"]["Assign"][1]["Use"][0]["Copy"][0]["kind"]["Projection"][1]["Field"][1] = json!(2);
    let mutant: l::Source = serde_json::from_value(raw).unwrap();
    assert!(
        certify(&mutant, find(&mutant)).is_err(),
        "accepted an unrelated clone field"
    );
}

#[test]
#[ignore = "requires the retained TodoMVC LLBC extraction"]
fn original_conditional_producer_has_closed_source_witness() {
    run(
        Path::new(&std::env::var_os("LLBC_FILTERED_VEC_ACTUAL").unwrap()),
        true,
    );
}

#[test]
#[ignore = "requires two fresh pinned filtered vector extractions"]
fn fresh_conditional_producer_has_closed_source_witness() {
    let fresh = std::env::var_os("LLBC_FILTERED_VEC_FIXTURE").unwrap();
    for target in ["host.llbc", "wasm32.llbc"] {
        run(&Path::new(&fresh).join(target), false);
    }
}

const ROWS: [(u32, bool, &str); 4] = [
    (19, true, "🚀"),
    (2, false, ""),
    (13, false, "a\0b"),
    (3, true, "x\ny"),
];
const TASK: c::RecordId = c::RecordId(0);
const MODEL: c::RecordId = c::RecordId(1);
const PAGE: c::RecordId = c::RecordId(2);

fn word(value: u32) -> c::Value {
    c::Value::UInt {
        ty: c::UInt::U32,
        value: value.into(),
    }
}

fn harness(rows: &[(u32, bool, &str)], layout: c::EnumId, tag: u32) -> c::Function {
    use c::Operation::*;
    let mut instructions = Vec::new();
    let mut emit = |operation| {
        let result = c::ValueId(instructions.len());
        instructions.push(c::Instruction { result, operation });
        result
    };
    let mut input = emit(VectorEmpty(c::VectorElement::Record(TASK)));
    for &(id, done, title) in rows {
        let id = emit(Literal(word(id)));
        let done = emit(Literal(c::Value::Bool(done)));
        let title = emit(Literal(c::Value::Str(title.into())));
        let title = emit(StringFromStr(title));
        let row = emit(Record {
            record: TASK,
            fields: vec![id, done, title],
        });
        input = emit(VectorAppend {
            vector: input,
            value: row,
        });
    }
    let next_id = emit(Literal(word(88)));
    let filter = emit(EnumConstruct {
        layout,
        discriminant: tag,
    });
    let model = emit(Record {
        record: MODEL,
        fields: vec![input, next_id, filter],
    });
    let model = emit(RecordAllocate {
        value: model,
        access: c::RecordAccess::ReadOnly,
    });
    let page = emit(Call {
        function: c::FunctionId(0),
        arguments: vec![model],
    });
    c::Function {
        parameters: vec![],
        result: c::Type::Record(PAGE),
        blocks: vec![c::Block {
            parameters: vec![],
            instructions,
            terminator: c::Terminator::Return(page),
        }],
    }
}

fn run_generated(source: &l::Source, ctx: RecordContext<'_>, compiled: c::Function, exact: bool) {
    let c::Type::Enum(layout) = ctx.layouts[MODEL.0].fields[2].ty else {
        panic!("source fixture lacks its nominal selector");
    };
    let tags = if exact { [0, 1, 2] } else { [17, 7, 9000] };
    let mut functions = vec![compiled];
    let mut exports = vec![];
    let mut expected = vec![];
    for (role, tag) in tags.into_iter().enumerate() {
        for length in [0, 1, ROWS.len()] {
            let rows = &ROWS[..length];
            let selected: Vec<_> = rows
                .iter()
                .filter(|(_, done, _)| match role {
                    0 => true,
                    1 => !done,
                    _ => *done,
                })
                .collect();
            let active = rows.iter().filter(|(_, done, _)| !done).count();
            let model = c::Value::record(
                PAGE,
                vec![
                    c::Value::vector(
                        c::VectorElement::Record(TASK),
                        selected
                            .iter()
                            .map(|(id, done, title)| {
                                c::Value::record(
                                    TASK,
                                    vec![
                                        word(*id),
                                        c::Value::Bool(*done),
                                        c::Value::String((*title).into()),
                                    ],
                                )
                            })
                            .collect(),
                    ),
                    word(u32::try_from(active).unwrap()),
                    word(u32::try_from(length).unwrap()),
                    c::Value::Enum {
                        layout,
                        discriminant: tag,
                    },
                ],
            );
            let name = format!("run_{role}_{length}");
            let function = c::FunctionId(functions.len());
            exports.push(c::Export {
                name: name.clone(),
                function,
            });
            functions.push(harness(rows, layout, tag));
            let json = json!({
                "rows":selected.iter().map(|(id,done,title)| json!({"id":id,"done":done,"title":title})).collect::<Vec<_>>(),
                "active":active,"total":length,"filter":tag
            });
            expected.push((function, model, name, json));
        }
    }
    let unit = c::CompilationUnit::validate_with_layouts(
        functions,
        exports,
        c::Boundary::CheckedRustScalars,
        source.translated.pointer_width().unwrap(),
        ctx.layouts,
        ctx.enums.layouts,
    )
    .unwrap();
    for (function, model, _, _) in &expected {
        assert_eq!(unit.execute(*function, &[], 2000), Ok(model.clone()));
    }
    let generated = backend_js::lower_unit(&unit).unwrap();
    let expected: BTreeMap<_, _> = expected
        .into_iter()
        .map(|(_, _, name, value)| (name, value))
        .collect();
    let script = r#"
        import assert from "node:assert/strict";
        const module = await import("data:text/javascript," + encodeURIComponent(process.argv[1]));
        const tests = JSON.parse(process.argv[2]);
        for (const [name, result] of Object.entries(tests)) assert.deepEqual(module[name](), result);
    "#;
    let output = std::process::Command::new("node")
        .args([
            "--input-type=module",
            "-e",
            script,
            generated.source(),
            &serde_json::to_string(&expected).unwrap(),
        ])
        .output()
        .unwrap();
    assert!(
        output.status.success(),
        "{}",
        String::from_utf8_lossy(&output.stderr)
    );
}
