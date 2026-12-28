use super::*;
use crate::scalar_core::{optional_drops, owned_text, vectors};
use std::{collections::BTreeMap, fs, path::Path};

fn check(input: &[u8], actual: bool, allowed: bool) -> Result<ReadonlyUse> {
    let source: l::Source = serde_json::from_slice(input).unwrap();
    let decl = source
        .translated
        .fun_decls
        .iter()
        .flatten()
        .find(|d| {
            d.item_meta.name.last().and_then(l::PathPart::ident)
                == Some(if actual { "render" } else { "observe" })
        })
        .unwrap();
    let records = RecordContext {
        vectors: vectors::Intrinsics::identify(&source)?,
        enums: crate::scalar_core::fieldless_enums::Enums::identify(&source),
        owned_text: owned_text::Intrinsics::identify(&source)?,
        option_drops: optional_drops::Intrinsics::identify(
            &source,
            l::option_schema::identify(&source)?,
        )?,
        shared_profile: Some(source.translated.pointer_width()?),
        ..RecordContext::default()
    };
    let raw = &decl.body["Structured"];
    let (traversal, loop_) = raw["body"]["statements"]
        .as_array()
        .unwrap()
        .iter()
        .enumerate()
        .find(|(_, s)| s["kind"].get("Loop").is_some())
        .unwrap();
    let loop_ = &loop_["kind"]["Loop"];
    let borrow = loop_["statements"]
        .as_array()
        .unwrap()
        .iter()
        .find_map(|step| {
            let borrow = &step["kind"]["Assign"][1]["Ref"];
            (borrow.get("place").is_some()).then_some(borrow)
        })
        .unwrap();
    let [owner, field] = borrow["place"]["kind"]["Projection"]
        .as_array()
        .unwrap()
        .as_slice()
    else {
        unreachable!()
    };
    let field = OwnedField {
        traversal,
        owner: owner["kind"]["Local"].as_u64().unwrap() as usize,
        field: field["Field"][1].as_u64().unwrap() as usize,
    };
    let witness = Witness::certify(&source, decl, &records, field, |_| allowed)?;
    let l::Body::Structured(body) = serde_json::from_value(decl.body.clone()).unwrap() else {
        unreachable!()
    };
    let plan = witness.bind(&body, &decl.body)?;
    let appends = crate::scalar_core::vector_appends::Sites::default();
    let plan = length::Plan::build_with_private(&body, &decl.body, &records, &appends, plan)?;
    let l::StatementKind::Loop(loop_body) = &body.body.statements[traversal].kind else {
        unreachable!();
    };
    let borrow = |site: Site| loan_at(&loop_body.statements, site.position).unwrap().1;
    let call = |site: Site| {
        let l::StatementKind::Call(call) = &loop_body.statements[site.position].kind else {
            unreachable!()
        };
        call
    };
    assert!(plan.private.length(call(witness.length)) && plan.private.index(call(witness.index)));
    assert!(
        plan.private.capture(borrow(witness.length_capture))
            && plan.private.capture(borrow(witness.index_capture))
    );
    assert!(
        plan.private.reborrow(borrow(witness.element_view))
            && plan.private.forwards(borrow(witness.argument_view))
    );
    assert!(
        !plan.private.reborrow(borrow(witness.argument_view))
            && !plan.private.capture(borrow(witness.element_view))
    );
    assert!(!plan.private.element(witness.forwarded));
    assert_eq!(plan.private.quiet_calls.len(), 3);
    if actual {
        assert_eq!(decl.def_id, 137);
        assert_eq!(
            (
                witness.owner_type,
                witness.length_result,
                witness.index_value,
                witness.forwarded
            ),
            (23, 62, 67, 76)
        );
        assert_eq!(loop_["statements"][witness.index.position]["id"], 4812);
        assert_eq!(
            [
                witness.length_capture.statement_id,
                witness.length.statement_id,
                witness.index_capture.statement_id,
                witness.element_view.statement_id,
                witness.argument_view.statement_id,
                witness.consumer.call.statement_id
            ],
            [4768, 4782, 4793, 4815, 4841, 4859]
        );
        assert_eq!(
            (witness.consumer.callee, witness.consumer.argument),
            (133, 1)
        );
    }
    assert_eq!(plan.locals, witness.vector_loans.into_iter().collect());
    assert!(
        witness
            .element_values
            .into_iter()
            .all(|id| plan.private.element(id) && plan.index.element_type(id).is_none())
    );
    assert_eq!(plan.private.owned_input, Some((field.owner, field.field)));
    check_lowered_fragment(&source, &decl.body, &body, &witness, records);
    Ok(witness.consumer)
}

#[test]
#[ignore = "requires retained TodoMVC plus freshly pinned owner-vector extractions"]
fn original_local_vector_observer_binds_private_roles() {
    let actual = std::env::var_os("LLBC_RENDER_VECTOR_ACTUAL").unwrap();
    let fresh = std::env::var_os("LLBC_RENDER_VECTOR_FIXTURE").unwrap();
    for (actual, path) in [
        (true, Path::new(&actual).to_owned()),
        (false, Path::new(&fresh).join("host.llbc")),
        (false, Path::new(&fresh).join("wasm32.llbc")),
    ] {
        let input = fs::read(&path).unwrap();
        if actual {
            use llbc_emit_js::sha256_hex;
            assert_eq!(
                sha256_hex(&input),
                "079a2d0fa9c6e0ea2f4b9efd59cfb6d1ddbde3ec854da9b47221b26af444aeba"
            );
        }
        let receipt = check(&input, actual, true)
            .unwrap_or_else(|reason| panic!("{}: {reason}", path.display()));
        assert_eq!(receipt.argument, if actual { 1 } else { 0 });
        forged_observations(&input, actual, receipt);
        assert_eq!(
            check(&input, actual, false).unwrap_err(),
            "private Vec observation requires a checked readonly nonescaping callee"
        );
    }
}

#[test]
#[ignore = "requires freshly pinned private owner-vector extractions"]
fn fresh_local_vector_observer_binds_private_roles() {
    let fixtures = std::env::var_os("LLBC_RENDER_VECTOR_FIXTURE").unwrap();
    for profile in ["host", "wasm32"] {
        let input = fs::read(Path::new(&fixtures).join(format!("{profile}.llbc"))).unwrap();
        let receipt = check(&input, false, true).unwrap();
        // In addition to the isolated observation witness below, check
        // both complete producer/traversal/consumer executions.
        use core_ir as c;
        let manifest=br#"{"roots":["observe"],"exports":[{"name":"observe","function":0}],"boundary":"checked_rust_scalars"}"#;
        let unit = llbc_emit_js::compilation::compile("llbc", &input, manifest).unwrap();
        for enabled in [false, true] {
            assert_eq!(
                unit.execute(c::FunctionId(0), &[c::Value::Bool(enabled)], 1024),
                Ok(c::Value::UInt {
                    ty: c::UInt::U32,
                    value: 23
                })
            );
        }
        assert_eq!(receipt.argument, 0);
        forged_observations(&input, false, receipt);
        assert_eq!(
            check(&input, false, false).unwrap_err(),
            "private Vec observation requires a checked readonly nonescaping callee"
        );
    }
}

fn mutate(input: &[u8], actual: bool, change: impl FnOnce(&mut Vec<Value>)) -> Vec<u8> {
    let mut doc: Value = serde_json::from_slice(input).unwrap();
    let name = if actual { "render" } else { "observe" };
    let declaration = doc["translated"]["fun_decls"]
        .as_array_mut()
        .unwrap()
        .iter_mut()
        .filter_map(|slot| slot.get_mut("Ok"))
        .find(|d| {
            d["item_meta"]["name"]
                .pointer("/Untagged/elem")
                .is_some_and(|last| last["Ident"][0] == name)
        })
        .unwrap();
    let loop_ = declaration["body"]["Structured"]["body"]["statements"]
        .as_array_mut()
        .unwrap()
        .iter_mut()
        .find(|step| step["kind"].get("Loop").is_some())
        .unwrap();
    change(loop_["kind"]["Loop"]["statements"].as_array_mut().unwrap());
    serde_json::to_vec(&doc).unwrap()
}

fn forged_observations(input: &[u8], actual: bool, receipt: ReadonlyUse) {
    // Fixture and app share the same extracted shapes, but no compiler check
    // uses the numeric statement IDs or their source identifiers.
    let index = |steps: &[Value]| {
        steps
            .iter()
            .position(|step| {
                let call = &step["kind"]["Call"];
                call["call"]["args"]
                    .as_array()
                    .is_some_and(|args| args.len() == 2)
                    && call["dest"]["ty"]["Untagged"].get("Ref").is_some()
            })
            .unwrap()
    };
    let refused = |changed: Vec<u8>, expected: &str| {
        assert!(
            check(&changed, actual, true)
                .unwrap_err()
                .contains(expected)
        );
    };
    refused(
        mutate(input, actual, |steps| {
            let i = index(steps);
            steps[i - 6]["kind"]["Assign"][1]["Ref"]["kind"] = json!("Mut");
        }),
        "immutable vector borrow",
    );
    refused(
        mutate(input, actual, |steps| {
            let i = index(steps);
            steps[i - 6]["kind"]["Assign"][1]["Ref"]["place"]["kind"]["Projection"][1]["Field"]
                [1] = json!(1);
        }),
        FLOW,
    );
    refused(
        mutate(input, actual, |steps| {
            let i = index(steps);
            steps[i]["kind"]["Call"]["call"]["func"]["Regular"]["generics"]["regions"][0] =
                json!({"Body":65535});
        }),
        FLOW,
    );
    refused(
        mutate(input, actual, |steps| {
            let i = index(steps);
            let index =
                steps[i]["kind"]["Call"]["call"]["args"][1]["Move"]["kind"]["Local"].clone();
            steps[i - 5]["kind"] = json!({"StorageDead":index});
        }),
        CONTROL,
    );
    refused(
        mutate(input, actual, |steps| {
            let guard = steps
                .iter_mut()
                .find(|s| s["kind"]["Assign"][1]["BinaryOp"][0] == "Lt")
                .unwrap();
            guard["kind"]["Assign"][1]["BinaryOp"][0] = json!("Le");
        }),
        "private Vec guard",
    );
    refused(
        mutate(input, actual, |steps| {
            let i = index(steps);
            let alias = steps[i + 3]["kind"]["Assign"][0].clone();
            steps.insert(i + 5, json!({"kind":{"Borrowck":{"FakeRead":alias}}}));
        }),
        CONTROL,
    );
    refused(
        mutate(input, actual, |steps| {
            let call = &mut steps[receipt.call.position]["kind"]["Call"];
            let reference = call["call"]["args"][receipt.argument]["Move"].clone();
            call["call"]["args"][receipt.argument] = json!({"Copy":[reference,null]});
        }),
        "private Vec consumer",
    );
    refused(
        mutate(input, actual, |steps| {
            let i = index(steps);
            let cleanup =
                steps[i]["kind"]["Call"]["on_unwind"]["statements"][0]["kind"]["Drop"]["on_unwind"]
                    ["statements"]
                    .as_array_mut()
                    .unwrap();
            cleanup.last_mut().unwrap()["kind"] = json!("UnwindResume");
        }),
        CLEANUP,
    );
}

fn check_lowered_fragment(
    source: &l::Source,
    original: &Value,
    body: &l::StructuredBody,
    witness: &Witness<'_>,
    mut records: RecordContext<'_>,
) {
    use crate::scalar_core::{Lower, vector_appends};
    use core_ir as c;
    let page = c::RecordId(0);
    let row = c::RecordId(1);
    let vector_ty = c::Type::Vector(c::VectorElement::Record(row));
    let index_ty = c::Type::UInt(c::UInt::Usize);
    let field = c::RecordField {
        name: "rows".into(),
        ty: vector_ty,
    };
    let id_ty = c::Type::UInt(c::UInt::U32);
    records.ids.insert(witness.owner_type, page);
    records.ids.insert(witness.consumer.element, row);
    // The isolated fragment selects only the fields visited by these source
    // roles. The whole renderer and its host call compile in the main unit.
    records.layouts = vec![
        c::RecordLayout {
            fields: vec![field],
        },
        c::RecordLayout {
            fields: vec![c::RecordField {
                name: "id".into(),
                ty: id_ty,
            }],
        },
    ];
    assert_eq!(witness.field.field, 0);
    let l::StatementKind::Loop(loop_) = &body.body.statements[witness.field.traversal].kind else {
        unreachable!()
    };
    let bound = witness.bind(body, original).unwrap();
    let appends = vector_appends::Sites::default();
    let plan = length::Plan::build_with_private(body, original, &records, &appends, bound).unwrap();
    let mut lower = Lower {
        body_regions: original["Structured"]["bound_body_regions"]
            .as_u64()
            .unwrap(),
        storage_plan: None,
        type_only: false,
        arrays: Default::default(),
        slice_plan: Default::default(),
        moved_vectors: Default::default(),
        vector_loans: plan,
        vector_appends: appends,
        option_captures: Default::default(),
        optional_parameters: Default::default(),
        text_views: Default::default(),
        option_drops: Default::default(),
        fresh_records: Default::default(),
        option_call_moves: Default::default(),
        option_source_locals: Default::default(),
        records: &records,
        calls: &Default::default(),
        locals: BTreeMap::from_iter(body.locals.locals.iter().map(|l| (l.index, c::Type::Unit))),
        next: 2,
        blocks: vec![],
    };
    lower.locals.extend([
        (witness.field.owner, c::Type::Record(page)),
        (witness.index_value, index_ty),
        (witness.length_result, index_ty),
        (witness.vector_loans[0], vector_ty),
        (witness.vector_loans[1], vector_ty),
        (witness.element_values[0], c::Type::Record(row)),
        (witness.element_values[1], c::Type::Record(row)),
    ]);
    let value = c::ValueId;
    let mut env = BTreeMap::from([
        (witness.field.owner, (value(0), c::Type::Record(page))),
        (witness.index_value, (value(1), index_ty)),
    ]);
    let mut instructions = vec![];
    let assign = |lower: &mut Lower<'_>, site: Site, env: &mut _, instructions: &mut _| {
        let l::StatementKind::Assign(place, rvalue) = &loop_.statements[site.position].kind else {
            unreachable!()
        };
        lower
            .assign(place, rvalue, None, env, instructions)
            .unwrap();
    };
    let call = |lower: &mut Lower<'_>, site: Site, env: &mut _, instructions: &mut _| {
        let l::StatementKind::Call(call) = &loop_.statements[site.position].kind else {
            unreachable!()
        };
        let (value, ty) = lower.call(call, env, instructions).unwrap();
        lower
            .write_place(&call.dest, value, ty, env, instructions)
            .unwrap();
    };
    assign(
        &mut lower,
        witness.length_capture,
        &mut env,
        &mut instructions,
    );
    call(&mut lower, witness.length, &mut env, &mut instructions);
    assign(
        &mut lower,
        witness.index_capture,
        &mut env,
        &mut instructions,
    );
    call(&mut lower, witness.index, &mut env, &mut instructions);
    assign(
        &mut lower,
        witness.element_view,
        &mut env,
        &mut instructions,
    );
    let l::StatementKind::Assign(_, forward) =
        &loop_.statements[witness.argument_view.position].kind
    else {
        unreachable!()
    };
    let (forward, ty) = lower
        .rvalue(forward, None, &env, &mut instructions)
        .unwrap();
    assert_eq!(
        ty,
        c::Type::RecordRef {
            record: row,
            access: c::RecordAccess::ReadOnly
        }
    );
    assert!(matches!(
        instructions.as_slice(),
        [
            c::Instruction {
                operation: c::Operation::RecordField { field: 0, .. },
                ..
            },
            c::Instruction {
                operation: c::Operation::VectorLength(_),
                ..
            },
            c::Instruction {
                operation: c::Operation::RecordField { field: 0, .. },
                ..
            },
            c::Instruction {
                operation: c::Operation::VectorIndex { .. },
                ..
            },
            c::Instruction {
                operation: c::Operation::RecordAllocate {
                    access: c::RecordAccess::ReadOnly,
                    ..
                },
                ..
            },
        ]
    ));
    let read = lower.push(
        c::Operation::RecordRead {
            record: forward,
            field: 0,
        },
        &mut instructions,
    );
    let probe = c::Function {
        parameters: vec![c::Type::Record(page), index_ty],
        result: id_ty,
        blocks: vec![c::Block {
            parameters: vec![(value(0), c::Type::Record(page)), (value(1), index_ty)],
            instructions,
            terminator: c::Terminator::Return(read),
        }],
    };
    let body = [
        c::Operation::VectorEmpty(c::VectorElement::Record(row)),
        c::Operation::Literal(c::Value::UInt {
            ty: c::UInt::U32,
            value: 7,
        }),
        c::Operation::Record {
            record: row,
            fields: vec![value(2)],
        },
        c::Operation::VectorAppend {
            vector: value(1),
            value: value(3),
        },
        c::Operation::Literal(c::Value::UInt {
            ty: c::UInt::U32,
            value: 23,
        }),
        c::Operation::Record {
            record: row,
            fields: vec![value(5)],
        },
        c::Operation::VectorAppend {
            vector: value(4),
            value: value(6),
        },
        c::Operation::Record {
            record: page,
            fields: vec![value(7)],
        },
        c::Operation::Cast {
            value: value(0),
            target: c::UInt::Usize,
        },
        c::Operation::Call {
            function: c::FunctionId(0),
            arguments: vec![value(8), value(9)],
        },
    ];
    let harness = c::Function {
        parameters: vec![id_ty],
        result: id_ty,
        blocks: vec![c::Block {
            parameters: vec![(value(0), id_ty)],
            instructions: body
                .into_iter()
                .enumerate()
                .map(|(i, operation)| c::Instruction {
                    result: value(i + 1),
                    operation,
                })
                .collect(),
            terminator: c::Terminator::Return(value(10)),
        }],
    };
    let unit = c::CompilationUnit::validate_with_records(
        vec![probe, harness],
        vec![c::Export {
            name: "probe".into(),
            function: c::FunctionId(1),
        }],
        c::Boundary::CheckedRustScalars,
        source.translated.pointer_width().unwrap(),
        records.layouts,
    )
    .unwrap();
    let word = |value| c::Value::UInt {
        ty: c::UInt::U32,
        value,
    };
    assert_eq!(
        unit.execute(c::FunctionId(1), &[word(1)], 128),
        Ok(word(23))
    );
    assert_eq!(
        unit.execute(c::FunctionId(1), &[word(u64::from(u32::MAX))], 128),
        Err(c::ExecutionError::Trap(c::Trap::IndexOutOfBounds))
    );
    let module = backend_js::lower_unit(&unit).unwrap();
    let checks = r#"
import assert from 'node:assert/strict';
const { probe } = await import('data:text/javascript,' + encodeURIComponent(process.argv[1]));
assert.equal(probe(0), 7);
assert.equal(probe(1), 23);
assert.throws(() => probe(4294967295), {name:'Error',message:'Rust panic'});
"#;
    let result = std::process::Command::new("node")
        .args(["--input-type=module", "-e", checks, module.source()])
        .output()
        .unwrap();
    assert!(
        result.status.success(),
        "{}",
        String::from_utf8_lossy(&result.stderr)
    );
}
