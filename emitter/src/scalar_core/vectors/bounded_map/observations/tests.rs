use super::*;
use crate::scalar_core::{Lower, optional_drops, owned_text, vector_appends, vectors};
use core_ir as c;
use std::{fs, path::Path, process::Command};

const TASK: c::RecordId = c::RecordId(0);
const MODEL: c::RecordId = c::RecordId(1);
const ROWS: c::VectorElement = c::VectorElement::Record(TASK);
const U32: c::Type = c::Type::UInt(c::UInt::U32);
const USIZE: c::Type = c::Type::UInt(c::UInt::Usize);
const MODEL_REF: c::Type = c::Type::RecordRef {
    record: MODEL,
    access: c::RecordAccess::ReadOnly,
};

fn find(source: &l::Source) -> &l::Declaration {
    source
        .translated
        .fun_decls
        .iter()
        .flatten()
        .find(|d| d.item_meta.name.last().and_then(l::PathPart::ident) == Some("snapshot"))
        .unwrap()
}

fn records<'a>(source: &'a l::Source, decl: &l::Declaration) -> RecordContext<'a> {
    let body = &decl.body["Structured"];
    let model = &decl.signature["inputs"][0]["Untagged"]["Ref"][1]["Untagged"]["Adt"]["id"];
    let model = id(model).unwrap();
    let model_decl = source
        .translated
        .type_decls
        .iter()
        .flatten()
        .find(|d| d.def_id == model)
        .unwrap();
    let task = id(
        &model_decl.kind["Struct"][0]["ty"]["Untagged"]["Adt"]["generics"]["types"][0]["Untagged"]
            ["Adt"]["id"],
    )
    .unwrap();
    let source_record = |id| {
        source
            .translated
            .type_decls
            .iter()
            .flatten()
            .find(|d| d.def_id == id)
            .unwrap()
    };
    let field = |owner, index: usize, ty| {
        let raw = &source_record(owner).kind["Struct"][index];
        c::RecordField {
            name: raw["name"].as_str().unwrap().into(),
            ty,
        }
    };
    assert_eq!(body["locals"]["arg_count"], 1);
    let option = l::option_schema::identify(source).unwrap();
    RecordContext {
        ids: BTreeMap::from([(task, TASK), (model, MODEL)]),
        // The observation harness models the exact referenced field and row
        // layout; unused Model fields are outside this isolated fragment.
        layouts: vec![
            c::RecordLayout {
                fields: vec![
                    field(task, 0, U32),
                    field(task, 1, c::Type::Bool),
                    field(task, 2, c::Type::String),
                ],
            },
            c::RecordLayout {
                fields: vec![field(model, 0, c::Type::Vector(ROWS))],
            },
        ],
        vectors: vectors::Intrinsics::identify(source).unwrap(),
        owned_text: owned_text::Intrinsics::identify(source).unwrap(),
        option_drops: optional_drops::Intrinsics::identify(source, option).unwrap(),
        shared_profile: Some(source.translated.pointer_width().unwrap()),
        ..RecordContext::default()
    }
}

fn v(id: usize) -> c::ValueId {
    c::ValueId(id)
}
fn word(value: u64) -> c::Value {
    c::Value::UInt {
        ty: c::UInt::U32,
        value,
    }
}
fn local_id(place: &l::Place) -> l::Id {
    match place.kind {
        l::PlaceKind::Local(id) => id,
        _ => panic!("expected original local"),
    }
}

fn fragment(source: &l::Source, decl: &l::Declaration, records: &RecordContext<'_>) -> c::Function {
    let witness = Observations::certify(source, decl, records).unwrap();
    let l::Body::Structured(body) = serde_json::from_value(decl.body.clone()).unwrap() else {
        unreachable!()
    };
    let appends = vector_appends::Sites::default();
    assert_eq!(
        vectors::length::Plan::build(&body, &decl.body, records, &appends)
            .err()
            .as_deref(),
        Some("Vec::len cleanup termination mismatch")
    );
    assert!(witness.bind(&body, &decl.body.clone()).is_err());
    let plan = vectors::length::Plan::build_with_private(
        &body,
        &decl.body,
        records,
        &appends,
        witness.bind(&body, &decl.body).unwrap(),
    )
    .unwrap();
    let l::StatementKind::Loop(block) =
        &body.body.statements[witness.roles.traversal.position].kind
    else {
        unreachable!()
    };
    let borrow = |site: Site| {
        let l::StatementKind::Assign(dest, rvalue @ l::Rvalue::Ref(_)) =
            &block.statements[site.position].kind
        else {
            unreachable!()
        };
        (dest, rvalue)
    };
    let call = |site: Site| {
        let l::StatementKind::Call(call) = &block.statements[site.position].kind else {
            unreachable!()
        };
        call
    };
    let len = call(witness.roles.length);
    let index = call(witness.roles.index);
    let l::Operand::Move(index_arg) = &index.call.args[1] else {
        unreachable!()
    };
    let index_arg = local_id(index_arg);
    let (len_loan, len_capture) = borrow(witness.roles.length_loan);
    let (index_loan, index_capture) = borrow(witness.roles.index_loan);
    let (alias, reborrow) = borrow(witness.roles.element_loan);
    let (_, reserve_output) = borrow(witness.roles.reservation);
    let l::StatementKind::Assign(scratch, _) =
        &block.statements[witness.roles.increment.position].kind
    else {
        unreachable!()
    };
    let (read_id, copied_field) = block.statements
        [witness.roles.reservation.position..witness.roles.title_view.position]
        .iter()
        .find_map(|statement| match &statement.kind {
            l::StatementKind::Assign(
                dest,
                operand @ l::Rvalue::Use(l::Operand::Copy(place, _), _),
            ) if matches!(
                &place.kind,
                l::PlaceKind::Projection(_, l::Projection::Field(None, 0))
            ) =>
            {
                Some((dest, operand))
            }
            _ => None,
        })
        .unwrap();
    let mut lower = Lower {
        body_regions: decl.body["Structured"]["bound_body_regions"]
            .as_u64()
            .unwrap(),
        type_only: false,
        storage_plan: None,
        arrays: Default::default(),
        slice_plan: Default::default(),
        moved_vectors: Default::default(),
        vector_loans: plan,
        vector_appends: appends,
        option_captures: Default::default(),
        option_call_moves: Default::default(),
        option_source_locals: Default::default(),
        fresh_records: Default::default(),
        optional_parameters: Default::default(),
        text_views: Default::default(),
        option_drops: Default::default(),
        records,
        calls: &BTreeMap::new(),
        next: 2,
        blocks: vec![],
        locals: BTreeMap::from([
            (1, MODEL_REF),
            (index_arg, USIZE),
            (local_id(&len.dest), USIZE),
            (local_id(len_loan), c::Type::Vector(ROWS)),
            (local_id(index_loan), c::Type::Vector(ROWS)),
            (local_id(&index.dest), c::Type::Record(TASK)),
            (local_id(alias), c::Type::Record(TASK)),
            (local_id(scratch), U32),
            (local_id(read_id), U32),
        ]),
    };
    let mut env = BTreeMap::from([(1, (v(0), MODEL_REF)), (index_arg, (v(1), USIZE))]);
    let mut instructions = Vec::new();
    lower
        .assign(len_loan, len_capture, None, &mut env, &mut instructions)
        .unwrap();
    lower.call(len, &env, &mut instructions).unwrap();
    lower
        .assign(index_loan, index_capture, None, &mut env, &mut instructions)
        .unwrap();
    let (value, ty) = lower.call(index, &env, &mut instructions).unwrap();
    lower
        .write_place(&index.dest, value, ty, &mut env, &mut instructions)
        .unwrap();
    lower
        .assign(alias, reborrow, None, &mut env, &mut instructions)
        .unwrap();
    lower
        .assign(read_id, copied_field, None, &mut env, &mut instructions)
        .unwrap();
    assert_eq!(
        lower
            .rvalue(reserve_output, None, &env, &mut Vec::new())
            .unwrap_err(),
        "Vec::len requires an immutable vector borrow"
    );
    assert!(matches!(
        instructions.as_slice(),
        [
            c::Instruction {
                operation: c::Operation::RecordRead { field: 0, .. },
                ..
            },
            c::Instruction {
                operation: c::Operation::VectorLength(_),
                ..
            },
            c::Instruction {
                operation: c::Operation::RecordRead { field: 0, .. },
                ..
            },
            c::Instruction {
                operation: c::Operation::VectorIndex { .. },
                ..
            },
            c::Instruction {
                operation: c::Operation::RecordField { field: 0, .. },
                ..
            },
            c::Instruction {
                operation: c::Operation::Copy(_),
                ..
            }
        ]
    ));
    c::Function {
        parameters: vec![MODEL_REF, USIZE],
        result: U32,
        blocks: vec![c::Block {
            parameters: vec![(v(0), MODEL_REF), (v(1), USIZE)],
            instructions,
            terminator: c::Terminator::Return(env[&local_id(read_id)].0),
        }],
    }
}

fn harness() -> c::Function {
    use c::Operation::*;
    let sequence = [
        Literal(word(37)),
        Literal(c::Value::Bool(true)),
        Literal(c::Value::Str("e\u{301}\0🦀".into())),
        StringFromStr(v(3)),
        Record {
            record: TASK,
            fields: vec![v(1), v(2), v(4)],
        },
        VectorEmpty(ROWS),
        VectorAppend {
            vector: v(6),
            value: v(5),
        },
        Record {
            record: MODEL,
            fields: vec![v(7)],
        },
        RecordAllocate {
            value: v(8),
            access: c::RecordAccess::ReadOnly,
        },
        Cast {
            value: v(0),
            target: c::UInt::Usize,
        },
        Call {
            function: c::FunctionId(0),
            arguments: vec![v(9), v(10)],
        },
    ];
    c::Function {
        parameters: vec![U32],
        result: U32,
        blocks: vec![c::Block {
            parameters: vec![(v(0), U32)],
            instructions: sequence
                .into_iter()
                .enumerate()
                .map(|(i, operation)| c::Instruction {
                    result: v(i + 1),
                    operation,
                })
                .collect(),
            terminator: c::Terminator::Return(v(11)),
        }],
    }
}

fn run(path: &Path) {
    let encoded = fs::read(path).unwrap();
    let source: l::Source = serde_json::from_slice(&encoded).unwrap();
    let decl = find(&source);
    let layouts = records(&source, decl);
    let unit = c::CompilationUnit::validate_with_records(
        vec![fragment(&source, decl, &layouts), harness()],
        vec![c::Export {
            name: "observe".into(),
            function: c::FunctionId(1),
        }],
        c::Boundary::CheckedRustScalars,
        source.translated.pointer_width().unwrap(),
        layouts.layouts,
    )
    .unwrap();
    assert_eq!(unit.execute(c::FunctionId(1), &[word(0)], 64), Ok(word(37)));
    assert_eq!(
        unit.execute(c::FunctionId(1), &[word(u64::from(u32::MAX))], 64),
        Err(c::ExecutionError::Trap(c::Trap::IndexOutOfBounds))
    );
    let js = backend_js::lower_unit(&unit).unwrap();
    let command = r#"
import assert from 'node:assert/strict';
const {observe} = await import('data:text/javascript,' + encodeURIComponent(process.argv[1]));
assert.equal(observe(0), 37);
assert.throws(() => observe(4294967295), e => e.constructor === Error && e.message === 'Rust panic');
"#;
    let output = Command::new("node")
        .args(["--input-type=module", "-e", command, js.source()])
        .output()
        .unwrap();
    assert!(
        output.status.success(),
        "{}",
        String::from_utf8_lossy(&output.stderr)
    );

    let witness = Observations::certify(&source, decl, &records(&source, decl)).unwrap();
    let glue =
        id(
            &decl.body["Structured"]["body"]["statements"][witness.roles.traversal.position]["kind"]
                ["Loop"]["statements"][witness.roles.append.position]["kind"]["Call"]["on_unwind"]
                ["statements"][0]["kind"]["Drop"]["fn_ptr"]["kind"]["Fun"],
        )
        .unwrap();
    let mut altered: Value = serde_json::from_slice(&encoded).unwrap();
    altered["translated"]["fun_decls"].as_array_mut().unwrap().iter_mut().filter_map(|slot| slot.get_mut("Ok")).find(|d| d["def_id"] == glue).unwrap()
        ["body"]["Structured"]["body"]["statements"][1]["kind"]["Drop"]["on_unwind"]["statements"].as_array_mut().unwrap().clear();
    let altered: l::Source = serde_json::from_value(altered).unwrap();
    let decl = find(&altered);
    let records = records(&altered, decl);
    assert!(
        check(&altered, decl, &records.vectors, &records.owned_text).is_ok(),
        "Changing the generated body must isolate the new release check"
    );
    assert!(Observations::certify(&altered, decl, &records).is_err());
}

#[test]
#[ignore = "requires retained TodoMVC and fresh pinned private traversal extracts"]
fn original_private_vector_observations_lower_and_preserve_failure() {
    let actual = std::env::var_os("LLBC_BOUNDED_VEC_ACTUAL").unwrap();
    let fresh = std::env::var_os("LLBC_BOUNDED_VEC_FIXTURE").unwrap();
    run(Path::new(&actual));
    for profile in ["host", "wasm32"] {
        run(&Path::new(&fresh).join(format!("{profile}.llbc")));
    }
}
const SNAPSHOT: c::RecordId = c::RecordId(2);
const SAVED: c::RecordId = c::RecordId(3);
const ENTRIES: [(u32, bool, &str); 3] = [(7, true, ""), (2, false, "a\0b"), (4, true, " 🚀\n🦀 ")];

fn whole_layouts<'a>(source: &'a l::Source, decl: &l::Declaration) -> RecordContext<'a> {
    let mut context = records(source, decl);
    let definition = |id| {
        source
            .translated
            .type_decls
            .iter()
            .flatten()
            .find(|d| d.def_id == id)
            .unwrap()
    };
    let snapshot = id(&decl.signature["output"]["Untagged"]["Adt"]["id"]).unwrap();
    let saved =
        id(
            &definition(snapshot).kind["Struct"][2]["ty"]["Untagged"]["Adt"]["generics"]["types"]
                [0]["Untagged"]["Adt"]["id"],
        )
        .unwrap();
    context.ids.insert(snapshot, SNAPSHOT);
    context.ids.insert(saved, SAVED);
    context.enums = crate::scalar_core::fieldless_enums::Enums::identify(source);
    let ids = context.ids.clone();
    for nominal in ids.keys() {
        for field in definition(*nominal).kind["Struct"].as_array().unwrap() {
            let ty = parsed_type(&field["ty"]).unwrap();
            if let l::Type::Adt(adt) = ty.get() {
                context.enums.select(adt).unwrap();
            }
        }
    }
    context
        .layouts
        .resize_with(ids.len(), || c::RecordLayout { fields: vec![] });
    for (nominal, layout) in &ids {
        let fields = definition(*nominal).kind["Struct"]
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
        context.layouts[layout.0] = c::RecordLayout { fields };
    }
    context
}

fn whole_harness(layout: &c::RecordLayout, rows: &[(u32, bool, &str)]) -> c::Function {
    use c::Operation::*;
    let mut instructions = Vec::new();
    let mut emit = |operation| {
        let result = v(instructions.len());
        instructions.push(c::Instruction { result, operation });
        result
    };
    let mut vector = emit(VectorEmpty(ROWS));
    for &(id, done, title) in rows {
        let id = emit(Literal(word(u64::from(id))));
        let done = emit(Literal(c::Value::Bool(done)));
        let title = emit(Literal(c::Value::Str(title.into())));
        let title = emit(StringFromStr(title));
        let row = emit(Record {
            record: TASK,
            fields: vec![id, done, title],
        });
        vector = emit(VectorAppend { vector, value: row });
    }
    let next = emit(Literal(word(77)));
    let mut model = vec![vector, next];
    for field in &layout.fields[2..] {
        let c::Type::Enum(layout) = field.ty else {
            panic!("unexpected model fixture field")
        };
        model.push(emit(EnumConstruct {
            layout,
            discriminant: 0,
        }));
    }
    let model = emit(Record {
        record: MODEL,
        fields: model,
    });
    let model = emit(RecordAllocate {
        value: model,
        access: c::RecordAccess::ReadOnly,
    });
    let result = emit(Call {
        function: c::FunctionId(0),
        arguments: vec![model],
    });
    c::Function {
        parameters: vec![],
        result: c::Type::Record(SNAPSHOT),
        blocks: vec![c::Block {
            parameters: vec![],
            instructions,
            terminator: c::Terminator::Return(result),
        }],
    }
}

fn whole(path: &Path) {
    let source: l::Source = serde_json::from_slice(&fs::read(path).unwrap()).unwrap();
    let decl = find(&source);
    let mut records = whole_layouts(&source, decl);
    let proof = Observations::certify(&source, decl, &records).unwrap();
    let version = &decl.body["Structured"]["body"]["statements"]
        [proof.roles.snapshot_version.position]["kind"]["Call"]["call"]["func"]["Regular"]["kind"]
        ["Fun"];
    let version = id(version).unwrap();
    let version_def = source
        .translated
        .fun_decls
        .iter()
        .flatten()
        .find(|d| d.def_id == version)
        .unwrap();
    let model = records.ids.iter().find(|(_, id)| **id == MODEL).unwrap().0;
    let returned = records
        .ids
        .iter()
        .find(|(_, id)| **id == SNAPSHOT)
        .unwrap()
        .0;
    records.storage_plans.insert(
        decl.def_id,
        crate::llbc_storage_plan::FunctionPlan::traversal_test(decl.def_id, *model, *returned),
    );
    // The harness constructs dense private arrays of at most three rows and
    // gives the extracted function the corresponding readonly capability.
    records.private_vec_observations.insert(decl.def_id, proof);
    let calls = BTreeMap::from([(
        version,
        crate::scalar_core::CallSignature {
            function: c::FunctionId(1),
            parameters: vec![],
            result: U32,
        },
    )]);
    let snapshot = crate::scalar_core::lower_raw(decl, &calls, &records).unwrap();
    let operations = snapshot.blocks.iter().flat_map(|block| {
        block
            .instructions
            .iter()
            .map(|instruction| &instruction.operation)
    });
    let ordered = ["view", "clone", "push", "increment"];
    let observed: Vec<_> = operations
        .filter_map(|op| match op {
            c::Operation::StringAsStr(_) => Some("view"),
            c::Operation::StringFromStr(_) => Some("clone"),
            c::Operation::VectorAppend { .. } => Some("push"),
            c::Operation::Binary {
                ty: c::UInt::U32,
                op: c::Arithmetic::Add,
                overflow: c::Overflow::Checked,
                ..
            } => Some("increment"),
            _ => None,
        })
        .collect();
    assert_eq!(observed, ordered);
    let version = crate::scalar_core::lower_raw(version_def, &BTreeMap::new(), &records).unwrap();
    let cases = [
        ("empty", &ENTRIES[..0]),
        ("single", &ENTRIES[..1]),
        ("many", &ENTRIES[..]),
    ];
    let mut functions = vec![snapshot, version];
    let mut exports = vec![];
    for (name, rows) in cases {
        exports.push(c::Export {
            name: name.into(),
            function: c::FunctionId(functions.len()),
        });
        functions.push(whole_harness(&records.layouts[MODEL.0], rows));
    }
    let unit = c::CompilationUnit::validate_with_layouts(
        functions,
        exports,
        c::Boundary::CheckedRustScalars,
        source.translated.pointer_width().unwrap(),
        records.layouts,
        records.enums.layouts,
    )
    .unwrap();
    for (n, (_, rows)) in cases.iter().enumerate() {
        let elements = rows
            .iter()
            .map(|&(id, done, title)| {
                c::Value::record(
                    SAVED,
                    vec![
                        word(u64::from(id)),
                        c::Value::Bool(done),
                        c::Value::String(title.into()),
                    ],
                )
            })
            .collect();
        let result = c::Value::record(
            SNAPSHOT,
            vec![
                word(1),
                word(77),
                c::Value::vector(c::VectorElement::Record(SAVED), elements),
            ],
        );
        assert_eq!(unit.execute(c::FunctionId(n + 2), &[], 2000), Ok(result));
    }
    let js = backend_js::lower_unit(&unit).unwrap();
    let checks = r#"
import assert from 'node:assert/strict';
const m = await import('data:text/javascript,' + encodeURIComponent(process.argv[1]));
const rows = [{id:7,completed:true,title:''}, {id:2,completed:false,title:'a\0b'}, {id:4,completed:true,title:' 🚀\n🦀 '}];
for (const [method, length] of [['empty',0], ['single',1], ['many',3]]) {
  assert.deepEqual(m[method](), {version:1,next_id:77,tasks:rows.slice(0,length)});
}
const first = m.many();
first.tasks[0].title = 'changed';
first.tasks.pop();
assert.deepEqual(m.many().tasks, rows);
"#;
    let run = Command::new("node")
        .args(["--input-type=module", "-e", checks, js.source()])
        .output()
        .unwrap();
    assert!(
        run.status.success(),
        "{}",
        String::from_utf8_lossy(&run.stderr)
    );
}

#[test]
#[ignore = "requires retained TodoMVC and fresh pinned bounded traversals"]
fn checked_direct_append_builds_ordered_rows_through_core_and_oxc() {
    let actual = std::env::var_os("LLBC_BOUNDED_VEC_ACTUAL").unwrap();
    let fresh = std::env::var_os("LLBC_BOUNDED_VEC_FIXTURE").unwrap();
    whole(Path::new(&actual));
    for profile in ["host", "wasm32"] {
        whole(&Path::new(&fresh).join(format!("{profile}.llbc")));
    }
}
