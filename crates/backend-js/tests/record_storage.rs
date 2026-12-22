//! Handbuilt Core comparisons. No Rust mutable frontend/public reference ABI.
use core_ir::*;
use std::{
    io::Write,
    process::{Command, Stdio},
};
fn v(n: usize) -> ValueId {
    ValueId(n)
}
fn t(kind: UInt) -> Type {
    Type::UInt(kind)
}
fn value(kind: UInt, n: u64) -> Value {
    Value::UInt { ty: kind, value: n }
}
fn op(n: usize, operation: Operation) -> Instruction {
    Instruction {
        result: v(n),
        operation,
    }
}
fn field(name: &str, ty: Type) -> RecordField {
    RecordField {
        name: name.into(),
        ty,
    }
}
fn reference(id: usize, access: RecordAccess) -> Type {
    Type::RecordRef {
        record: RecordId(id),
        access,
    }
}
fn function(
    parameters: Vec<Type>,
    result: Type,
    instructions: Vec<Instruction>,
    returned: usize,
) -> Function {
    Function {
        blocks: vec![Block {
            parameters: parameters
                .iter()
                .copied()
                .enumerate()
                .map(|(n, t)| (v(n), t))
                .collect(),
            instructions,
            terminator: Terminator::Return(v(returned)),
        }],
        parameters,
        result,
    }
}
fn unit(
    functions: Vec<Function>,
    records: Vec<RecordLayout>,
    profile: PointerWidth,
) -> CompilationUnit {
    CompilationUnit::validate_with_records(
        functions,
        vec![Export {
            name: "run".into(),
            function: FunctionId(0),
        }],
        Boundary::CheckedRustScalars,
        profile,
        records,
    )
    .unwrap()
}
fn run(source: &str, checks: &str) -> String {
    let script = format!(
        "let source='';for await(const chunk of process.stdin)source+=chunk;const m=await import('data:text/javascript,'+encodeURIComponent(source));{checks}"
    );
    let mut child = Command::new("node")
        .args(["--input-type=module", "--eval", &script])
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .stderr(Stdio::piped())
        .spawn()
        .unwrap();
    child
        .stdin
        .take()
        .unwrap()
        .write_all(source.as_bytes())
        .unwrap();
    let out = child.wait_with_output().unwrap();
    assert!(
        out.status.success(),
        "{}",
        String::from_utf8_lossy(&out.stderr)
    );
    String::from_utf8(out.stdout).unwrap()
}
fn flatten(value: &Value) -> Vec<u64> {
    match value {
        Value::UInt { value, .. } => vec![*value],
        Value::Record(record) => record.fields().iter().flat_map(flatten).collect(),
        _ => panic!("unsigned record oracle"),
    }
}
fn module(unit: &CompilationUnit) -> js_tooling::GeneratedModule {
    backend_js::lower_unit(unit).unwrap()
}
fn snapshots(kind: UInt, profile: PointerWidth) -> CompilationUnit {
    unit(
        vec![function(
            vec![t(kind), t(kind)],
            Type::Record(RecordId(1)),
            vec![
                op(
                    2,
                    Operation::Record {
                        record: RecordId(0),
                        fields: vec![v(0)],
                    },
                ),
                op(
                    3,
                    Operation::RecordAllocate {
                        value: v(2),
                        access: RecordAccess::ReadWrite,
                    },
                ),
                op(4, Operation::RecordShare(v(3))),
                op(5, Operation::RecordSnapshot(v(4))),
                op(
                    6,
                    Operation::RecordWrite {
                        record: v(3),
                        field: 0,
                        value: v(1),
                    },
                ),
                op(
                    7,
                    Operation::RecordRead {
                        record: v(4),
                        field: 0,
                    },
                ),
                op(8, Operation::RecordSnapshot(v(3))),
                op(
                    9,
                    Operation::Record {
                        record: RecordId(1),
                        fields: vec![v(5), v(8), v(7)],
                    },
                ),
            ],
            9,
        )],
        vec![
            RecordLayout {
                fields: vec![field("value", t(kind))],
            },
            RecordLayout {
                fields: vec![
                    field("before", Type::Record(RecordId(0))),
                    field("after", Type::Record(RecordId(0))),
                    field("observed", t(kind)),
                ],
            },
        ],
        profile,
    )
}
#[test]
fn scalar_lanes_snapshots_and_readonly_aliases_match_core() {
    for (kind, profile, edge) in [
        (UInt::U8, PointerWidth::Bits32, 255),
        (UInt::U32, PointerWidth::Bits64, u64::from(u32::MAX)),
        (UInt::Usize, PointerWidth::Bits32, u64::from(u32::MAX)),
        (UInt::Usize, PointerWidth::Bits64, u64::MAX),
    ] {
        let unit = snapshots(kind, profile);
        let generated = module(&unit);
        for (a, b) in [(0, 1), (13, 7), (edge, 0), (0, edge)] {
            assert_eq!(
                flatten(
                    &unit
                        .execute(FunctionId(0), &[value(kind, a), value(kind, b)], 100)
                        .unwrap()
                ),
                vec![a, b, b]
            );
        }
        let large = if edge > 9_007_199_254_740_991 {
            format!("{edge}n")
        } else {
            edge.to_string()
        };
        assert_eq!(
            run(
                generated.source(),
                &format!(
                    "const r=m.run(13,{large});console.log(r.before.value,r.after.value.toString(),r.observed.toString());const z=m.run(0,-0);console.log(Object.is(z.after.value,-0),Object.is(z.observed,-0));"
                )
            ),
            format!("13 {edge} {edge}\ntrue true\n")
        );
        assert!(
            generated
                .scopes()
                .unresolved
                .iter()
                .all(|n| ["Number", "RangeError", "TypeError"].contains(&n.as_str()))
        );
    }
}
#[test]
fn deep_copy_link_and_captured_projection_keep_distinct_meanings() {
    let kind = UInt::U32;
    let instructions = vec![
        op(
            1,
            Operation::Record {
                record: RecordId(0),
                fields: vec![v(0)],
            },
        ),
        op(
            2,
            Operation::Record {
                record: RecordId(1),
                fields: vec![v(1), v(1)],
            },
        ),
        op(
            3,
            Operation::RecordAllocate {
                value: v(2),
                access: RecordAccess::ReadWrite,
            },
        ),
        op(
            4,
            Operation::RecordAllocate {
                value: v(2),
                access: RecordAccess::ReadWrite,
            },
        ),
        op(
            5,
            Operation::RecordProject {
                record: v(3),
                field: 0,
            },
        ),
        op(
            6,
            Operation::RecordProject {
                record: v(3),
                field: 1,
            },
        ),
        op(7, Operation::Literal(value(kind, 7))),
        op(
            8,
            Operation::RecordWrite {
                record: v(5),
                field: 0,
                value: v(7),
            },
        ),
        op(
            9,
            Operation::RecordRead {
                record: v(6),
                field: 0,
            },
        ),
        op(10, Operation::RecordSnapshot(v(5))),
        op(
            11,
            Operation::RecordWrite {
                record: v(3),
                field: 0,
                value: v(1),
            },
        ),
        op(
            12,
            Operation::RecordLink {
                record: v(3),
                field: 1,
                value: v(5),
            },
        ),
        op(13, Operation::Literal(value(kind, 9))),
        op(
            14,
            Operation::RecordWrite {
                record: v(5),
                field: 0,
                value: v(13),
            },
        ),
        op(
            15,
            Operation::RecordProject {
                record: v(3),
                field: 0,
            },
        ),
        op(
            16,
            Operation::RecordRead {
                record: v(15),
                field: 0,
            },
        ),
        op(
            17,
            Operation::RecordProject {
                record: v(3),
                field: 1,
            },
        ),
        op(
            18,
            Operation::RecordRead {
                record: v(17),
                field: 0,
            },
        ),
        op(
            19,
            Operation::RecordField {
                record: v(10),
                field: 0,
            },
        ),
        op(
            20,
            Operation::RecordProject {
                record: v(4),
                field: 0,
            },
        ),
        op(
            21,
            Operation::RecordRead {
                record: v(20),
                field: 0,
            },
        ),
        op(
            22,
            Operation::RecordRead {
                record: v(6),
                field: 0,
            },
        ),
        op(23, Operation::Literal(value(kind, 11))),
        op(
            24,
            Operation::RecordWrite {
                record: v(15),
                field: 0,
                value: v(23),
            },
        ),
        op(
            25,
            Operation::RecordField {
                record: v(1),
                field: 0,
            },
        ),
        op(
            26,
            Operation::RecordRead {
                record: v(15),
                field: 0,
            },
        ),
        op(
            27,
            Operation::Record {
                record: RecordId(2),
                fields: [9, 16, 18, 19, 21, 22, 25, 26].into_iter().map(v).collect(),
            },
        ),
    ];
    let names = [
        "initialOther",
        "newLeftBefore",
        "linkedRight",
        "snapshot",
        "otherAllocation",
        "capturedRight",
        "immutableInput",
        "newLeftAfter",
    ];
    let unit = unit(
        vec![function(
            vec![t(kind)],
            Type::Record(RecordId(2)),
            instructions,
            27,
        )],
        vec![
            RecordLayout {
                fields: vec![field("value", t(kind))],
            },
            RecordLayout {
                fields: vec![
                    field("left", Type::Record(RecordId(0))),
                    field("right", Type::Record(RecordId(0))),
                ],
            },
            RecordLayout {
                fields: names.iter().map(|name| field(name, t(kind))).collect(),
            },
        ],
        PointerWidth::Bits64,
    );
    for n in [0, 1, 13, u32::MAX] {
        assert_eq!(
            flatten(
                &unit
                    .execute(FunctionId(0), &[value(kind, n.into())], 100)
                    .unwrap()
            ),
            [n, n, 9, 7, n, n, n, 11].map(u64::from)
        );
    }
    assert_eq!(
        run(
            module(&unit).source(),
            "console.log(JSON.stringify([0,1,13,4294967295].map(n=>Object.values(m.run(n)))));"
        ),
        "[[0,0,9,7,0,0,0,11],[1,1,9,7,1,1,1,11],[13,13,9,7,13,13,13,11],[4294967295,4294967295,9,7,4294967295,4294967295,4294967295,11]]\n"
    );
}
#[test]
fn private_calls_return_aliases_and_share_one_store() {
    let rw = reference(0, RecordAccess::ReadWrite);
    let ro = reference(0, RecordAccess::ReadOnly);
    let unit = unit(
        vec![
            function(
                vec![t(UInt::U32), t(UInt::U32)],
                t(UInt::U32),
                vec![
                    op(
                        2,
                        Operation::Record {
                            record: RecordId(0),
                            fields: vec![v(0)],
                        },
                    ),
                    op(
                        3,
                        Operation::RecordAllocate {
                            value: v(2),
                            access: RecordAccess::ReadWrite,
                        },
                    ),
                    op(
                        4,
                        Operation::Call {
                            function: FunctionId(1),
                            arguments: vec![v(3)],
                        },
                    ),
                    op(
                        5,
                        Operation::Call {
                            function: FunctionId(2),
                            arguments: vec![v(3), v(1)],
                        },
                    ),
                    op(
                        6,
                        Operation::RecordRead {
                            record: v(4),
                            field: 0,
                        },
                    ),
                ],
                6,
            ),
            function(vec![rw], ro, vec![op(1, Operation::RecordShare(v(0)))], 1),
            function(
                vec![rw, t(UInt::U32)],
                Type::Unit,
                vec![op(
                    2,
                    Operation::RecordWrite {
                        record: v(0),
                        field: 0,
                        value: v(1),
                    },
                )],
                2,
            ),
        ],
        vec![RecordLayout {
            fields: vec![field("value", t(UInt::U32))],
        }],
        PointerWidth::Bits64,
    );
    for (a, b) in [(1, 7), (42, 0), (u32::MAX, u32::MAX)] {
        assert_eq!(
            unit.execute(
                FunctionId(0),
                &[value(UInt::U32, a.into()), value(UInt::U32, b.into())],
                100
            ),
            Ok(value(UInt::U32, b.into()))
        );
    }
    assert_eq!(
        run(
            module(&unit).source(),
            "console.log(m.run(1,7),m.run(42,0),m.run(4294967295,4294967295),Object.is(m.run(0,-0),-0));"
        ),
        "7 0 4294967295 true\n"
    );
}
#[test]
fn loops_swap_handles_simultaneously_and_keep_a_captured_alias() {
    let rw = reference(0, RecordAccess::ReadWrite);
    let ro = reference(0, RecordAccess::ReadOnly);
    let mut f = function(
        vec![t(UInt::U32); 3],
        Type::Record(RecordId(1)),
        vec![
            op(
                3,
                Operation::Record {
                    record: RecordId(0),
                    fields: vec![v(1)],
                },
            ),
            op(
                4,
                Operation::Record {
                    record: RecordId(0),
                    fields: vec![v(2)],
                },
            ),
            op(
                5,
                Operation::RecordAllocate {
                    value: v(3),
                    access: RecordAccess::ReadWrite,
                },
            ),
            op(
                6,
                Operation::RecordAllocate {
                    value: v(4),
                    access: RecordAccess::ReadWrite,
                },
            ),
            op(100, Operation::RecordShare(v(5))),
        ],
        0,
    );
    f.blocks[0].terminator = Terminator::Jump(Edge {
        target: BlockId(1),
        arguments: vec![v(0), v(5), v(6), v(100)],
    });
    f.blocks.push(Block {
        parameters: vec![(v(7), t(UInt::U32)), (v(8), rw), (v(9), rw), (v(101), ro)],
        instructions: vec![
            op(10, Operation::Literal(value(UInt::U32, 0))),
            op(
                11,
                Operation::Compare {
                    ty: t(UInt::U32),
                    op: Comparison::Greater,
                    left: v(7),
                    right: v(10),
                },
            ),
        ],
        terminator: Terminator::Branch {
            condition: v(11),
            yes: Edge {
                target: BlockId(2),
                arguments: vec![v(7), v(8), v(9), v(101)],
            },
            no: Edge {
                target: BlockId(3),
                arguments: vec![v(8), v(9), v(101)],
            },
        },
    });
    f.blocks.push(Block {
        parameters: vec![
            (v(12), t(UInt::U32)),
            (v(13), rw),
            (v(14), rw),
            (v(102), ro),
        ],
        instructions: vec![
            op(15, Operation::Literal(value(UInt::U32, 1))),
            op(
                16,
                Operation::RecordRead {
                    record: v(13),
                    field: 0,
                },
            ),
            op(
                17,
                Operation::Binary {
                    ty: UInt::U32,
                    op: Arithmetic::Add,
                    overflow: Overflow::Checked,
                    left: v(16),
                    right: v(15),
                },
            ),
            op(
                18,
                Operation::RecordWrite {
                    record: v(13),
                    field: 0,
                    value: v(17),
                },
            ),
            op(
                19,
                Operation::Binary {
                    ty: UInt::U32,
                    op: Arithmetic::Sub,
                    overflow: Overflow::Checked,
                    left: v(12),
                    right: v(15),
                },
            ),
        ],
        terminator: Terminator::Jump(Edge {
            target: BlockId(1),
            arguments: vec![v(19), v(14), v(13), v(102)],
        }),
    });
    f.blocks.push(Block {
        parameters: vec![(v(20), rw), (v(21), rw), (v(103), ro)],
        instructions: vec![
            op(
                22,
                Operation::RecordRead {
                    record: v(20),
                    field: 0,
                },
            ),
            op(
                23,
                Operation::RecordRead {
                    record: v(21),
                    field: 0,
                },
            ),
            op(
                25,
                Operation::RecordRead {
                    record: v(103),
                    field: 0,
                },
            ),
            op(
                24,
                Operation::Record {
                    record: RecordId(1),
                    fields: vec![v(22), v(23), v(25)],
                },
            ),
        ],
        terminator: Terminator::Return(v(24)),
    });
    let unit = unit(
        vec![f],
        vec![
            RecordLayout {
                fields: vec![field("value", t(UInt::U32))],
            },
            RecordLayout {
                fields: ["first", "second", "originalA"]
                    .into_iter()
                    .map(|name| field(name, t(UInt::U32)))
                    .collect(),
            },
        ],
        PointerWidth::Bits64,
    );
    let counts = [0u32, 1, 2, 3, 63, 1024];
    let mut expected = vec![];
    for count in counts {
        let a = 1 + count.div_ceil(2);
        let b = 10 + count / 2;
        let pair = if count % 2 == 0 { [a, b, a] } else { [b, a, a] };
        assert_eq!(
            flatten(
                &unit
                    .execute(
                        FunctionId(0),
                        &[
                            value(UInt::U32, count.into()),
                            value(UInt::U32, 1),
                            value(UInt::U32, 10)
                        ],
                        100_000
                    )
                    .unwrap()
            ),
            pair.map(u64::from)
        );
        expected.push(format!("[{},{},{}]", pair[0], pair[1], pair[2]));
    }
    assert_eq!(
        unit.execute(
            FunctionId(0),
            &[
                value(UInt::U32, 1),
                value(UInt::U32, u32::MAX.into()),
                value(UInt::U32, 0)
            ],
            100
        ),
        Err(ExecutionError::Trap(Trap::Overflow))
    );
    assert_eq!(
        run(
            module(&unit).source(),
            "console.log(JSON.stringify([0,1,2,3,63,1024].map(n=>Object.values(m.run(n,1,10)))));let failed=false;try{m.run(1,4294967295,0)}catch(e){failed=e instanceof Error&&e.message==='Rust panic'}if(!failed)throw Error('missing overflow');"
        ),
        format!("[{}]\n", expected.join(","))
    );
}

#[test]
fn boolean_unit_fields_and_public_object_keys_keep_their_contract() {
    let unit = unit(
        vec![function(
            vec![Type::Bool],
            Type::Record(RecordId(0)),
            vec![
                op(1, Operation::Literal(Value::Unit)),
                op(
                    2,
                    Operation::Record {
                        record: RecordId(0),
                        fields: vec![v(1), v(0)],
                    },
                ),
                op(
                    3,
                    Operation::RecordAllocate {
                        value: v(2),
                        access: RecordAccess::ReadWrite,
                    },
                ),
                op(4, Operation::RecordShare(v(3))),
                op(5, Operation::Not(v(0))),
                op(
                    6,
                    Operation::RecordWrite {
                        record: v(3),
                        field: 1,
                        value: v(5),
                    },
                ),
                op(7, Operation::RecordSnapshot(v(4))),
            ],
            7,
        )],
        vec![RecordLayout {
            fields: vec![field("__proto__", Type::Unit), field("flag", Type::Bool)],
        }],
        PointerWidth::Bits64,
    );
    for flag in [false, true] {
        let Value::Record(result) = unit
            .execute(FunctionId(0), &[Value::Bool(flag)], 100)
            .unwrap()
        else {
            panic!("record result")
        };
        assert_eq!(result.fields(), [Value::Unit, Value::Bool(!flag)]);
    }
    assert_eq!(
        run(
            module(&unit).source(),
            "const a=m.run(true),b=m.run(false);console.log(a.flag,b.flag,Object.hasOwn(a,'__proto__'),a.__proto__===undefined,Object.getPrototypeOf(a)===Object.prototype);let touched=0;try{m.run({valueOf(){touched++;return true}})}catch(e){if(!(e instanceof TypeError))throw e}console.log(touched);"
        ),
        "false true true true true\n0\n"
    );
}

/// Handwritten test adapter only. Parse/scope-check compiler output, select the
/// uniquely allocated closed-unit entry bindings in declaration order, and add
/// exports in this test's copy. No compiler API or public reference ABI changes.
fn internal_storage_adapter(generated: &js_tooling::GeneratedModule, count: usize) -> String {
    let parsed = js_tooling::analyse_module(generated.source()).unwrap();
    assert_eq!(&parsed, generated.scopes());
    let mut entries = parsed
        .bindings
        .iter()
        .filter(|binding| binding.name.ends_with("_kernel"))
        .collect::<Vec<_>>();
    entries.sort_by_key(|binding| binding.declaration.start);
    assert_eq!(entries.len(), count, "private entry convention changed");
    let aliases = [
        "publicEntry",
        "allocate",
        "caller",
        "callee",
        "observe",
        "share",
    ];
    assert_eq!(count, aliases.len());
    let mut adapted = generated.source().to_owned();
    adapted.push_str(
        "\n// Handwritten internal storage test adapter; not compiler output.\nexport {\n",
    );
    for (entry, alias) in entries.iter().zip(aliases) {
        assert_eq!(
            &generated.source()[entry.declaration.start as usize..entry.declaration.end as usize],
            entry.name
        );
        adapted.push_str(&format!("{} as {alias},\n", entry.name));
    }
    adapted.push_str("};\n");
    let adapted_scopes = js_tooling::analyse_module(&adapted).unwrap();
    assert_eq!(adapted_scopes.unresolved, parsed.unresolved);
    adapted
}

#[test]
fn private_failed_call_keeps_prior_writes_and_live_readonly_alias() {
    for profile in [PointerWidth::Bits32, PointerWidth::Bits64] {
        for kind in [UInt::U8, UInt::U32, UInt::Usize] {
            let max = match (kind, profile) {
                (UInt::U8, _) => u8::MAX.into(),
                (UInt::U32, _) | (UInt::Usize, PointerWidth::Bits32) => u32::MAX.into(),
                (UInt::U64, _) | (UInt::Usize, PointerWidth::Bits64) => u64::MAX,
            };
            let [initial, caller_write, callee_write, skipped] =
                [max - 4, max - 3, max - 2, max - 1];
            let rw = reference(0, RecordAccess::ReadWrite);
            let ro = reference(0, RecordAccess::ReadOnly);
            let callee = Function {
                parameters: vec![rw],
                result: Type::Unit,
                blocks: vec![Block {
                    parameters: vec![(v(0), rw)],
                    instructions: vec![
                        op(1, Operation::Literal(value(kind, callee_write))),
                        op(
                            2,
                            Operation::RecordWrite {
                                record: v(0),
                                field: 1,
                                value: v(1),
                            },
                        ),
                    ],
                    terminator: Terminator::Trap(Trap::Explicit),
                }],
            };
            let unit = unit(
                vec![
                    function(
                        vec![],
                        Type::Unit,
                        vec![op(0, Operation::Literal(Value::Unit))],
                        0,
                    ),
                    function(
                        vec![],
                        rw,
                        vec![
                            op(0, Operation::Literal(value(kind, initial))),
                            op(
                                1,
                                Operation::Record {
                                    record: RecordId(0),
                                    fields: vec![v(0); 3],
                                },
                            ),
                            op(
                                2,
                                Operation::RecordAllocate {
                                    value: v(1),
                                    access: RecordAccess::ReadWrite,
                                },
                            ),
                        ],
                        2,
                    ),
                    function(
                        vec![rw],
                        Type::Unit,
                        vec![
                            op(1, Operation::Literal(value(kind, caller_write))),
                            op(
                                2,
                                Operation::RecordWrite {
                                    record: v(0),
                                    field: 0,
                                    value: v(1),
                                },
                            ),
                            op(
                                3,
                                Operation::Call {
                                    function: FunctionId(3),
                                    arguments: vec![v(0)],
                                },
                            ),
                            op(4, Operation::Literal(value(kind, skipped))),
                            op(
                                5,
                                Operation::RecordWrite {
                                    record: v(0),
                                    field: 2,
                                    value: v(4),
                                },
                            ),
                        ],
                        5,
                    ),
                    callee,
                    function(
                        vec![ro],
                        Type::Record(RecordId(0)),
                        vec![op(1, Operation::RecordSnapshot(v(0)))],
                        1,
                    ),
                    function(vec![rw], ro, vec![op(1, Operation::RecordShare(v(0)))], 1),
                ],
                vec![RecordLayout {
                    fields: (0..3).map(|n| field(&format!("f{n}"), t(kind))).collect(),
                }],
                profile,
            );
            let mut storage = unit.record_storage();
            let allocated = unit
                .execute_in_storage(FunctionId(1), &[], 100, &mut storage)
                .unwrap();
            let alias = unit
                .execute_in_storage(
                    FunctionId(5),
                    std::slice::from_ref(&allocated),
                    100,
                    &mut storage,
                )
                .unwrap();
            let before = unit
                .execute_in_storage(
                    FunctionId(4),
                    std::slice::from_ref(&alias),
                    100,
                    &mut storage,
                )
                .unwrap();
            assert_eq!(flatten(&before), vec![initial; 3]);
            assert_eq!(
                unit.execute_in_storage(FunctionId(2), &[allocated], 100, &mut storage),
                Err(ExecutionError::Trap(Trap::Explicit))
            );
            let after = unit
                .execute_in_storage(FunctionId(4), &[alias], 100, &mut storage)
                .unwrap();
            let expected = vec![caller_write, callee_write, initial];
            assert_eq!(flatten(&after), expected);
            assert_eq!(flatten(&before), vec![initial; 3]);
            let generated = module(&unit);
            let adapter = internal_storage_adapter(&generated, 6);
            let actual = run(
                &adapter,
                r#"
                const h=m.allocate(), ro=m.share(h), before=m.observe(ro);
                let failed=false;try{m.caller(h)}catch(e){failed=e.constructor===Error&&e.message==='Rust panic'}
                if(!failed)throw Error('expected private callee trap');
                console.log(m.observe(ro).map(String).join(' '));
                console.log(before.map(String).join(' '));
            "#,
            );
            let row = |values: &[u64]| {
                values
                    .iter()
                    .map(ToString::to_string)
                    .collect::<Vec<_>>()
                    .join(" ")
            };
            assert_eq!(
                actual,
                format!("{}\n{}\n", row(&expected), row(&[initial; 3]))
            );
        }
    }
}
