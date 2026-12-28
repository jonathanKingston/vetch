//! Handbuilt Core and native JS checks for constructed and borrowed vectors.
use core_ir::*;
use std::{
    io::Write,
    process::{Command, Stdio},
};
fn v(n: usize) -> ValueId {
    ValueId(n)
}
fn ins(n: usize, operation: Operation) -> Instruction {
    Instruction {
        result: v(n),
        operation,
    }
}
fn block(
    parameters: Vec<(ValueId, Type)>,
    instructions: Vec<Instruction>,
    terminator: Terminator,
) -> Block {
    Block {
        parameters,
        instructions,
        terminator,
    }
}
fn empty(element: VectorElement) -> Function {
    Function {
        parameters: vec![],
        result: Type::Vector(element),
        blocks: vec![block(
            vec![],
            vec![ins(0, Operation::VectorEmpty(element))],
            Terminator::Return(v(0)),
        )],
    }
}
fn unit_control() -> Function {
    Function {
        parameters: vec![],
        result: Type::Unit,
        blocks: vec![block(
            vec![],
            vec![ins(0, Operation::Literal(Value::Unit))],
            Terminator::Return(v(0)),
        )],
    }
}
fn check_empty(value: Value, expected: VectorElement) {
    let Value::Vector { element, elements } = value else {
        panic!("expected typed vector")
    };
    assert_eq!(element, expected);
    assert!(elements.is_empty());
}
fn node(source: &str, checks: &str) {
    let script = format!(
        "import assert from'node:assert/strict';let s='';for await(const c of process.stdin)s+=c;const m=await import('data:text/javascript,'+encodeURIComponent(s));{checks};console.log('PRIVATE EMPTY VECTOR PASS');"
    );
    let mut child = Command::new("node")
        .args(["--input-type=module", "-e", &script])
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
    let result = child.wait_with_output().unwrap();
    assert!(
        result.status.success(),
        "{}",
        String::from_utf8_lossy(&result.stderr)
    );
    assert_eq!(result.stdout, b"PRIVATE EMPTY VECTOR PASS\n");
    assert!(
        result.stderr.is_empty(),
        "{}",
        String::from_utf8_lossy(&result.stderr)
    );
}
const FRESH_CHECK: &str = "for(let i=0;i<3;i++){const a=m.inspect(),b=m.inspect();assert(Array.isArray(a));assert.deepEqual(a,[]);assert.deepEqual(b,[]);assert.notEqual(a,b);a.push('test-only native mutation');assert.deepEqual(b,[]);assert.deepEqual(m.inspect(),[]);}";

#[test]
fn public_byte_constructors_validate_inputs_before_narrowing_and_repeating() {
    let make = |operation| {
        let word = Type::UInt(UInt::U32);
        Function {
            parameters: vec![word, word],
            result: Type::Vector(VectorElement::UInt(UInt::U8)),
            blocks: vec![block(
                vec![(v(0), word), (v(1), word)],
                vec![
                    ins(
                        2,
                        Operation::Cast {
                            value: v(0),
                            target: UInt::U8,
                        },
                    ),
                    ins(3, operation),
                ],
                Terminator::Return(v(3)),
            )],
        }
    };
    for profile in [PointerWidth::Bits32, PointerWidth::Bits64] {
        let unit = CompilationUnit::validate(
            vec![
                make(Operation::VectorLiteral {
                    element: UInt::U8,
                    values: vec![v(2), v(2)],
                }),
                make(Operation::VectorRepeat {
                    element: UInt::U8,
                    value: v(2),
                    count: v(1),
                }),
            ],
            vec![
                Export {
                    name: "list".into(),
                    function: FunctionId(0),
                },
                Export {
                    name: "repeat".into(),
                    function: FunctionId(1),
                },
            ],
            Boundary::CheckedRustScalars,
            profile,
        )
        .unwrap();
        let module = backend_js::lower_unit(&unit).unwrap();
        node(
            module.source(),
            r#"
            assert.deepEqual(m.list(256,0),[0,0]);
            assert.deepEqual(m.repeat(0xffffffff,3),[255,255,255]);
            assert.deepEqual(m.repeat(99,0),[]);
            for (const f of [m.list,m.repeat]) {
                const a=f(7,2), b=f(7,2);
                a[0]=42;
                assert.deepEqual(b,[7,7]);
                for (const x of [-1, 2**32, 1.5, '2', NaN, 0n]) {
                    assert.throws(()=>f(x,0), RangeError);
                    assert.throws(()=>f(1,x), RangeError);
                }
            }
        "#,
        );
    }
}

#[test]
fn only_a_consumed_vector_can_be_appended_in_place_across_a_loop() {
    let element = VectorElement::UInt(UInt::U32);
    let vector = Type::Vector(element);
    let edge = |target, arguments| Edge {
        target: BlockId(target),
        arguments,
    };
    for keep_old in [false, true] {
        // Always append once. If requested, take a second iteration.
        // The old-version variant must retain the pre-append value even
        // though only the exit edge still observes it.
        let function = Function {
            parameters: vec![Type::Bool],
            result: vector,
            blocks: vec![
                block(
                    vec![(v(0), Type::Bool)],
                    vec![ins(1, Operation::VectorEmpty(element))],
                    Terminator::Jump(edge(1, vec![v(0), v(1)])),
                ),
                block(
                    vec![(v(2), Type::Bool), (v(3), vector)],
                    vec![
                        ins(
                            4,
                            Operation::Literal(Value::UInt {
                                ty: UInt::U32,
                                value: 9,
                            }),
                        ),
                        ins(
                            5,
                            Operation::VectorAppend {
                                vector: v(3),
                                value: v(4),
                            },
                        ),
                        ins(6, Operation::Literal(Value::Bool(false))),
                    ],
                    Terminator::Branch {
                        condition: v(2),
                        yes: edge(1, vec![v(6), v(5)]),
                        no: edge(2, vec![if keep_old { v(3) } else { v(5) }]),
                    },
                ),
                block(vec![(v(7), vector)], vec![], Terminator::Return(v(7))),
            ],
        };
        let checked = function.validate(PointerWidth::Bits64).unwrap();
        let lowered = backend_js::lower_scalar_private(&checked).unwrap();
        let source = format!(
            "{}\nexport {{ {} as make }};",
            lowered.module.source(),
            lowered.entry_name
        );
        assert_eq!(source.contains("for ("), keep_old);
        node(
            &source,
            if keep_old {
                "assert.deepEqual(m.make(false),[]); assert.deepEqual(m.make(true),[9]);"
            } else {
                "assert.deepEqual(m.make(false),[9]); assert.deepEqual(m.make(true),[9,9]);"
            },
        );
    }
}

#[test]
fn byte_vectors_keep_word_indices_and_recheck_every_observed_byte() {
    use core_ir::word_vectors::{Action, Element, Entry};
    for profile in [PointerWidth::Bits32, PointerWidth::Bits64] {
        let roots = [
            Entry::typed(
                "at".into(),
                Action::ReadWidenedArgument,
                Element::U8,
                profile,
            )
            .unwrap(),
            Entry::typed("last".into(), Action::PopOrWord(256), Element::U8, profile).unwrap(),
        ];
        let module = backend_js::word_vectors::lower(&roots).unwrap();
        node(
            module.source(),
            r#"
            const values = Array(257).fill(255);
            assert.equal(m.at(values,256),255);
            assert.equal(m.last(values),255);
            assert.equal(values.length,256);
            assert.throws(()=>m.at(values,256),/Rust panic/);
            const empty = [];
            empty.pop=()=>{throw Error('unexpected pop')};
            assert.equal(m.last(empty),256);
            for (const invalid of [new Uint8Array([1]),[256],[-1],Array(1),['1'],[1.5]]) {
                assert.throws(()=>m.last(invalid),TypeError);
                assert.throws(()=>m.at(invalid,0),TypeError);
                assert.equal(invalid.length,1);
            }
            let reads=0;
            const changing=Object.defineProperty([],0,{get(){return ++reads===1 ? 9 : 256}});
            assert.throws(()=>m.at(changing,0),TypeError);
            assert.equal(reads,2);
            const forged=[3];
            forged.pop=()=>-1;
            assert.throws(()=>m.last(forged),TypeError);
        "#,
        );
    }
}
#[test]
fn scalar_and_string_empty_vectors_are_typed_and_fresh_on_every_private_evaluation() {
    for profile in [PointerWidth::Bits32, PointerWidth::Bits64] {
        for element in [
            VectorElement::Bool,
            VectorElement::UInt(UInt::U8),
            VectorElement::UInt(UInt::U32),
            VectorElement::UInt(UInt::Usize),
            VectorElement::String,
        ] {
            let function = empty(element).validate(profile).unwrap();
            check_empty(function.execute_with_fuel(&[], 20).unwrap(), element);
            let private = backend_js::lower_scalar_private(&function).unwrap();
            assert!(private.module.scopes().unresolved.is_empty());
            // Test-only export; the production public vector signature is refused below.
            node(
                &format!(
                    "{}\nexport{{{} as inspect}};",
                    private.module.source(),
                    private.entry_name
                ),
                FRESH_CHECK,
            );
        }
    }
}
fn private_program(element: VectorElement) -> Vec<Function> {
    let ty = Type::Vector(element);
    vec![
        Function {
            parameters: vec![Type::Bool],
            result: ty,
            blocks: vec![
                block(
                    vec![(v(0), Type::Bool)],
                    vec![],
                    Terminator::Branch {
                        condition: v(0),
                        yes: Edge {
                            target: BlockId(1),
                            arguments: vec![],
                        },
                        no: Edge {
                            target: BlockId(2),
                            arguments: vec![],
                        },
                    },
                ),
                block(
                    vec![],
                    vec![ins(10, Operation::VectorEmpty(element))],
                    Terminator::Jump(Edge {
                        target: BlockId(3),
                        arguments: vec![v(10)],
                    }),
                ),
                block(
                    vec![],
                    vec![ins(
                        20,
                        Operation::Call {
                            function: FunctionId(2),
                            arguments: vec![],
                        },
                    )],
                    Terminator::Jump(Edge {
                        target: BlockId(3),
                        arguments: vec![v(20)],
                    }),
                ),
                block(
                    vec![(v(30), ty)],
                    vec![ins(
                        31,
                        Operation::Call {
                            function: FunctionId(1),
                            arguments: vec![v(30)],
                        },
                    )],
                    Terminator::Return(v(31)),
                ),
            ],
        },
        Function {
            parameters: vec![ty],
            result: ty,
            blocks: vec![block(
                vec![(v(0), ty)],
                vec![ins(1, Operation::Copy(v(0)))],
                Terminator::Return(v(1)),
            )],
        },
        empty(element),
        unit_control(),
    ]
}
fn record_layout() -> RecordLayout {
    RecordLayout {
        fields: vec![RecordField {
            name: "raw".into(),
            ty: Type::UInt(UInt::U32),
        }],
    }
}
#[test]
fn scalar_and_record_vector_tags_cross_private_edges_copies_and_closed_calls() {
    for profile in [PointerWidth::Bits32, PointerWidth::Bits64] {
        for element in [
            VectorElement::UInt(UInt::U32),
            VectorElement::Record(RecordId(0)),
        ] {
            let records = if matches!(element, VectorElement::Record(_)) {
                vec![record_layout()]
            } else {
                vec![]
            };
            let unit = CompilationUnit::validate_with_records(
                private_program(element),
                vec![Export {
                    name: "control".into(),
                    function: FunctionId(3),
                }],
                Boundary::CheckedRustScalars,
                profile,
                records,
            )
            .unwrap();
            for flag in [true, false] {
                check_empty(
                    unit.execute(FunctionId(0), &[Value::Bool(flag)], 100)
                        .unwrap(),
                    element,
                );
            }
            let module = backend_js::lower_unit(&unit).unwrap();
            // Only Unit control is publicly exported. Inspect the first private function
            // through an explicit test adapter, following existing private-string tests.
            let kernels: Vec<_> = module
                .source()
                .lines()
                .filter_map(|line| {
                    line.trim_start()
                        .strip_prefix("function ")?
                        .split_once('(')
                        .map(|(name, _)| name)
                })
                .filter(|name| name.ends_with("_kernel"))
                .collect();
            assert_eq!(kernels.len(), 4);
            let source = format!("{}\nexport{{{} as inspect}};", module.source(), kernels[0]);
            node(
                &source,
                "for(const flag of [true,false]){const a=m.inspect(flag),b=m.inspect(flag);assert.deepEqual(a,[]);assert.notEqual(a,b);a.push('test adapter only');assert.deepEqual(b,[]);assert.deepEqual(m.inspect(flag),[]);}assert.equal(m.control(),undefined);",
            );
        }
    }
}
#[test]
fn vector_outputs_and_fields_convert_while_inputs_literals_and_comparisons_stay_refused() {
    for profile in [PointerWidth::Bits32, PointerWidth::Bits64] {
        let element = VectorElement::Bool;
        let ty = Type::Vector(element);
        let returned = CompilationUnit::validate(
            vec![empty(element)],
            vec![Export {
                name: "output".into(),
                function: FunctionId(0),
            }],
            Boundary::CheckedRustScalars,
            profile,
        )
        .unwrap();
        node(
            backend_js::lower_unit(&returned).unwrap().source(),
            "assert.deepEqual(m.output(),[]);assert.notEqual(m.output(),m.output());",
        );
        let function = Function {
            parameters: vec![ty],
            result: Type::Unit,
            blocks: vec![block(
                vec![(v(0), ty)],
                vec![ins(1, Operation::Literal(Value::Unit))],
                Terminator::Return(v(1)),
            )],
        };
        let input = CompilationUnit::validate(
            vec![function],
            vec![Export {
                name: "forbidden".into(),
                function: FunctionId(0),
            }],
            Boundary::CheckedRustScalars,
            profile,
        )
        .unwrap();
        assert_eq!(
            backend_js::lower_unit(&input).unwrap_err(),
            backend_js::LoweringError::UnsupportedSignature
        );
        let records = vec![RecordLayout {
            fields: vec![RecordField {
                name: "items".into(),
                ty,
            }],
        }];
        let unit = CompilationUnit::validate_with_records(
            vec![unit_control()],
            vec![Export {
                name: "control".into(),
                function: FunctionId(0),
            }],
            Boundary::CheckedRustScalars,
            profile,
            records,
        )
        .unwrap();
        node(
            backend_js::lower_unit(&unit).unwrap().source(),
            "assert.equal(m.control(),undefined);",
        );
        let compared = Function {
            parameters: vec![],
            result: Type::Bool,
            blocks: vec![block(
                vec![],
                vec![
                    ins(0, Operation::VectorEmpty(element)),
                    ins(
                        1,
                        Operation::Compare {
                            ty,
                            op: Comparison::Equal,
                            left: v(0),
                            right: v(0),
                        },
                    ),
                ],
                Terminator::Return(v(1)),
            )],
        };
        assert!(compared.validate(profile).is_err());
        let literal = Function {
            parameters: vec![],
            result: ty,
            blocks: vec![block(
                vec![],
                vec![ins(
                    0,
                    Operation::Literal(Value::Vector {
                        element,
                        elements: vec![].into(),
                    }),
                )],
                Terminator::Return(v(0)),
            )],
        };
        assert!(literal.validate(profile).is_err());
        let narrow = Function {
            parameters: vec![],
            result: Type::UInt(UInt::U32),
            blocks: vec![block(
                vec![],
                vec![
                    ins(0, Operation::VectorEmpty(element)),
                    ins(
                        1,
                        Operation::Literal(Value::UInt {
                            ty: UInt::U32,
                            value: 7,
                        }),
                    ),
                ],
                Terminator::Return(v(1)),
            )],
        }
        .validate(profile)
        .unwrap();
        assert!(matches!(
            backend_js::lower_checked_u32_add(&narrow, "value"),
            Err(backend_js::LoweringError::UnsupportedOperation(ValueId(0)))
        ));
    }
}

#[test]
fn unicode_traversal_reuses_only_the_current_private_vector() {
    let element = VectorElement::UInt(UInt::U32);
    let vector = Type::Vector(element);
    let edge = |target, arguments| Edge {
        target: BlockId(target),
        arguments,
    };
    for keep_old in [false, true] {
        let part = |part| Operation::StrChar { view: v(5), part };
        let f = Function {
            parameters: vec![Type::Str],
            result: vector,
            blocks: vec![
                block(
                    vec![(v(0), Type::Str)],
                    vec![ins(1, Operation::VectorEmpty(element))],
                    Terminator::Jump(edge(1, vec![v(0), v(1)])),
                ),
                block(
                    vec![(v(2), Type::Str), (v(3), vector)],
                    vec![ins(4, Operation::StrIsEmpty(v(2)))],
                    Terminator::Branch {
                        condition: v(4),
                        yes: edge(3, vec![v(3)]),
                        no: edge(2, vec![v(2), v(3)]),
                    },
                ),
                block(
                    vec![(v(5), Type::Str), (v(6), vector)],
                    vec![
                        ins(7, part(CharPart::CodePoint)),
                        ins(8, part(CharPart::Rest)),
                        ins(
                            9,
                            Operation::VectorAppendWithCapacityTrap {
                                vector: v(6),
                                value: v(7),
                            },
                        ),
                    ],
                    Terminator::Jump(edge(1, vec![v(8), if keep_old { v(6) } else { v(9) }])),
                ),
                block(vec![(v(10), vector)], vec![], Terminator::Return(v(10))),
            ],
        };
        let checked = f.validate(PointerWidth::Bits64).unwrap();
        let lowered = backend_js::lower_scalar_private(&checked).unwrap();
        let source = format!(
            "{}\nexport {{ {} as points }};",
            lowered.module.source(),
            lowered.entry_name
        );
        assert_eq!(source.contains("for ("), keep_old);
        node(
            &source,
            if keep_old {
                "assert.deepEqual(m.points('a🦀b'), []);"
            } else {
                "assert.deepEqual(m.points(''), []); assert.deepEqual(m.points('a🦀b'), [97,0x1f980,98]);"
            },
        );
    }
}
