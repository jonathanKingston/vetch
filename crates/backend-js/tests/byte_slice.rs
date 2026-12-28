//! Handbuilt validated Core/native JS evidence; not extracted scanner or a preservation proof.
use core_ir::*;
use std::{
    io::Write,
    process::{Command, Stdio},
};
fn t() -> Type {
    Type::UInt(UInt::Usize)
}
fn v(n: usize) -> ValueId {
    ValueId(n)
}
fn instruction(n: usize, operation: Operation) -> Instruction {
    Instruction {
        result: v(n),
        operation,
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
                .enumerate()
                .map(|(n, ty)| (v(n), *ty))
                .collect(),
            instructions,
            terminator: Terminator::Return(v(returned)),
        }],
        parameters,
        result,
    }
}
fn functions() -> Vec<Function> {
    vec![
        function(
            vec![Type::ByteSlice],
            t(),
            vec![instruction(1, Operation::ByteSliceLength(v(0)))],
            1,
        ),
        function(
            vec![Type::ByteSlice, t()],
            Type::UInt(UInt::U8),
            vec![instruction(
                2,
                Operation::ByteSliceGet {
                    slice: v(0),
                    index: v(1),
                },
            )],
            2,
        ),
        function(
            vec![Type::ByteSlice, t()],
            Type::UInt(UInt::U8),
            vec![
                instruction(2, Operation::Copy(v(0))),
                instruction(
                    3,
                    Operation::ByteSliceGet {
                        slice: v(2),
                        index: v(1),
                    },
                ),
            ],
            3,
        ),
        function(
            vec![Type::ByteSlice, t()],
            Type::UInt(UInt::U8),
            vec![
                instruction(
                    2,
                    Operation::Call {
                        function: FunctionId(4),
                        arguments: vec![v(0)],
                    },
                ),
                instruction(
                    3,
                    Operation::ByteSliceGet {
                        slice: v(2),
                        index: v(1),
                    },
                ),
            ],
            3,
        ),
        function(
            vec![Type::ByteSlice],
            Type::ByteSlice,
            vec![instruction(1, Operation::Copy(v(0)))],
            1,
        ),
    ]
}
fn unit(profile: PointerWidth) -> CompilationUnit {
    CompilationUnit::validate(
        functions(),
        ["length", "get", "copyGet", "called"]
            .into_iter()
            .enumerate()
            .map(|(n, name)| Export {
                name: name.into(),
                function: FunctionId(n),
            })
            .collect(),
        Boundary::CheckedRustScalars,
        profile,
    )
    .unwrap()
}
fn run(source: &str, checks: &str) {
    let script = format!(
        "import assert from'node:assert/strict';let source='';for await(const chunk of process.stdin)source+=chunk;const m=await import('data:text/javascript,'+encodeURIComponent(source));{checks}"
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
    let p = child.wait_with_output().unwrap();
    assert!(p.status.success(), "{}", String::from_utf8_lossy(&p.stderr));
}
#[test]
fn utf8_views_preserve_native_length_bytes_and_bounds() {
    for profile in [PointerWidth::Bits32, PointerWidth::Bits64] {
        let len = function(
            vec![Type::Str],
            t(),
            vec![
                instruction(1, Operation::StrAsBytes(v(0))),
                instruction(2, Operation::ByteSliceLength(v(1))),
            ],
            2,
        );
        let get = function(
            vec![Type::Str, t()],
            Type::UInt(UInt::U8),
            vec![
                instruction(2, Operation::StrAsBytes(v(0))),
                instruction(
                    3,
                    Operation::ByteSliceGet {
                        slice: v(2),
                        index: v(1),
                    },
                ),
            ],
            3,
        );
        let unit = CompilationUnit::validate(
            vec![len, get],
            vec![
                Export {
                    name: "length".into(),
                    function: FunctionId(0),
                },
                Export {
                    name: "get".into(),
                    function: FunctionId(1),
                },
            ],
            Boundary::CheckedRustText,
            profile,
        )
        .unwrap();
        let module = backend_js::lower_unit(&unit).unwrap();
        let mut script = String::new();
        for text in ["", "abc", "a\0z", "é", "e\u{301}", "\u{feff}🦀あ"] {
            let input = Value::Str(text.into());
            let literal: String = text.encode_utf16().map(|u| format!("\\u{u:04x}")).collect();
            assert_eq!(
                unit.execute(FunctionId(0), std::slice::from_ref(&input), 100),
                Ok(Value::UInt {
                    ty: UInt::Usize,
                    value: text.len() as u64
                })
            );
            script += &format!("assert.equal(m.length('{literal}'),{});", text.len());
            for index in 0..=text.len() {
                let args = [
                    input.clone(),
                    Value::UInt {
                        ty: UInt::Usize,
                        value: index as u64,
                    },
                ];
                let got = unit.execute(FunctionId(1), &args, 100);
                if let Some(&byte) = text.as_bytes().get(index) {
                    assert_eq!(
                        got,
                        Ok(Value::UInt {
                            ty: UInt::U8,
                            value: u64::from(byte)
                        })
                    );
                    script += &format!("assert.equal(m.get('{literal}',{index}),{byte});");
                } else {
                    assert_eq!(got, Err(ExecutionError::Trap(Trap::IndexOutOfBounds)));
                    script +=
                        &format!("assert.throws(()=>m.get('{literal}',{index}),/Rust panic/);");
                }
            }
        }
        script += r"for (const s of ['\ud800', 'x\udc00', 1, null]) assert.throws(()=>m.length(s), TypeError);";
        run(module.source(), &script);
    }
}

#[test]
fn byte_views_length_checked_get_copies_and_closed_calls_match_core_both_profiles() {
    for profile in [PointerWidth::Bits32, PointerWidth::Bits64] {
        let unit = unit(profile);
        let module = backend_js::lower_unit(&unit).unwrap();
        let mut indices = vec![0, 1, 2, 3, u64::from(u32::MAX)];
        if profile == PointerWidth::Bits64 {
            indices.extend([1u64 << 32, (1u64 << 53) - 1, 1u64 << 53, u64::MAX]);
        }
        let mut rows = vec![];
        for id in [1, 2, 3] {
            for &index in &indices {
                let result = unit.execute(
                    FunctionId(id),
                    &[
                        Value::bytes(vec![7, 11, 255]),
                        Value::UInt {
                            ty: UInt::Usize,
                            value: index,
                        },
                    ],
                    100,
                );
                let expected = if index < 3 {
                    let value = [7, 11, 255][index as usize];
                    assert_eq!(
                        result,
                        Ok(Value::UInt {
                            ty: UInt::U8,
                            value
                        })
                    );
                    value.to_string()
                } else {
                    assert_eq!(result, Err(ExecutionError::Trap(Trap::IndexOutOfBounds)));
                    "panic".into()
                };
                rows.push(format!("[{id},{index}n,\"{expected}\"]"));
            }
        }
        assert_eq!(
            unit.execute(FunctionId(0), &[Value::bytes(vec![])], 100),
            Ok(Value::UInt {
                ty: UInt::Usize,
                value: 0
            })
        );
        run(
            module.source(),
            &format!(
                r#"
   const names={{1:'get',2:'copyGet',3:'called'}},view=new Uint8Array([7,11,255]);
   for(const [id,wide,expected] of [{}]){{const index=wide<=9007199254740991n?Number(wide):wide;if(expected==='panic')assert.throws(()=>m[names[id]](view,index),e=>e.constructor===Error&&e.message==='Rust panic');else assert.equal(String(m[names[id]](view,index)),expected);}}
   assert.equal(m.length(view),3);assert.equal(m.length(new Uint8Array()),0);assert.throws(()=>m.get(new Uint8Array(),0),e=>e.message==='Rust panic');view[0]=91;assert.equal(m.copyGet(view,-0),91);assert.equal(m.called(view,0),91);assert.equal(m.get(view.subarray(1),0),11);assert.equal(m.get(Buffer.from([42]),0),42);
  "#,
                rows.join(",")
            ),
        );
    }
}
#[test]
fn byte_view_public_boundary_is_exact_p_policy_and_index_abi_stays_canonical() {
    let module = backend_js::lower_unit(&unit(PointerWidth::Bits64)).unwrap();
    run(
        module.source(),
        r#"
  const type=e=>e.constructor===TypeError&&e.message==='Expected a Rust byte slice';let coerced=0;const hostile={[Symbol.toPrimitive](){coerced++;return 1;}};
  for(const slice of [hostile,[],new ArrayBuffer(2),new DataView(new ArrayBuffer(2)),new Uint8ClampedArray(2),'x',undefined])assert.throws(()=>m.get(slice,0),type);assert.equal(coerced,0);
  assert.throws(()=>m.length(new Proxy(new Uint8Array(1),{})),e=>e.constructor===TypeError&&e.message!=='Expected a Rust byte slice');const fake=Object.create(Uint8Array.prototype);Object.defineProperty(fake,'length',{value:0});assert.equal(m.length(fake),0);assert.throws(()=>m.get(fake,0),e=>e.message==='Rust panic');
  for(const name of ['copyGet','called']){const live=new Uint8Array([1]);let reads=0;Object.defineProperty(live,'length',{get(){if(++reads===2)live[0]=19;return 1;}});assert.equal(m[name](live,0),19);assert.equal(reads,2);}
  const view=new Uint8Array([3]);for(const x of [hostile,'0',null,undefined,true,NaN,Infinity,-1,0.5,9007199254740992,2n**64n])assert.throws(()=>m.get(view,x),RangeError);assert.equal(coerced,0);assert.equal(m.get(view,0n),3);
  const original=Number,converted=[];function tracked(n){converted.push(n);return original(n);}tracked.isInteger=original.isInteger;globalThis.Number=tracked;
  try{assert.throws(()=>m.get(view,18446744073709551615n),e=>e.message==='Rust panic');assert.equal(converted.length,0);assert.equal(m.get(view,0n),3);assert.deepEqual(converted,[0n]);}finally{globalThis.Number=original;}
 "#,
    );
}
#[test]
fn public_slice_results_and_aggregate_literals_do_not_gain_admission() {
    for profile in [PointerWidth::Bits32, PointerWidth::Bits64] {
        let funcs = functions();
        let exported = CompilationUnit::validate(
            funcs,
            vec![Export {
                name: "escape".into(),
                function: FunctionId(4),
            }],
            Boundary::CheckedRustScalars,
            profile,
        )
        .unwrap();
        assert!(matches!(
            backend_js::lower_unit(&exported),
            Err(backend_js::LoweringError::UnsupportedSignature)
        ));
        let literal = function(
            vec![],
            Type::ByteSlice,
            vec![instruction(0, Operation::Literal(Value::bytes(vec![1])))],
            0,
        );
        assert!(literal.validate(profile).is_err());
        let fields = CompilationUnit::validate_with_records(
            functions(),
            vec![Export {
                name: "length".into(),
                function: FunctionId(0),
            }],
            Boundary::CheckedRustScalars,
            profile,
            vec![RecordLayout {
                fields: vec![RecordField {
                    name: "slice".into(),
                    ty: Type::ByteSlice,
                }],
            }],
        );
        assert!(matches!(
            fields,
            Err(core_ir::UnitError::Records(
                core_ir::RecordError::ByteSliceField {
                    record: RecordId(0),
                    field: 0
                }
            ))
        ));
        let admitted = unit(profile);
        assert!(backend_js::lower_checked_u32_add(&admitted.functions()[1], "get").is_err());
    }
}

#[test]
fn literal_byte_guard_reads_live_length_and_requires_the_exact_widening() {
    for profile in [PointerWidth::Bits32, PointerWidth::Bits64] {
        let make = |index| {
            let f = function(
                vec![Type::ByteSlice, t()],
                Type::UInt(UInt::U8),
                vec![
                    instruction(
                        2,
                        Operation::Literal(Value::UInt {
                            ty: UInt::U32,
                            value: 1,
                        }),
                    ),
                    instruction(
                        3,
                        Operation::Cast {
                            value: v(2),
                            target: UInt::Usize,
                        },
                    ),
                    instruction(4, Operation::ByteSliceGet { slice: v(0), index }),
                ],
                4,
            );
            let unit = CompilationUnit::validate(
                vec![f],
                vec![Export {
                    name: "read".into(),
                    function: FunctionId(0),
                }],
                Boundary::CheckedRustScalars,
                profile,
            )
            .unwrap();
            backend_js::lower_unit(&unit).unwrap()
        };
        let literal = make(v(3));
        assert_eq!(
            literal.source().contains("byteIndex"),
            !cfg!(feature = "compact-control")
        );
        run(
            literal.source(),
            r#"
            const failure = new Error('cut');
            for (const [length, cut] of [[2, 0], [1, 0], [0, 0], [2, 1], [2, 2], [2, 3]]) {
                const trace = [];
                const view = new Proxy(new Uint8Array(2), {get(_, name) {
                    trace.push(name);
                    if (trace.length === cut) throw failure;
                    return name === 'length' ? (trace.length === 1 ? 0 : length) : 88;
                }});
                if (cut) assert.throws(() => m.read(view, 0), e => e === failure);
                else if (length <= 1) assert.throws(() => m.read(view, 0), e => e.message === 'Rust panic');
                else assert.equal(m.read(view, 0), 88);
                assert.deepEqual(trace, ['length','length','1'].slice(0, cut || (length <= 1 ? 2 : 3)));
            }
            "#,
        );
        // An adjacent literal belonging to another SSA value proves nothing.
        let dynamic = make(v(1));
        assert!(dynamic.source().contains("byteIndex"));
        run(
            dynamic.source(),
            r#"
            assert.equal(m.read(Uint8Array.of(7, 11), 0), 7);
            assert.throws(() => m.read(Uint8Array.of(7, 11), 2), e => e.message === 'Rust panic');
            "#,
        );
    }
}

#[test]
fn byte_read_bounds_and_checked_rhs_keep_source_error_order() {
    for profile in [PointerWidth::Bits32, PointerWidth::Bits64] {
        let get = instruction(
            2,
            Operation::ByteSliceGet {
                slice: v(0),
                index: v(1),
            },
        );
        let arithmetic = vec![
            instruction(
                3,
                Operation::Literal(Value::UInt {
                    ty: UInt::U32,
                    value: u32::MAX.into(),
                }),
            ),
            instruction(
                4,
                Operation::Literal(Value::UInt {
                    ty: UInt::U32,
                    value: 1,
                }),
            ),
            instruction(
                5,
                Operation::Binary {
                    ty: UInt::U32,
                    op: Arithmetic::Add,
                    overflow: Overflow::Checked,
                    left: v(3),
                    right: v(4),
                },
            ),
        ];
        let mut first = vec![get.clone()];
        first.extend(arithmetic.clone());
        let mut second = arithmetic;
        second.push(get);
        let unit = CompilationUnit::validate(
            vec![
                function(vec![Type::ByteSlice, t()], Type::UInt(UInt::U32), first, 5),
                function(vec![Type::ByteSlice, t()], Type::UInt(UInt::U32), second, 5),
            ],
            vec![
                Export {
                    name: "getFirst".into(),
                    function: FunctionId(0),
                },
                Export {
                    name: "overflowFirst".into(),
                    function: FunctionId(1),
                },
            ],
            Boundary::CheckedRustScalars,
            profile,
        )
        .unwrap();
        let args = [
            Value::bytes(vec![]),
            Value::UInt {
                ty: UInt::Usize,
                value: 0,
            },
        ];
        assert_eq!(
            unit.execute(FunctionId(0), &args, 100),
            Err(ExecutionError::Trap(Trap::IndexOutOfBounds))
        );
        assert_eq!(
            unit.execute(FunctionId(1), &args, 100),
            Err(ExecutionError::Trap(Trap::Overflow))
        );
        run(
            backend_js::lower_unit(&unit).unwrap().source(),
            r#"
          const marker=new Error('length read'),view=new Uint8Array([1]);let reads=0;
          Object.defineProperty(view,'length',{get(){reads++;if(reads===2)throw marker;return 1;}});
          assert.throws(()=>m.getFirst(view,0),e=>e===marker);assert.equal(reads,2);
          reads=0;assert.throws(()=>m.overflowFirst(view,0),e=>e.constructor===Error&&e.message==='Rust panic');assert.equal(reads,1);
        "#,
        );
    }
}

fn bounded_unit(fs: Vec<Function>, width: PointerWidth) -> CompilationUnit {
    CompilationUnit::validate(
        fs,
        vec![Export {
            name: "look".into(),
            function: FunctionId(0),
        }],
        Boundary::CheckedRustScalars,
        width,
    )
    .unwrap()
}

#[test]
fn bounded_byte_offsets_check_every_private_argument_and_both_widths() {
    let word = Type::UInt(UInt::U32);
    let byte = Type::UInt(UInt::U8);
    let getter = function(
        vec![Type::ByteSlice, word],
        byte,
        vec![
            instruction(
                2,
                Operation::Cast {
                    value: v(1),
                    target: UInt::Usize,
                },
            ),
            instruction(
                3,
                Operation::ByteSliceGet {
                    slice: v(0),
                    index: v(2),
                },
            ),
        ],
        3,
    );
    let caller = |arg| {
        function(
            vec![Type::ByteSlice, word],
            byte,
            vec![
                instruction(
                    2,
                    Operation::Cast {
                        value: v(1),
                        target: UInt::Usize,
                    },
                ),
                instruction(
                    3,
                    Operation::ByteSliceGet {
                        slice: v(0),
                        index: v(2),
                    },
                ),
                // A getter can return something other than a byte. Widening the
                // result is not a trusted u32 origin for a later read.
                instruction(
                    4,
                    Operation::Cast {
                        value: v(3),
                        target: UInt::U32,
                    },
                ),
                instruction(
                    5,
                    Operation::Call {
                        function: FunctionId(1),
                        arguments: vec![v(0), arg],
                    },
                ),
            ],
            5,
        )
    };
    for width in [PointerWidth::Bits32, PointerWidth::Bits64] {
        let bounded = bounded_unit(vec![caller(v(1)), getter.clone()], width);
        assert!(matches!(
            backend_js::bounded_byte_reads(&bounded),
            Some(backend_js::ByteReads::BoundedWords { reuse_guard: false })
        ));
        let from_getter = bounded_unit(vec![caller(v(4)), getter.clone()], width);
        assert!(backend_js::bounded_byte_reads(&from_getter).is_none());
        assert!(backend_js::bounded_byte_reads(&unit(width)).is_none());
        for reuse_guard in [true, false] {
            let read = |fs| {
                backend_js::lower_unit_with_byte_reads(
                    &bounded_unit(fs, width),
                    backend_js::ByteReads::BoundedWords { reuse_guard },
                )
            };
            read(vec![caller(v(1)), getter.clone()]).unwrap();
            assert!(matches!(
                read(vec![caller(v(4)), getter.clone()]),
                Err(backend_js::LoweringError::UnsupportedSignature)
            ));
        }
    }
}

#[test]
fn every_incoming_offset_must_be_a_word_even_on_a_back_edge() {
    let bytes = Type::ByteSlice;
    let word = Type::UInt(UInt::U32);
    let byte = Type::UInt(UInt::U8);
    let loop_block = |back| Function {
        parameters: vec![bytes, word, Type::Bool],
        result: byte,
        blocks: vec![
            Block {
                parameters: vec![(v(0), bytes), (v(1), word), (v(2), Type::Bool)],
                instructions: vec![instruction(
                    3,
                    Operation::Cast {
                        value: v(1),
                        target: UInt::Usize,
                    },
                )],
                terminator: Terminator::Jump(Edge {
                    target: BlockId(1),
                    arguments: vec![v(0), v(3), v(2)],
                }),
            },
            Block {
                parameters: vec![(v(4), bytes), (v(5), t()), (v(6), Type::Bool)],
                instructions: vec![
                    instruction(7, Operation::ByteSliceLength(v(4))),
                    instruction(8, Operation::Copy(back)),
                    instruction(
                        9,
                        Operation::ByteSliceGet {
                            slice: v(4),
                            index: v(5),
                        },
                    ),
                ],
                terminator: Terminator::Branch {
                    condition: v(6),
                    yes: Edge {
                        target: BlockId(1),
                        arguments: vec![v(4), v(8), v(6)],
                    },
                    no: Edge {
                        target: BlockId(2),
                        arguments: vec![v(9)],
                    },
                },
            },
            Block {
                parameters: vec![(v(10), byte)],
                instructions: vec![],
                terminator: Terminator::Return(v(10)),
            },
        ],
    };
    for width in [PointerWidth::Bits32, PointerWidth::Bits64] {
        for reuse_guard in [false, true] {
            let read = |back| {
                backend_js::lower_unit_with_byte_reads(
                    &bounded_unit(vec![loop_block(back)], width),
                    backend_js::ByteReads::BoundedWords { reuse_guard },
                )
            };
            read(v(5)).unwrap();
            assert!(matches!(
                read(v(7)),
                Err(backend_js::LoweringError::UnsupportedSignature)
            ));
        }
    }
}
