//! Handbuilt Core backend conformance; these are not extracted Rust programs.
#[path = "arrays/static_bytes.rs"]
mod static_bytes;

use core_ir::*;
use std::{
    fs,
    process::Command,
    sync::atomic::{AtomicUsize, Ordering},
};
fn v(n: usize) -> ValueId {
    ValueId(n)
}
fn i(n: usize, operation: Operation) -> Instruction {
    Instruction {
        result: v(n),
        operation,
    }
}
fn u(ty: UInt, value: u64) -> Value {
    Value::UInt { ty, value }
}
fn t(element: UInt, length: u64) -> Type {
    Type::Array { element, length }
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
                .map(|(n, &ty)| (v(n), ty))
                .collect(),
            instructions,
            terminator: Terminator::Return(v(returned)),
        }],
        parameters,
        result,
    }
}
fn run(source: &str, script: &str) {
    static NEXT: AtomicUsize = AtomicUsize::new(0);
    let dir = std::env::temp_dir().join(format!(
        "core-arrays-{}-{}",
        std::process::id(),
        NEXT.fetch_add(1, Ordering::Relaxed)
    ));
    fs::create_dir(&dir).unwrap();
    let path = dir.join("generated.mjs");
    fs::write(&path, source).unwrap();
    let output=Command::new("node").args(["--input-type=module","--eval", &format!("import assert from 'node:assert/strict'; import{{pathToFileURL}}from'node:url'; const m=await import(pathToFileURL(process.argv[1])); {script}")]).arg(&path).output().unwrap();
    fs::remove_dir_all(dir).unwrap();
    assert!(
        output.status.success(),
        "{}",
        String::from_utf8_lossy(&output.stderr)
    );
}
fn private(f: &ValidatedFunction) -> String {
    let generated = backend_js::lower_scalar_private(f).unwrap();
    format!(
        "{}\nexport {{ {} as run }};",
        generated.module.source(),
        generated.entry_name
    )
}
fn js(n: u64) -> String {
    if n > js_tooling::MAX_SAFE_INTEGER {
        format!("{n}n")
    } else {
        n.to_string()
    }
}
fn maximum(element: UInt, profile: PointerWidth) -> u64 {
    match (element, profile) {
        (UInt::U8, _) => 255,
        (UInt::U32, _) | (UInt::Usize, PointerWidth::Bits32) => u32::MAX.into(),
        _ => u64::MAX,
    }
}
#[test]
fn get_setcopy_and_snapshot_immutability_match_core_for_all_widths_and_profiles() {
    for profile in [PointerWidth::Bits32, PointerWidth::Bits64] {
        for element in [UInt::U8, UInt::U32, UInt::Usize] {
            let ty = t(element, 3);
            let max = maximum(element, profile);
            let original =
                Value::array(element, vec![u(element, 0), u(element, 1), u(element, max)]);
            let set = function(
                vec![ty, Type::UInt(UInt::Usize), Type::UInt(element)],
                ty,
                vec![
                    i(3, Operation::Copy(v(0))),
                    i(
                        4,
                        Operation::ArraySetCopy {
                            array: v(3),
                            index: v(1),
                            value: v(2),
                        },
                    ),
                ],
                4,
            )
            .validate(profile)
            .unwrap();
            let get = function(
                vec![ty, Type::UInt(UInt::Usize)],
                Type::UInt(element),
                vec![i(
                    2,
                    Operation::ArrayGet {
                        array: v(0),
                        index: v(1),
                    },
                )],
                2,
            )
            .validate(profile)
            .unwrap();
            let mut assertions = String::new();
            for index in 0..3u64 {
                assert_eq!(
                    get.execute(&[original.clone(), u(UInt::Usize, index)]),
                    Ok(u(element, [0, 1, max][index as usize]))
                );
                let mut expected = vec![u(element, 0), u(element, 1), u(element, max)];
                expected[index as usize] = u(element, max);
                assert_eq!(
                    set.execute(&[original.clone(), u(UInt::Usize, index), u(element, max)]),
                    Ok(Value::array(element, expected))
                );
                assertions.push_str(&format!("const a{index}=[0,1,{}]; const b{index}=m.run(a{index},{index},{}); assert.notEqual(a{index},b{index}); assert.deepEqual(a{index},[0,1,{}]); assert.equal(b{index}[{index}],{}); const c{index}=m.run(b{index},0,1); assert.notEqual(b{index},c{index}); assert.equal(b{index}[{index}],{});",js(max),js(max),js(max),js(max),js(max)));
            }
            for index in [3, u32::MAX.into(), maximum(UInt::Usize, profile)] {
                assert_eq!(
                    get.execute(&[original.clone(), u(UInt::Usize, index)]),
                    Err(ExecutionError::Trap(Trap::IndexOutOfBounds))
                );
                assert_eq!(
                    set.execute(&[original.clone(), u(UInt::Usize, index), u(element, 0)]),
                    Err(ExecutionError::Trap(Trap::IndexOutOfBounds))
                );
                assertions.push_str(&format!(
                    "assert.throws(()=>m.run([0,1,{}],{},0),/Rust panic/);",
                    js(max),
                    js(index)
                ));
            }
            assertions.push_str("const signed=[-0,1,2]; const kept=m.run(signed,1,0); assert(Object.is(kept[0],-0)); const changed=m.run(signed,-0,-0); assert(Object.is(changed[0],-0)); assert(Object.is(signed[0],-0));");
            run(&private(&set), &assertions);
            run(
                &private(&get),
                &format!(
                    "const a=[0,1,{}]; for (const index of [0,0n,-0,1,1n,2,2n]) assert.equal(m.run(a,index),a[Number(index)]); assert(Object.is(m.run([-0,1,2],0),-0));",
                    js(max)
                ),
            );
        }
    }
}
#[test]
fn compact_literal_slot_requires_the_same_fresh_array_and_a_valid_index() {
    let word = UInt::U32;
    for profile in [PointerWidth::Bits32, PointerWidth::Bits64] {
        let make = |array, index, slot| {
            function(
                vec![
                    Type::UInt(word),
                    Type::UInt(word),
                    t(word, 2),
                    Type::UInt(UInt::Usize),
                ],
                Type::UInt(word),
                vec![
                    i(
                        4,
                        Operation::Binary {
                            ty: word,
                            op: Arithmetic::Sub,
                            overflow: Overflow::Checked,
                            left: v(0),
                            right: v(1),
                        },
                    ),
                    i(
                        5,
                        Operation::Array {
                            element: word,
                            values: vec![v(4), v(0)],
                        },
                    ),
                    i(6, Operation::Literal(u(word, slot))),
                    i(
                        7,
                        Operation::Cast {
                            value: v(6),
                            target: UInt::Usize,
                        },
                    ),
                    i(8, Operation::ArrayGet { array, index }),
                ],
                8,
            )
            .validate(profile)
            .unwrap()
        };
        let execute = |f: &ValidatedFunction, x, y| {
            f.execute(&[
                u(word, x),
                u(word, y),
                Value::array(word, vec![u(word, 7), u(word, 9)]),
                u(UInt::Usize, 0),
            ])
        };
        let selected = make(v(5), v(7), 1);
        let js = private(&selected);
        assert_eq!(
            js.contains("Number.isInteger"),
            !cfg!(feature = "compact-control")
        );
        assert_eq!(execute(&selected, 8, 3), Ok(u(word, 8)));
        assert_eq!(
            execute(&selected, 2, 3),
            Err(ExecutionError::Trap(Trap::Underflow))
        );
        run(
            &js,
            "assert.equal(m.run(8,3,[7,9],0),8); assert.throws(()=>m.run(2,3,[7,9],0),/Rust panic/);",
        );
        for (array, index, expected) in [(v(2), v(7), 9), (v(5), v(3), 5)] {
            let decoy = make(array, index, 1);
            assert_eq!(execute(&decoy, 8, 3), Ok(u(word, expected)));
            let js = private(&decoy);
            assert!(js.contains("Number.isInteger"));
            run(
                &js,
                &format!("assert.equal(m.run(8,3,[7,9],0),{expected});"),
            );
        }
        for index in [2, u64::from(u32::MAX)] {
            let outside = make(v(5), v(7), index);
            assert_eq!(
                execute(&outside, 8, 3),
                Err(ExecutionError::Trap(Trap::IndexOutOfBounds))
            );
            assert_eq!(
                execute(&outside, 2, 3),
                Err(ExecutionError::Trap(Trap::Underflow))
            );
            run(
                &private(&outside),
                "assert.throws(()=>m.run(8,3,[7,9],0),/Rust panic/);",
            );
        }
    }
}

#[test]
fn full_width_checks_precede_conversion_and_copy_reads() {
    let ty = t(UInt::Usize, 2);
    let set = function(
        vec![ty, Type::UInt(UInt::Usize), Type::UInt(UInt::Usize)],
        ty,
        vec![i(
            3,
            Operation::ArraySetCopy {
                array: v(0),
                index: v(1),
                value: v(2),
            },
        )],
        3,
    )
    .validate(PointerWidth::Bits64)
    .unwrap();
    let get = function(
        vec![ty, Type::UInt(UInt::Usize)],
        Type::UInt(UInt::Usize),
        vec![i(
            2,
            Operation::ArrayGet {
                array: v(0),
                index: v(1),
            },
        )],
        2,
    )
    .validate(PointerWidth::Bits64)
    .unwrap();
    let script = r#"
        const RealNumber=Number; let conversions=0,reads=0,coercions=0;
        globalThis.Number=new Proxy(RealNumber,{apply(target,self,args){conversions++;return Reflect.apply(target,self,args)}});
        const a=new Proxy([0,18446744073709551615n],{get(target,key){reads++;return Reflect.get(target,key)}});
        const hostile={valueOf(){coercions++;throw Error('coerced')},toString(){coercions++;throw Error('coerced')}};
        for(const index of [2n,9007199254740993n,18446744073709551615n,-1n,-(1n<<200n),1n<<200n,'constructor',Symbol(),hostile,NaN,Infinity,0.5,-1]) {
            assert.throws(()=>m.run(a,index,0),/Rust panic/); assert.equal(conversions,0); assert.equal(reads,0); assert.equal(coercions,0);
        }
        const result=m.run(a,1n,9007199254740993n); assert.equal(conversions,1); assert.equal(result[1],9007199254740993n); assert.equal(reads,2);
        assert.equal(a[1],18446744073709551615n); globalThis.Number=RealNumber;
    "#;
    run(&private(&set), script);
    run(
        &private(&get),
        "let reads=0;const a=new Proxy([0,1],{get(){reads++;throw Error('target read')}}); assert.throws(()=>m.run(a,18446744073709551615n),/Rust panic/);assert.equal(reads,0);assert.throws(()=>m.run(a,0),/target read/);",
    );
}
#[test]
fn literals_static_lengths_empty_arrays_and_private_identity() {
    for profile in [PointerWidth::Bits32, PointerWidth::Bits64] {
        for element in [UInt::U8, UInt::U32, UInt::Usize] {
            let max = maximum(element, profile);
            let f = function(
                vec![],
                Type::UInt(element),
                vec![
                    i(0, Operation::Literal(u(element, max))),
                    i(
                        1,
                        Operation::Array {
                            element,
                            values: vec![v(0)],
                        },
                    ),
                    i(2, Operation::Literal(u(UInt::Usize, 0))),
                    i(
                        3,
                        Operation::ArrayGet {
                            array: v(1),
                            index: v(2),
                        },
                    ),
                ],
                3,
            )
            .validate(profile)
            .unwrap();
            assert_eq!(f.execute(&[]), Ok(u(element, max)));
            run(&private(&f), &format!("assert.equal(m.run(),{});", js(max)));
            let empty = function(
                vec![],
                Type::UInt(UInt::Usize),
                vec![
                    i(
                        0,
                        Operation::Array {
                            element,
                            values: vec![],
                        },
                    ),
                    i(1, Operation::ArrayLength(v(0))),
                ],
                1,
            )
            .validate(profile)
            .unwrap();
            assert_eq!(empty.execute(&[]), Ok(u(UInt::Usize, 0)));
            run(&private(&empty), "assert.equal(m.run(),0);");
            let length = function(
                vec![t(element, 2)],
                Type::UInt(UInt::Usize),
                vec![i(1, Operation::ArrayLength(v(0)))],
                1,
            )
            .validate(profile)
            .unwrap();
            run(
                &private(&length),
                "assert.equal(m.run(new Proxy([0,1],{get(){throw Error('no property read')}})),2);",
            );
            let identity = function(
                vec![t(element, 0)],
                t(element, 0),
                vec![i(1, Operation::Copy(v(0)))],
                1,
            )
            .validate(profile)
            .unwrap();
            run(&private(&identity), "const a=[];assert.equal(m.run(a),a);");
            let empty_set = function(
                vec![t(element, 0), Type::UInt(UInt::Usize), Type::UInt(element)],
                t(element, 0),
                vec![i(
                    3,
                    Operation::ArraySetCopy {
                        array: v(0),
                        index: v(1),
                        value: v(2),
                    },
                )],
                3,
            )
            .validate(profile)
            .unwrap();
            assert_eq!(
                empty_set.execute(&[
                    Value::array(element, vec![]),
                    u(UInt::Usize, 0),
                    u(element, 0)
                ]),
                Err(ExecutionError::Trap(Trap::IndexOutOfBounds))
            );
            run(
                &private(&empty_set),
                "assert.throws(()=>m.run(new Proxy([],{get(){throw Error('copy read')}}),0n,0),/Rust panic/);",
            );
        }
    }
}

#[test]
fn closed_calls_and_cyclic_transfers_keep_old_array_snapshots() {
    for profile in [PointerWidth::Bits32, PointerWidth::Bits64] {
        for element in [UInt::U8, UInt::U32, UInt::Usize] {
            let scalar = Type::UInt(element);
            let index = Type::UInt(UInt::Usize);
            let arr = t(element, 2);
            let max = maximum(element, profile);
            let main = function(
                vec![index, scalar],
                Type::Record(RecordId(0)),
                vec![
                    i(2, Operation::Literal(u(element, 0))),
                    i(3, Operation::Literal(u(element, max))),
                    i(
                        4,
                        Operation::Array {
                            element,
                            values: vec![v(2), v(3)],
                        },
                    ),
                    i(5, Operation::Literal(u(UInt::U32, 2))),
                    i(
                        6,
                        Operation::Call {
                            function: FunctionId(1),
                            arguments: vec![v(4), v(0), v(1), v(5)],
                        },
                    ),
                    i(
                        7,
                        Operation::ArrayGet {
                            array: v(4),
                            index: v(0),
                        },
                    ),
                    i(
                        8,
                        Operation::ArrayGet {
                            array: v(6),
                            index: v(0),
                        },
                    ),
                    i(
                        9,
                        Operation::Record {
                            record: RecordId(0),
                            fields: vec![v(7), v(8)],
                        },
                    ),
                ],
                9,
            );
            let loop_fn = Function {
                parameters: vec![arr, index, scalar, Type::UInt(UInt::U32)],
                result: arr,
                blocks: vec![
                    Block {
                        parameters: vec![
                            (v(0), arr),
                            (v(1), index),
                            (v(2), scalar),
                            (v(3), Type::UInt(UInt::U32)),
                        ],
                        instructions: vec![
                            i(4, Operation::Literal(u(UInt::U32, 0))),
                            i(
                                5,
                                Operation::Compare {
                                    ty: Type::UInt(UInt::U32),
                                    op: Comparison::Greater,
                                    left: v(3),
                                    right: v(4),
                                },
                            ),
                        ],
                        terminator: Terminator::Branch {
                            condition: v(5),
                            yes: Edge {
                                target: BlockId(1),
                                arguments: vec![v(0), v(1), v(2), v(3)],
                            },
                            no: Edge {
                                target: BlockId(2),
                                arguments: vec![v(0)],
                            },
                        },
                    },
                    Block {
                        parameters: vec![
                            (v(10), arr),
                            (v(11), index),
                            (v(12), scalar),
                            (v(13), Type::UInt(UInt::U32)),
                        ],
                        instructions: vec![
                            i(
                                14,
                                Operation::ArraySetCopy {
                                    array: v(10),
                                    index: v(11),
                                    value: v(12),
                                },
                            ),
                            i(15, Operation::Literal(u(UInt::U32, 1))),
                            i(
                                16,
                                Operation::Binary {
                                    ty: UInt::U32,
                                    op: Arithmetic::Sub,
                                    overflow: Overflow::Checked,
                                    left: v(13),
                                    right: v(15),
                                },
                            ),
                        ],
                        terminator: Terminator::Jump(Edge {
                            target: BlockId(0),
                            arguments: vec![v(14), v(11), v(12), v(16)],
                        }),
                    },
                    Block {
                        parameters: vec![(v(20), arr)],
                        instructions: vec![],
                        terminator: Terminator::Return(v(20)),
                    },
                ],
            };
            let unit = CompilationUnit::validate_with_records(
                vec![main, loop_fn],
                vec![Export {
                    name: "run".into(),
                    function: FunctionId(0),
                }],
                Boundary::CheckedRustScalars,
                profile,
                vec![RecordLayout {
                    fields: vec![
                        RecordField {
                            name: "old".into(),
                            ty: scalar,
                        },
                        RecordField {
                            name: "new".into(),
                            ty: scalar,
                        },
                    ],
                }],
            )
            .unwrap();
            for ix in 0..2 {
                assert_eq!(
                    unit.execute(FunctionId(0), &[u(UInt::Usize, ix), u(element, 1)], 200),
                    Ok(Value::record(
                        RecordId(0),
                        vec![u(element, if ix == 0 { 0 } else { max }), u(element, 1)]
                    ))
                );
            }
            let generated = backend_js::lower_unit(&unit).unwrap();
            run(
                generated.source(),
                &format!(
                    "assert.deepEqual(m.run(0,1),{{old:0,new:1}});assert.deepEqual(m.run(1,1),{{old:{},new:1}});assert.throws(()=>m.run({},1),/Rust panic/);",
                    js(max),
                    js(maximum(UInt::Usize, profile))
                ),
            );
        }
    }
}

#[test]
fn instruction_error_order_is_preserved_even_when_array_result_is_unused() {
    for set in [false, true] {
        for bounds_first in [false, true] {
            let array_op = if set {
                Operation::ArraySetCopy {
                    array: v(0),
                    index: v(1),
                    value: v(2),
                }
            } else {
                Operation::ArrayGet {
                    array: v(0),
                    index: v(1),
                }
            };
            let arithmetic = Operation::Binary {
                ty: UInt::U32,
                op: Arithmetic::Sub,
                overflow: Overflow::Checked,
                left: v(2),
                right: v(3),
            };
            let ops = if bounds_first {
                vec![i(4, array_op), i(5, arithmetic)]
            } else {
                vec![i(5, arithmetic), i(4, array_op)]
            };
            let f = function(
                vec![
                    t(UInt::U32, 1),
                    Type::UInt(UInt::Usize),
                    Type::UInt(UInt::U32),
                    Type::UInt(UInt::U32),
                ],
                Type::UInt(UInt::U32),
                ops,
                2,
            )
            .validate(PointerWidth::Bits64)
            .unwrap();
            assert_eq!(
                f.execute(&[
                    Value::array(UInt::U32, vec![u(UInt::U32, 0)]),
                    u(UInt::Usize, u64::MAX),
                    u(UInt::U32, 0),
                    u(UInt::U32, 1)
                ]),
                Err(ExecutionError::Trap(if bounds_first {
                    Trap::IndexOutOfBounds
                } else {
                    Trap::Underflow
                }))
            );
            // A valid index reveals whether copying/reading happened before the
            // following arithmetic trap; the private Proxy is diagnostic only.
            run(
                &private(&f),
                &format!(
                    "let reads=0; const a=new Proxy([0],{{get(t,k){{reads++;return Reflect.get(t,k)}}}});assert.throws(()=>m.run(a,0n,0,1),/Rust panic/);assert.equal(reads,{});",
                    usize::from(bounds_first)
                ),
            );
        }
    }
}

fn byte_lookup(bytes: &[u8]) -> Function {
    let ty = Type::UInt(UInt::U8);
    let n = bytes.len();
    let mut steps: Vec<_> = bytes
        .iter()
        .enumerate()
        .map(|(k, &b)| i(k + 1, Operation::Literal(u(UInt::U8, b.into()))))
        .collect();
    steps.extend([
        i(
            n + 1,
            Operation::Array {
                element: UInt::U8,
                values: (1..=n).map(v).collect(),
            },
        ),
        i(
            n + 2,
            Operation::Cast {
                value: v(0),
                target: UInt::Usize,
            },
        ),
        i(
            n + 3,
            Operation::ArrayGet {
                array: v(n + 1),
                index: v(n + 2),
            },
        ),
    ]);
    function(vec![ty], ty, steps, n + 3)
}

fn lookup_unit(f: Function, width: PointerWidth) -> Result<CompilationUnit, UnitError> {
    CompilationUnit::validate(
        vec![f],
        vec![Export {
            name: "run".into(),
            function: FunctionId(0),
        }],
        Boundary::CheckedRustScalars,
        width,
    )
}

#[test]
fn closed_byte_table_has_one_dense_literal_and_checked_read_on_both_targets() {
    for width in [PointerWidth::Bits32, PointerWidth::Bits64] {
        for n in [1, 5, 255, 256] {
            let bytes: Vec<_> = (0..n).map(|ix| (97 * ix + 41) as u8).collect();
            let unit = lookup_unit(byte_lookup(&bytes), width).unwrap();
            for ix in 0..=255 {
                assert_eq!(
                    unit.functions()[0].execute(&[u(UInt::U8, ix)]),
                    bytes
                        .get(ix as usize)
                        .map(|&b| u(UInt::U8, b.into()))
                        .ok_or(ExecutionError::Trap(Trap::IndexOutOfBounds))
                );
            }
            let module = backend_js::lower_unit(&unit).unwrap();
            let js = module.source();
            let literal = format!("{bytes:?}").replace(' ', "");
            assert!(
                js.split_whitespace()
                    .collect::<String>()
                    .contains(&format!("={literal};"))
            );
            assert_eq!(js.matches("const ").count(), 3);
            assert!(js.contains(" >= ") && js.contains(".length"));
            run(
                js,
                &format!(
                    r#"
                const bytes = {literal};
                for (let ix = 0; ix < 256; ++ix) {{
                    if (ix < bytes.length) assert.equal(m.run(ix), bytes[ix]);
                    else assert.throws(() => m.run(ix), /Rust panic/);
                }}
                assert.equal(m.run(-0),bytes[0]);
                for (const bad of [-1,256,1.5,Infinity,NaN,0n,Symbol(),null,"0",[],new Number(0),
                        {{valueOf(){{assert.fail("coercion")}}}}]) {{
                    assert.throws(() => m.run(bad), RangeError);
                }}
            "#
                ),
            );
        }
    }
}

#[test]
fn closed_byte_table_never_absorbs_extra_uses_writes_or_traps() {
    let base = byte_lookup(&[1, 2, 3]);
    let check = |f, script: &str| {
        let unit = lookup_unit(f, PointerWidth::Bits64).unwrap();
        let module = backend_js::lower_unit(&unit).unwrap();
        assert!(!module.source().contains("_table"));
        run(module.source(), script);
    };
    for (slots, expected) in [
        ([3, 2, 1], "[3,2,1]"), // reversed
        ([1, 1, 3], "[1,1,3]"), // alias
        ([1, 0, 3], "[1,1,3]"), // input
    ] {
        let mut f = base.clone();
        f.blocks[0].instructions[3].operation = Operation::Array {
            element: UInt::U8,
            values: slots.map(v).to_vec(),
        };
        check(
            f,
            &format!("assert.deepEqual([0,1,2].map(m.run),{expected});"),
        );
    }
    let mut f = base.clone();
    f.blocks[0].instructions[4].operation = Operation::Cast {
        value: v(2),
        target: UInt::Usize,
    };
    check(f, "assert.equal(m.run(255),3);");
    let mut f = base.clone();
    f.blocks[0].terminator = Terminator::Return(v(1));
    check(
        f,
        "assert.equal(m.run(2),1); assert.throws(()=>m.run(3),/Rust panic/);",
    );
    let mut f = base.clone();
    f.blocks[0].instructions.insert(
        3,
        i(
            7,
            Operation::Binary {
                ty: UInt::U8,
                op: Arithmetic::Sub,
                overflow: Overflow::Checked,
                left: v(0),
                right: v(1),
            },
        ),
    );
    check(
        f,
        "assert.throws(()=>m.run(0),/Rust panic/); assert.equal(m.run(1),2);",
    );
    for (array, expected) in [(4, 2), (7, 2), (8, 1), (9, 3)] {
        let mut f = base.clone();
        let steps = &mut f.blocks[0].instructions;
        steps.pop();
        steps.extend([
            i(7, Operation::Copy(v(4))),
            i(
                8,
                Operation::ArraySetCopy {
                    array: v(7),
                    index: v(5),
                    value: v(1),
                },
            ),
            i(
                9,
                Operation::ArraySetCopy {
                    array: v(4),
                    index: v(5),
                    value: v(3),
                },
            ),
            i(
                6,
                Operation::ArrayGet {
                    array: v(array),
                    index: v(5),
                },
            ),
        ]);
        check(
            f,
            &format!(
                "assert.equal(m.run(1),{expected}); assert.throws(()=>m.run(3),/Rust panic/); assert.equal(m.run(1),{expected});"
            ),
        );
    }
    check(
        byte_lookup(&[]),
        "assert.throws(()=>m.run(0),/Rust panic/);",
    );
    check(byte_lookup(&[42; 257]), "assert.equal(m.run(255),42);");
}

#[test]
fn invalid_byte_tables_fail_validation_before_lowering() {
    let base = byte_lookup(&[1, 2, 3]);
    for step in [
        i(1, Operation::Literal(u(UInt::U8, 256))),
        i(2, Operation::Literal(u(UInt::U8, 1))), // duplicate definition
        i(1, Operation::Copy(v(999))),            // unbound
        i(1, Operation::Copy(v(2))),              // forward reference
    ] {
        let mut f = base.clone();
        f.blocks[0].instructions[0] = step;
        assert!(lookup_unit(f, PointerWidth::Bits64).is_err());
    }
}
