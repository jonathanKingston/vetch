//! Handbuilt validated-Core coverage. These fixtures do not claim Rust extraction.
use core_ir::*;
use std::{
    fs,
    process::Command,
    sync::atomic::{AtomicUsize, Ordering},
};
fn t(ty: UInt) -> Type {
    Type::UInt(ty)
}
fn v(n: usize) -> ValueId {
    ValueId(n)
}
fn i(n: usize, operation: Operation) -> Instruction {
    Instruction {
        result: v(n),
        operation,
    }
}
fn uint(ty: UInt, value: u64) -> Value {
    Value::UInt { ty, value }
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
                .map(|(n, t)| (v(n), *t))
                .collect(),
            instructions,
            terminator: Terminator::Return(v(returned)),
        }],
        parameters,
        result,
    }
}
fn unit(functions: Vec<Function>, names: Vec<String>, profile: PointerWidth) -> CompilationUnit {
    CompilationUnit::validate(
        functions,
        names
            .into_iter()
            .enumerate()
            .map(|(n, name)| Export {
                name,
                function: FunctionId(n),
            })
            .collect(),
        Boundary::CheckedRustScalars,
        profile,
    )
    .unwrap()
}
fn run(source: &str, script: &str) {
    static NEXT: AtomicUsize = AtomicUsize::new(0);
    let dir = std::env::temp_dir().join(format!(
        "core-unsigned-{}-{}",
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
fn maximum(ty: UInt, profile: PointerWidth) -> u64 {
    match (ty, profile) {
        (UInt::U8, _) => 255,
        (UInt::U32, _) | (UInt::Usize, PointerWidth::Bits32) => u32::MAX.into(),
        _ => u64::MAX,
    }
}
fn js(n: u64) -> String {
    if n > js_tooling::MAX_SAFE_INTEGER {
        format!("{n}n")
    } else {
        n.to_string()
    }
}

#[test]
fn checked_usize_add_preserves_each_intermediate_at_source_width() {
    let wide = t(UInt::Usize);
    let add = Operation::Binary {
        ty: UInt::Usize,
        op: Arithmetic::Add,
        overflow: Overflow::Checked,
        left: v(0),
        right: v(1),
    };
    for profile in [PointerWidth::Bits32, PointerWidth::Bits64] {
        let checked = function(vec![wide, wide], wide, vec![i(2, add.clone())], 2);
        let narrow = function(
            vec![wide, wide],
            t(UInt::U8),
            vec![
                i(2, add.clone()),
                i(
                    3,
                    Operation::Cast {
                        value: v(2),
                        target: UInt::U8,
                    },
                ),
            ],
            3,
        );
        let unit = unit(
            vec![checked, narrow],
            vec!["add".into(), "narrow".into()],
            profile,
        );
        let module = backend_js::lower_unit(&unit).unwrap();
        let max = maximum(UInt::Usize, profile);
        let mut cases = vec![0, 1, 2, u64::from(u32::MAX), max - 1, max];
        if profile == PointerWidth::Bits64 {
            cases.extend([(1 << 53) - 1, 1 << 53, (1 << 53) + 1, 1 << 63]);
        }
        let mut script = String::new();
        for &a in &cases {
            for &b in &cases {
                let args = [uint(UInt::Usize, a), uint(UInt::Usize, b)];
                let call = format!("({},{})", js(a), js(b));
                let sum = a.checked_add(b).filter(|s| *s <= max);
                for (id, name, ty) in [(0, "add", UInt::Usize), (1, "narrow", UInt::U8)] {
                    let actual = unit.execute(FunctionId(id), &args, 100);
                    if let Some(sum) = sum {
                        let expected = sum & maximum(ty, profile);
                        assert_eq!(actual, Ok(uint(ty, expected)));
                        script += &format!("assert.equal(m.{name}{call},{});", js(expected));
                    } else {
                        assert_eq!(actual, Err(ExecutionError::Trap(Trap::Overflow)));
                        script += &format!("assert.throws(()=>m.{name}{call},/Rust panic/);");
                    }
                }
            }
        }
        if profile == PointerWidth::Bits64 {
            script += "assert.equal(m.add(0n, 1n),1);assert.equal(m.add(9007199254740991n,2),9007199254740993n);";
        }
        run(module.source(), &script);
    }
}

#[test]
fn checked_usize_arithmetic_agrees_with_core_and_native_at_precision_boundaries() {
    let ty = t(UInt::Usize);
    let ops = [
        (Arithmetic::Sub, "sub"),
        (Arithmetic::Mul, "mul"),
        (Arithmetic::Div, "div"),
        (Arithmetic::Rem, "rem"),
    ];
    for profile in [PointerWidth::Bits32, PointerWidth::Bits64] {
        let functions = ops.map(|(op, _)| {
            let binary = Operation::Binary {
                ty: UInt::Usize,
                op,
                overflow: Overflow::Checked,
                left: v(0),
                right: v(1),
            };
            function(vec![ty, ty], ty, vec![i(2, binary)], 2)
        });
        let names = ops.map(|(_, name)| name.into());
        let unit = unit(functions.into(), names.into(), profile);
        let module = backend_js::lower_unit(&unit).unwrap();
        let max = maximum(UInt::Usize, profile);
        let mut values = vec![0, 1, 2, 3, 1000, u64::from(u32::MAX), max - 1, max];
        if profile == PointerWidth::Bits64 {
            values.extend([(1 << 53) - 1, 1 << 53, (1 << 53) + 1, 1 << 63]);
        }
        let mut script = String::new();
        for &a in &values {
            for &b in &values {
                let args = [uint(UInt::Usize, a), uint(UInt::Usize, b)];
                let expected = [
                    a.checked_sub(b).ok_or(Trap::Underflow),
                    a.checked_mul(b).filter(|n| *n <= max).ok_or(Trap::Overflow),
                    a.checked_div(b).ok_or(Trap::DivisionByZero),
                    a.checked_rem(b).ok_or(Trap::DivisionByZero),
                ];
                for (id, ((_, name), result)) in ops.into_iter().zip(expected).enumerate() {
                    let actual = unit.execute(FunctionId(id), &args, 100);
                    let call = format!("m.{name}({},{})", js(a), js(b));
                    match result {
                        Ok(n) => {
                            assert_eq!(actual, Ok(uint(UInt::Usize, n)));
                            script += &format!("assert.equal({call},{});", js(n));
                        }
                        Err(trap) => {
                            assert_eq!(actual, Err(ExecutionError::Trap(trap)));
                            script += &format!("assert.throws(()=>{call},/^Error: Rust panic$/);");
                        }
                    }
                }
            }
        }
        if profile == PointerWidth::Bits64 {
            script += "assert.equal(m.sub(3n,2n),1);assert.throws(()=>m.div(1,0n),/^Error: Rust panic$/);";
        }
        run(module.source(), &script);
    }
}

#[test]
fn all_unsigned_casts_comparisons_copies_and_literals_match_native_and_core() {
    for profile in [PointerWidth::Bits32, PointerWidth::Bits64] {
        let types = [UInt::U8, UInt::U32, UInt::Usize];
        let ops = [
            Comparison::Equal,
            Comparison::NotEqual,
            Comparison::Less,
            Comparison::LessEqual,
            Comparison::Greater,
            Comparison::GreaterEqual,
        ];
        let mut functions = vec![];
        let mut names = vec![];
        let mut script = String::new();
        let mut seed = 0x051724ab90765281u64;
        let mut values = vec![
            0,
            1,
            255,
            256,
            u32::MAX as u64,
            (1 << 32),
            (1 << 53) - 1,
            1 << 53,
            (1 << 53) + 1,
            u64::MAX - 1,
            u64::MAX,
        ];
        for _ in 0..256 {
            seed ^= seed << 13;
            seed ^= seed >> 7;
            seed ^= seed << 17;
            values.push(seed);
        }
        for (a, source) in types.iter().copied().enumerate() {
            let samples: Vec<_> = values
                .iter()
                .copied()
                .map(|n| n & maximum(source, profile))
                .collect();
            let copy = function(
                vec![t(source)],
                t(source),
                vec![i(1, Operation::Copy(v(0)))],
                1,
            );
            names.push(format!("copy{a}"));
            functions.push(copy);
            script += &format!("assert(Object.is(m.copy{a}(-0),-0));");
            for &n in &samples {
                let constant = function(
                    vec![],
                    t(source),
                    vec![i(0, Operation::Literal(uint(source, n)))],
                    0,
                );
                let index = functions.len();
                names.push(format!("lit{index}"));
                functions.push(constant);
                script += &format!(
                    "assert.equal(m.lit{index}(),{});assert.equal(m.copy{a}({}),{});",
                    js(n),
                    js(n),
                    js(n)
                );
            }
            for (b, target) in types.iter().copied().enumerate() {
                let f = function(
                    vec![t(source)],
                    t(target),
                    vec![i(
                        1,
                        Operation::Cast {
                            value: v(0),
                            target,
                        },
                    )],
                    1,
                );
                let validated = f.clone().validate(profile).unwrap();
                for &n in &samples {
                    // Native Rust scalar casts independently establish the target modulo.
                    let expected = match target {
                        UInt::U8 => (n as u8) as u64,
                        UInt::U32 => (n as u32) as u64,
                        UInt::U64 => unreachable!("fixed u64 has a separate BigInt test"),
                        UInt::Usize => {
                            if profile == PointerWidth::Bits32 {
                                (n as u32) as u64
                            } else {
                                n
                            }
                        }
                    };
                    assert_eq!(
                        validated.execute(&[uint(source, n)]),
                        Ok(uint(target, expected))
                    );
                    script += &format!("assert.equal(m.cast{a}{b}({}),{});", js(n), js(expected));
                }
                // Copies and widening casts retain SameValue(-0). Number remainder
                // also retains -0 on narrowing; the Nat model does not model its sign.
                script += &format!("assert(Object.is(m.cast{a}{b}(-0),-0));");
                names.push(format!("cast{a}{b}"));
                functions.push(f);
            }
            for (b, op) in ops.iter().copied().enumerate() {
                let f = function(
                    vec![t(source), t(source)],
                    Type::Bool,
                    vec![i(
                        2,
                        Operation::Compare {
                            ty: t(source),
                            op,
                            left: v(0),
                            right: v(1),
                        },
                    )],
                    2,
                );
                let validated = f.clone().validate(profile).unwrap();
                for (index, &left) in samples.iter().enumerate() {
                    for right in [left, samples[(index + 1) % samples.len()]] {
                        let expected = match op {
                            Comparison::Equal => left == right,
                            Comparison::NotEqual => left != right,
                            Comparison::Less => left < right,
                            Comparison::LessEqual => left <= right,
                            Comparison::Greater => left > right,
                            Comparison::GreaterEqual => left >= right,
                        };
                        assert_eq!(
                            validated.execute(&[uint(source, left), uint(source, right)]),
                            Ok(Value::Bool(expected))
                        );
                        script += &format!(
                            "assert.equal(m.cmp{a}{b}({},{}),{expected});",
                            js(left),
                            js(right)
                        );
                    }
                }
                names.push(format!("cmp{a}{b}"));
                functions.push(f);
            }
        }
        let module = backend_js::lower_unit(&unit(functions, names, profile)).unwrap();
        // Pass long scripts via a temporary file rather than argv size limits.
        run_script_file(module.source(), &script);
    }
}
fn run_script_file(source: &str, script: &str) {
    static NEXT: AtomicUsize = AtomicUsize::new(0);
    let dir = std::env::temp_dir().join(format!(
        "core-unsigned-script-{}-{}",
        std::process::id(),
        NEXT.fetch_add(1, Ordering::Relaxed)
    ));
    fs::create_dir(&dir).unwrap();
    let path = dir.join("checks.mjs");
    fs::write(
        &path,
        format!(
            "import assert from'node:assert/strict'; import * as m from './generated.mjs'; {script}"
        ),
    )
    .unwrap();
    fs::write(dir.join("generated.mjs"), source).unwrap();
    let output = Command::new("node").arg(&path).output().unwrap();
    fs::remove_dir_all(dir).unwrap();
    assert!(
        output.status.success(),
        "{}",
        String::from_utf8_lossy(&output.stderr)
    );
}

#[test]
fn unsigned_boundaries_are_noncoercing_canonical_and_bounds_precede_conversion() {
    for profile in [PointerWidth::Bits32, PointerWidth::Bits64] {
        let fs = [UInt::U8, UInt::U32, UInt::Usize]
            .into_iter()
            .map(|u| function(vec![t(u)], t(u), vec![], 0))
            .collect();
        let module = backend_js::lower_unit(&unit(
            fs,
            vec!["byte".into(), "word".into(), "size".into()],
            profile,
        ))
        .unwrap();
        let wide = if profile == PointerWidth::Bits64 {
            r#"
          assert.equal(m.size(0n),0);assert.equal(m.size(4294967296n),4294967296);
          assert.equal(m.size(9007199254740991n),9007199254740991);
          assert.equal(m.size(9007199254740992n),9007199254740992n);
          assert.equal(m.size(18446744073709551615n),18446744073709551615n);
          for(const value of [-1n,18446744073709551616n,2n**128n])assert.throws(()=>m.size(value),RangeError);
          assert.throws(()=>m.size(9007199254740992),RangeError);
          const original=globalThis.Number;let conversions=0;
          function tracked(value){conversions++;return original(value)}tracked.isInteger=original.isInteger;
          globalThis.Number=tracked;
          try{
            assert.throws(()=>m.size(-1n),RangeError);assert.throws(()=>m.size(2n**64n),RangeError);
            assert.equal(conversions,0);assert.equal(m.size(2n**53n),2n**53n);assert.equal(conversions,0);
            assert.equal(m.size(1n),1);assert.equal(conversions,1);
          }finally{globalThis.Number=original}
        "#
        } else {
            r#"for(const value of [0n,1n,4294967296,2n**64n-1n])assert.throws(()=>m.size(value),RangeError);"#
        };
        run(
            module.source(),
            &format!(
                r#"
          let touched=0;const hostile={{[Symbol.toPrimitive](){{touched++;return 1}},valueOf(){{touched++;return 1}}}};
          for(const f of [m.byte,m.word,m.size]){{
            for(const value of [undefined,null,true,'1',Symbol(),hostile,{{}},[],NaN,Infinity,-Infinity,-1,0.5])assert.throws(()=>f(value),RangeError);
            assert(Object.is(f(-0),-0));assert.equal(f(1,hostile),1);
          }}assert.equal(touched,0);
          for(const value of [256,1n,255n])assert.throws(()=>m.byte(value),RangeError);
          for(const value of [4294967296,1n])assert.throws(()=>m.word(value),RangeError);
          assert.equal(m.byte(255),255);assert.equal(m.word(4294967295),4294967295);{wide}
        "#
            ),
        );
    }
}

#[test]
fn checked_bytes_and_words_use_their_own_limits_in_the_same_unit() {
    for profile in [PointerWidth::Bits32, PointerWidth::Bits64] {
        let mut functions = Vec::new();
        let mut names = Vec::new();
        for (ty, prefix) in [(UInt::U8, "byte"), (UInt::U32, "word")] {
            let max = maximum(ty, profile);
            for (op, suffix, a, b, trap, rhs, value) in [
                (Arithmetic::Add, "Add", max, 1, Trap::Overflow, 0, max),
                (Arithmetic::Sub, "Sub", 0, 1, Trap::Underflow, 0, max),
                (Arithmetic::Mul, "Mul", max, 2, Trap::Overflow, 1, max),
                (
                    Arithmetic::Div,
                    "Div",
                    0,
                    0,
                    Trap::DivisionByZero,
                    2,
                    max / 2,
                ),
                (
                    Arithmetic::Rem,
                    "Rem",
                    1,
                    0,
                    Trap::DivisionByZero,
                    2,
                    max % 2,
                ),
            ] {
                let f = function(
                    vec![t(ty), t(ty)],
                    t(ty),
                    vec![i(
                        2,
                        Operation::Binary {
                            ty,
                            op,
                            overflow: Overflow::Checked,
                            left: v(0),
                            right: v(1),
                        },
                    )],
                    2,
                );
                let checked = f.clone().validate(profile).unwrap();
                let eval = |a, b| checked.execute(&[uint(ty, a), uint(ty, b)]);
                assert_eq!(eval(a, b), Err(ExecutionError::Trap(trap)));
                assert_eq!(eval(max, rhs), Ok(uint(ty, value)));
                assert_eq!(
                    eval(max + 1, 0),
                    Err(ExecutionError::ArgumentOutOfRange { index: 0 })
                );
                let mut mixed = f.clone();
                let wrong = t(if ty == UInt::U8 { UInt::U32 } else { UInt::U8 });
                mixed.parameters[1] = wrong;
                mixed.blocks[0].parameters[1].1 = wrong;
                assert!(mixed.validate(profile).is_err());
                functions.push(f);
                names.push(format!("{prefix}{suffix}"));
            }
        }
        // Exercise both limits in one helper map, including the two uses
        // of the same difference helper inside this function.
        let binary = |ty, op, a, b| Operation::Binary {
            ty,
            op,
            overflow: Overflow::Checked,
            left: v(a),
            right: v(b),
        };
        functions.push(function(
            vec![t(UInt::U8), t(UInt::U8), t(UInt::U32), t(UInt::U32)],
            t(UInt::U32),
            vec![
                i(4, binary(UInt::U8, Arithmetic::Add, 0, 1)),
                i(5, binary(UInt::U8, Arithmetic::Sub, 4, 1)),
                i(
                    6,
                    Operation::Cast {
                        value: v(5),
                        target: UInt::U32,
                    },
                ),
                i(7, binary(UInt::U32, Arithmetic::Add, 2, 6)),
                i(8, binary(UInt::U32, Arithmetic::Sub, 7, 3)),
            ],
            8,
        ));
        names.push("mixed".to_owned());
        let module = backend_js::lower_unit(&unit(functions, names, profile)).unwrap();
        // compact-control declares each checked helper once per unit, so
        // its call sites add up on that single declaration.
        let shared = cfg!(feature = "compact-control");
        for (name, expected) in [
            ("checkedAddU8", if shared { &[2][..] } else { &[1, 1][..] }),
            ("checkedAddU32", if shared { &[2][..] } else { &[1, 1][..] }),
            (
                "checkedSubU32",
                if shared { &[4][..] } else { &[1, 1, 2][..] },
            ),
        ] {
            let mut sites: Vec<_> = module
                .scopes()
                .bindings
                .iter()
                .filter(|b| b.name.contains(name))
                .map(|b| b.references.len())
                .collect();
            sites.sort_unstable();
            assert_eq!(sites, expected);
        }
        run(
            module.source(),
            r#"
            assert.equal(m.mixed(250,5,1000,1),1249);
            assert.throws(()=>m.mixed(250,6,0,0), /^Error: Rust panic$/);
            assert.throws(()=>m.mixed(1,0,4294967295,0), /^Error: Rust panic$/);
            assert.throws(()=>m.mixed(0,1,255,256), /^Error: Rust panic$/);
            assert.equal(m.byteAdd(254,1),255);
            assert.throws(()=>m.byteAdd(255,1), /^Error: Rust panic$/);
            assert.equal(m.wordAdd(255,1),256);
            assert.throws(()=>m.wordAdd(4294967295,1), /^Error: Rust panic$/);
            for (const sub of [m.byteSub,m.wordSub]) {
                assert.equal(sub(255,255),0);
                assert.throws(()=>sub(0,1), /^Error: Rust panic$/);
                assert(Object.is(sub(-0,0),-0));
            }
            for (const add of [m.byteAdd,m.wordAdd]) {
                assert(Object.is(add(-0,-0),-0));
                assert(Object.is(add(-0,0),0));
            }
            assert.equal(m.byteMul(15,17),255);
            assert.throws(()=>m.byteMul(16,16), /^Error: Rust panic$/);
            assert.equal(m.wordMul(16,16),256);
            assert.equal(m.wordMul(65535,65537),4294967295);
            assert.throws(()=>m.wordMul(65536,65536), /^Error: Rust panic$/);
            for (const mul of [m.byteMul,m.wordMul]) {
                assert(Object.is(mul(-0,255),-0));
                assert(Object.is(mul(-0,-0),0));
            }
            for (const [div,rem] of [[m.byteDiv,m.byteRem],[m.wordDiv,m.wordRem]]) {
                assert.equal(div(255,16),15);
                assert.equal(rem(255,16),15);
                assert.equal(div(254,3),84);
                assert.equal(rem(254,3),2);
                for (const op of [div,rem]) {
                    assert.throws(()=>op(0,0), /^Error: Rust panic$/);
                    assert.throws(()=>op(255,-0), /^Error: Rust panic$/);
                    assert(Object.is(op(-0,3),-0));
                }
            }
            for (const op of [m.byteAdd,m.byteSub,m.byteMul,m.byteDiv,m.byteRem]) {
                assert.throws(()=>op(256,0), RangeError);
                assert.throws(()=>op(0,256), RangeError);
            }
        "#,
        );
    }
}

#[test]
fn unsupported_arithmetic_is_refused_even_unused_or_unreachable() {
    for profile in [PointerWidth::Bits32, PointerWidth::Bits64] {
        for ty in [UInt::U8, UInt::U32, UInt::Usize] {
            for op in [
                Arithmetic::Add,
                Arithmetic::Sub,
                Arithmetic::Mul,
                Arithmetic::Div,
                Arithmetic::Rem,
            ] {
                for overflow in [Overflow::Checked, Overflow::Wrapping] {
                    if ty == UInt::U32
                        && overflow == Overflow::Checked
                        && matches!(op, Arithmetic::Add | Arithmetic::Sub)
                    {
                        continue;
                    }
                    for unreachable in [false, true] {
                        let mut f = function(vec![t(ty), t(ty)], t(ty), vec![], 0);
                        let offset = if unreachable { 10 } else { 0 };
                        let instruction = i(
                            offset + 2,
                            Operation::Binary {
                                ty,
                                op,
                                overflow,
                                left: v(offset),
                                right: v(offset + 1),
                            },
                        );
                        if unreachable {
                            f.blocks.push(Block {
                                parameters: vec![(v(10), t(ty)), (v(11), t(ty))],
                                instructions: vec![instruction],
                                terminator: Terminator::Return(v(10)),
                            });
                        } else {
                            f.blocks[0].instructions.push(instruction);
                        }
                        let validated = f.validate(profile).unwrap();
                        assert!(matches!(
                            backend_js::lower_scalar_private(&validated),
                            Err(backend_js::LoweringError::UnsupportedOperation(_))
                        ));
                    }
                }
            }
        }
    }
}

#[test]
fn private_cast_helpers_deduplicate_and_widening_needs_no_helper() {
    let f = function(
        vec![t(UInt::Usize)],
        t(UInt::U8),
        vec![
            i(
                1,
                Operation::Cast {
                    value: v(0),
                    target: UInt::U8,
                },
            ),
            i(
                2,
                Operation::Cast {
                    value: v(0),
                    target: UInt::U8,
                },
            ),
        ],
        2,
    )
    .validate(PointerWidth::Bits64)
    .unwrap();
    let module = backend_js::lower_scalar_private(&f).unwrap().module;
    let helper = module
        .scopes()
        .bindings
        .iter()
        .find(|b| b.name.contains("unsignedCast"))
        .unwrap();
    assert_eq!(helper.references.len(), 2);
    assert_eq!(
        module
            .scopes()
            .bindings
            .iter()
            .filter(|b| b.name.contains("unsignedCast"))
            .count(),
        1
    );
    let f = function(
        vec![t(UInt::U8)],
        t(UInt::Usize),
        vec![i(
            1,
            Operation::Cast {
                value: v(0),
                target: UInt::Usize,
            },
        )],
        1,
    )
    .validate(PointerWidth::Bits64)
    .unwrap();
    let module = backend_js::lower_scalar_private(&f).unwrap().module;
    assert!(!module.source().contains("unsignedCast"));
    assert!(module.scopes().unresolved.is_empty());
}

#[test]
fn wide_values_cross_closed_calls_simultaneous_cycles_and_immutable_records() {
    for profile in [PointerWidth::Bits32, PointerWidth::Bits64] {
        let wide = t(UInt::Usize);
        let byte = t(UInt::U8);
        let word = t(UInt::U32);
        let record = Type::Record(RecordId(0));
        let parameters = vec![wide, wide, byte, word];
        let caller = function(
            parameters.clone(),
            record,
            vec![i(
                4,
                Operation::Call {
                    function: FunctionId(1),
                    arguments: vec![v(0), v(1), v(2), v(3)],
                },
            )],
            4,
        );
        let edge = |target, arguments: &[usize]| Edge {
            target: BlockId(target),
            arguments: arguments.iter().copied().map(v).collect(),
        };
        let params = |offset| {
            parameters
                .iter()
                .enumerate()
                .map(|(n, ty)| (v(offset + n), *ty))
                .collect()
        };
        let looping = Function {
            parameters: parameters.clone(),
            result: record,
            blocks: vec![
                Block {
                    parameters: params(0),
                    instructions: vec![
                        i(4, Operation::Literal(uint(UInt::U32, 0))),
                        i(
                            5,
                            Operation::Compare {
                                ty: word,
                                op: Comparison::Greater,
                                left: v(3),
                                right: v(4),
                            },
                        ),
                    ],
                    terminator: Terminator::Branch {
                        condition: v(5),
                        yes: edge(1, &[0, 1, 2, 3]),
                        no: edge(2, &[0, 1, 2, 3]),
                    },
                },
                Block {
                    parameters: params(10),
                    instructions: vec![
                        i(14, Operation::Literal(uint(UInt::U32, 1))),
                        i(
                            15,
                            Operation::Binary {
                                ty: UInt::U32,
                                op: Arithmetic::Sub,
                                overflow: Overflow::Checked,
                                left: v(13),
                                right: v(14),
                            },
                        ),
                    ],
                    terminator: Terminator::Jump(edge(0, &[11, 10, 12, 15])),
                },
                Block {
                    parameters: params(20),
                    instructions: vec![
                        i(
                            24,
                            Operation::Cast {
                                value: v(20),
                                target: UInt::U32,
                            },
                        ),
                        i(
                            25,
                            Operation::Compare {
                                ty: wide,
                                op: Comparison::Less,
                                left: v(20),
                                right: v(21),
                            },
                        ),
                        i(
                            26,
                            Operation::Record {
                                record: RecordId(0),
                                fields: vec![v(20), v(21), v(22), v(24), v(25)],
                            },
                        ),
                        i(27, Operation::Copy(v(26))),
                        i(
                            28,
                            Operation::RecordField {
                                record: v(27),
                                field: 2,
                            },
                        ),
                        i(
                            29,
                            Operation::RecordUpdate {
                                record: v(27),
                                field: 2,
                                value: v(28),
                            },
                        ),
                    ],
                    terminator: Terminator::Return(v(29)),
                },
            ],
        };
        let layouts = vec![RecordLayout {
            fields: [
                ("wide", wide),
                ("other", wide),
                ("byte", byte),
                ("narrow", word),
                ("less", Type::Bool),
            ]
            .into_iter()
            .map(|(name, ty)| RecordField {
                name: name.into(),
                ty,
            })
            .collect(),
        }];
        let unit = CompilationUnit::validate_with_records(
            vec![caller, looping],
            vec![Export {
                name: "run".into(),
                function: FunctionId(0),
            }],
            Boundary::CheckedRustScalars,
            profile,
            layouts,
        )
        .unwrap();
        let module = backend_js::lower_unit(&unit).unwrap();
        let mut script = String::new();
        for a in [0, 1, u32::MAX.into(), 1 << 53, u64::MAX] {
            let a = a & maximum(UInt::Usize, profile);
            for b in [1, u64::MAX] {
                let b = b & maximum(UInt::Usize, profile);
                for count in [0u32, 1, 2, 7] {
                    let (left, right) = if count % 2 == 0 { (a, b) } else { (b, a) };
                    let expected = Value::record(
                        RecordId(0),
                        vec![
                            uint(UInt::Usize, left),
                            uint(UInt::Usize, right),
                            uint(UInt::U8, 255),
                            uint(UInt::U32, (left as u32).into()),
                            Value::Bool(left < right),
                        ],
                    );
                    assert_eq!(
                        unit.execute(
                            FunctionId(0),
                            &[
                                uint(UInt::Usize, a),
                                uint(UInt::Usize, b),
                                uint(UInt::U8, 255),
                                uint(UInt::U32, count.into())
                            ],
                            1000
                        ),
                        Ok(expected)
                    );
                    script += &format!(
                        "assert.deepEqual(m.run({},{},255,{count}),{{wide:{},other:{},byte:255,narrow:{},less:{}}});",
                        js(a),
                        js(b),
                        js(left),
                        js(right),
                        left as u32,
                        left < right
                    );
                }
            }
        }
        script += "const saved=m.run(9,7,255,0);saved.wide=0;assert.equal(m.run(9,7,255,0).wide,9);assert(Object.is(m.run(-0,1,255,0).wide,-0));";
        run(module.source(), &script);
    }
}

#[path = "../examples/unsigned-values.rs"]
mod diagnostic;
#[test]
fn browser_unsigned_adapter_also_checks_both_profiles_in_node() {
    let checks = include_str!("../../../tools/core_unsigned_checks.mjs")
        .replace("export function", "function");
    for (profile, bits) in [(PointerWidth::Bits32, 32), (PointerWidth::Bits64, 64)] {
        let unit = diagnostic::fixture(profile);
        assert_eq!(unit.profile(), profile);
        let module = backend_js::lower_unit(&unit).unwrap();
        run(
            module.source(),
            &format!("{checks}\ncheckUnsigned(m, {bits});"),
        );
    }
}

#[test]
fn fixed_u64_is_bigint_even_for_small_literals_and_32_bit_targets() {
    for profile in [PointerWidth::Bits32, PointerWidth::Bits64] {
        let long = t(UInt::U64);
        let mut functions = vec![
            function(vec![long], long, vec![], 0),
            function(
                vec![],
                long,
                vec![i(0, Operation::Literal(uint(UInt::U64, 1)))],
                0,
            ),
        ];
        for op in [Arithmetic::Add, Arithmetic::Sub] {
            let binary = Operation::Binary {
                ty: UInt::U64,
                op,
                overflow: Overflow::Checked,
                left: v(0),
                right: v(1),
            };
            functions.push(function(vec![long, long], long, vec![i(2, binary)], 2));
        }
        for direction in [ShiftDirection::Left, ShiftDirection::Right] {
            let shift = Operation::Shift64 {
                direction,
                left: v(0),
                right: v(1),
            };
            functions.push(function(vec![long, long], long, vec![i(2, shift)], 2));
        }
        let names = ["identity", "one", "add", "sub", "left", "right"]
            .map(String::from)
            .to_vec();
        let module = backend_js::lower_unit(&unit(functions, names, profile)).unwrap();
        run(
            module.source(),
            r#"
          const max = 2n ** 64n - 1n;
          let touched = false;
          const hostile = { [Symbol.toPrimitive]() { touched = true; return 1n; } };
          for (const x of [-1n, max + 1n, -0, 0, 1, true, "1", null, Symbol(), hostile]) {
            assert.throws(() => m.identity(x), RangeError);
            assert.throws(() => m.left(1n, x), RangeError);
          }
          assert.equal(touched, false);
          assert.equal(m.one(), 1n);
          assert.equal(m.identity(max), max);
          assert.equal(m.add(max - 1n, 1n), max);
          assert.equal(m.sub(max, max), 0n);
          assert.throws(() => m.add(max, 1n), /^Error: Rust panic$/);
          assert.throws(() => m.sub(0n, 1n), /^Error: Rust panic$/);
          assert.equal(m.left(max, 63n), 1n << 63n);
          assert.equal(m.right(max, 63n), 1n);
          for (const n of [64n, 65n, 2n ** 32n, max]) {
            assert.throws(() => m.left(1n, n), /^Error: Rust panic$/);
            assert.throws(() => m.right(1n, n), /^Error: Rust panic$/);
          }
        "#,
        );
        for (a, b) in [
            (UInt::U64, UInt::Usize),
            (UInt::Usize, UInt::U64),
            (UInt::U64, UInt::U64),
        ] {
            let cast = function(
                vec![t(a)],
                t(b),
                vec![i(
                    1,
                    Operation::Cast {
                        value: v(0),
                        target: b,
                    },
                )],
                1,
            );
            assert!(matches!(
                cast.validate(profile),
                Err(ValidationError::InvalidCast)
            ));
        }
    }
}

#[test]
fn fixed_u64_casts_and_products_retain_every_bit_on_both_targets() {
    for profile in [PointerWidth::Bits32, PointerWidth::Bits64] {
        let long = t(UInt::U64);
        let mut functions = vec![];
        for (from, target) in [
            (UInt::U8, UInt::U64),
            (UInt::U32, UInt::U64),
            (UInt::U64, UInt::U8),
            (UInt::U64, UInt::U32),
        ] {
            let cast = Operation::Cast {
                value: v(0),
                target,
            };
            functions.push(function(vec![t(from)], t(target), vec![i(1, cast)], 1));
        }
        for overflow in [Overflow::Checked, Overflow::Wrapping] {
            let op = Operation::Binary {
                ty: UInt::U64,
                op: Arithmetic::Mul,
                left: v(0),
                right: v(1),
                overflow,
            };
            functions.push(function(vec![long, long], long, vec![i(2, op)], 2));
        }
        let xor = Operation::Xor64 {
            left: v(0),
            right: v(1),
        };
        functions.push(function(vec![long, long], long, vec![i(2, xor)], 2));
        let names = ["byte", "word", "low8", "low32", "product", "wrap", "xor"]
            .map(String::from)
            .to_vec();
        let module = backend_js::lower_unit(&unit(functions, names, profile)).unwrap();
        run(
            module.source(),
            r#"
          const max = 2n ** 64n - 1n;
          assert.equal(m.byte(255), 255n);
          assert.equal(m.word(4294967295), 4294967295n);
          for (const x of [0n, 1n, 255n, 256n, 2n**32n, 2n**53n+1n, max-1n, max]) {
            assert.equal(m.low8(x), Number(x & 255n));
            assert.equal(m.low32(x), Number(x & 0xffffffffn));
            for (const y of [0n, 1n, 2n, 2n**32n, max]) {
              assert.equal(m.xor(x, y), x ^ y);
              assert.equal(m.wrap(x, y), BigInt.asUintN(64, x * y));
              if (x * y > max) assert.throws(() => m.product(x, y), /^Error: Rust panic$/);
              else assert.equal(m.product(x, y), x * y);
            }
          }
          let touched = false;
          const bad = { [Symbol.toPrimitive]() { touched = true; return 1; } };
          for (const n of [-1n, max+1n, 0, -0, 1, "1", true, null, Symbol(), bad]) {
            assert.throws(() => m.low8(n), RangeError);
            assert.throws(() => m.low32(n), RangeError);
            for (const f of [m.product, m.wrap, m.xor]) {
              assert.throws(() => f(n, 1n), RangeError);
              assert.throws(() => f(1n, n), RangeError);
            }
          }
          for (const n of [-1, 2**32, 0n, 1n, "1", true, null, Symbol(), bad]) {
            assert.throws(() => m.byte(n), RangeError);
            assert.throws(() => m.word(n), RangeError);
          }
          assert.throws(() => m.byte(256), RangeError);
          assert.equal(touched, false);
        "#,
        );
    }
}
