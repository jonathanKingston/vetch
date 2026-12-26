//! Private byte constants have no Core or JavaScript array-valued interface.
use super::{byte_lookup, function, i, lookup_unit, run, u, v};
use backend_js::{ClosedModule, LoweringError, lower_closed_calls, lower_unit};
use core_ir::*;

const WORD: Type = Type::UInt(UInt::U32);
const BYTE: Type = Type::UInt(UInt::U8);

fn read(bytes: &[u8], index: usize) -> Operation {
    Operation::StaticByte {
        bytes: bytes.into(),
        index: v(index),
    }
}

fn lookup(bytes: &[u8]) -> Function {
    function(vec![WORD], BYTE, vec![i(1, read(bytes, 0))], 1)
}

fn export(name: &str, index: usize) -> Export {
    Export {
        name: name.into(),
        function: FunctionId(index),
    }
}

#[test]
fn hoists_distinct_tables_once_and_checks_every_read() {
    let bytes = [193, 0, 255, 41];
    for width in [PointerWidth::Bits32, PointerWidth::Bits64] {
        // Independent Arc allocations must still share the same module constant.
        let functions = [lookup(&bytes), lookup(&bytes), lookup(&[7, 8]), lookup(&[])]
            .into_iter()
            .map(|f| f.validate(width).unwrap())
            .collect();
        let unit = CompilationUnit::new(
            functions,
            vec![
                export("a", 0),
                export("b", 1),
                export("c", 2),
                export("empty", 3),
            ],
            Boundary::CheckedRustScalars,
        )
        .unwrap();
        for ix in [0, 1, 2, 3, 4, u32::MAX] {
            assert_eq!(
                unit.execute(FunctionId(0), &[u(UInt::U32, ix.into())], 4),
                bytes
                    .get(ix as usize)
                    .map(|&b| u(UInt::U8, b.into()))
                    .ok_or(ExecutionError::Trap(Trap::IndexOutOfBounds))
            );
        }
        for module in [
            lower_unit(&unit).unwrap(),
            lower_closed_calls(&unit).unwrap(),
        ] {
            let js = module.source();
            let compact = js.split_whitespace().collect::<String>();
            let prefix = compact.split_once("function").unwrap().0;
            for literal in ["=[193,0,255,41];", "=[7,8];", "=[];"] {
                assert_eq!(compact.matches(literal).count(), 1);
                assert!(prefix.contains(literal));
            }
            run(
                js,
                r#"
                assert.deepEqual(Object.keys(m), ["a","b","c","empty"]);
                for (let n = 0; n < 3; n++) {
                    assert.equal(m.a(-0),193);
                    assert.equal(m.a(1),0);
                    assert.equal(m.b(2),255);
                    assert.equal(m.b(3),41);
                    assert.equal(m.c(1),8);
                    for (const x of [4, 4294967295]) assert.throws(() => m.a(x), /Rust panic/);
                    assert.throws(() => m.c(2), /Rust panic/);
                    assert.throws(() => m.empty(0), /Rust panic/);
                }
                for (const x of [-1, 1.5, NaN, Infinity, 4294967296, 0n, "0", null,
                        {valueOf(){assert.fail("coercion")}}]) {
                    assert.throws(() => m.a(x), RangeError);
                }
            "#,
            );
        }
    }
}

#[test]
fn checked_string_wrapper_calls_a_private_word_predicate() {
    // A 257th entry distinguishes full-width indices from a wrapping u8 cast.
    let mut bytes = [0; 257];
    bytes[256] = 1;
    let wrapper = function(
        vec![Type::Str],
        Type::Bool,
        vec![
            i(
                1,
                Operation::StrChar {
                    view: v(0),
                    part: CharPart::Only,
                },
            ),
            i(
                2,
                Operation::Call {
                    function: FunctionId(1),
                    arguments: vec![v(1)],
                },
            ),
        ],
        2,
    );
    let predicate = function(
        vec![WORD],
        Type::Bool,
        vec![
            i(1, Operation::Literal(u(UInt::U32, 511))),
            i(
                2,
                Operation::Word32 {
                    op: WordOp::And,
                    left: v(0),
                    right: v(1),
                },
            ),
            i(3, read(&bytes, 2)),
            i(4, Operation::Literal(u(UInt::U8, 1))),
            i(
                5,
                Operation::Compare {
                    ty: BYTE,
                    op: Comparison::Equal,
                    left: v(3),
                    right: v(4),
                },
            ),
        ],
        5,
    );
    for width in [PointerWidth::Bits32, PointerWidth::Bits64] {
        let unit = CompilationUnit::validate(
            vec![wrapper.clone(), predicate.clone()],
            vec![export("test", 0)],
            Boundary::CheckedRustStrings,
            width,
        )
        .unwrap();
        let eval = |s: &str| unit.execute(FunctionId(0), &[Value::Str(s.into())], 12);
        assert_eq!(eval("Ā"), Ok(Value::Bool(true)));
        assert_eq!(eval("😀"), Ok(Value::Bool(false)));
        assert_eq!(eval("ā"), Err(ExecutionError::Trap(Trap::IndexOutOfBounds)));
        assert_eq!(
            eval("ab"),
            Err(ExecutionError::Trap(Trap::InvalidCharacter))
        );
        let generated = ClosedModule::new(width)
            .with_unit(&unit)
            .unwrap()
            .finish(&["test".into()])
            .unwrap();
        run(
            generated.source(),
            r#"
            assert.deepEqual(Object.keys(m), ["test"]);
            assert.equal(m.test("Ā"), true);
            assert.equal(m.test("😀"), false);
            assert.throws(() => m.test("ā"), /Rust panic/);
            for (const x of ["", "ab", "\ud800", null, 256])
                assert.throws(() => m.test(x), TypeError);
        "#,
        );
    }
}

#[test]
fn dense_lookup_does_not_elide_a_preceding_discarded_trap() {
    let mut f = byte_lookup(&[19, 23]);
    f.blocks[0].instructions.splice(
        0..0,
        [
            i(20, Operation::Literal(u(UInt::U32, 0))),
            i(21, read(&[], 20)),
        ],
    );
    let unit = lookup_unit(f, PointerWidth::Bits64).unwrap();
    assert_eq!(
        unit.execute(FunctionId(0), &[u(UInt::U8, 0)], 16),
        Err(ExecutionError::Trap(Trap::IndexOutOfBounds))
    );
    let generated = lower_unit(&unit).unwrap();
    run(
        generated.source(),
        "assert.throws(() => m.run(0), /Rust panic/);",
    );
}

#[test]
fn static_tables_require_a_closed_scalar_or_string_unit() {
    let width = PointerWidth::Bits64;
    let f = function(vec![WORD], WORD, vec![i(1, read(&[1], 0))], 0);
    let private = f.clone().validate(width).unwrap();
    let refusal = LoweringError::UnsupportedOperation(v(1));
    assert_eq!(
        backend_js::lower_scalar_private(&private).unwrap_err(),
        refusal
    );
    assert_eq!(
        backend_js::lower_checked_u32_add(&private, "run").unwrap_err(),
        refusal
    );
    for boundary in [Boundary::CheckedRustText, Boundary::CheckedRustOptions] {
        let unit =
            CompilationUnit::validate(vec![f.clone()], vec![export("run", 0)], boundary, width)
                .unwrap();
        assert_eq!(lower_unit(&unit).unwrap_err(), refusal);
    }
    let unit = lookup_unit(f.clone(), width).unwrap();
    assert_eq!(
        backend_js::lower_unit_with_wire_targets(&unit, &[], &[], &[]).unwrap_err(),
        refusal
    );
    let hosted = CompilationUnit::validate_with_hosts(
        vec![f],
        vec![export("run", 0)],
        Boundary::CheckedRustScalars,
        width,
        vec![],
        vec![],
        vec![HostCapability {
            name: "trace".into(),
            parameters: vec![WORD],
            result: WORD,
        }],
    )
    .unwrap();
    assert_eq!(lower_unit(&hosted).unwrap_err(), refusal);
}
