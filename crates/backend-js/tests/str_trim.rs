use backend_js::{HostImport, LoweringError, lower_unit, lower_unit_with_host_imports};
use core_ir::*;
use std::{
    fmt::Write as _,
    io::Write as _,
    process::{Command, Stdio},
};

fn instructions(result: Type) -> Function {
    let mut operations = vec![
        Operation::HostCall {
            capability: HostCapabilityId(0),
            arguments: vec![],
        },
        Operation::StrTrim(ValueId(0)),
    ];
    if result != Type::Str {
        operations.push(match result {
            Type::Bool => Operation::StrIsEmpty(ValueId(1)),
            Type::String => Operation::StringFromStr(ValueId(1)),
            _ => unreachable!("fixture uses only text and Boolean"),
        });
    }
    let returned = ValueId(operations.len() - 1);
    Function {
        parameters: vec![],
        result,
        blocks: vec![Block {
            parameters: vec![],
            instructions: operations
                .into_iter()
                .enumerate()
                .map(|(id, operation)| Instruction {
                    result: ValueId(id),
                    operation,
                })
                .collect(),
            terminator: Terminator::Return(returned),
        }],
    }
}

fn unit(profile: PointerWidth, functions: Vec<Function>, names: &[&str]) -> CompilationUnit {
    CompilationUnit::validate_with_hosts(
        functions,
        names
            .iter()
            .enumerate()
            .map(|(index, name)| Export {
                name: (*name).into(),
                function: FunctionId(index),
            })
            .collect(),
        Boundary::CheckedRustScalars,
        profile,
        vec![],
        vec![],
        vec![HostCapability {
            name: "read".into(),
            parameters: vec![],
            result: Type::Str,
        }],
    )
    .expect("valid hosted text fixture")
}

struct Input<'a>(&'a str, usize);
impl Host for Input<'_> {
    fn call(&mut self, capability: &HostCapability, args: &[Value]) -> Result<Value, HostFailure> {
        assert_eq!(capability.name, "read");
        assert!(args.is_empty());
        self.1 += 1;
        Ok(Value::Str(self.0.into()))
    }
}

#[test]
fn reference_text_matches_native_and_target_preserves_code_units() {
    let cases = [
        "",
        "\0",
        " \t\r\n",
        "a\u{0085}b",
        "🦀 a 🦀",
        "x\u{3000}",
        "\u{0085}x",
        "\u{feff} x \u{feff}",
        "\u{0085}\u{2003}\u{3000}",
        " \0é🦀\t\r\n",
        " \u{feff}\u{0085} ",
        "\u{0085}\u{feff}",
        "\u{0085}x\u{0085}",
        " x\u{0085}\u{2003}🦀 y ",
        " \u{180e} \u{200b} \u{2028}",
        "\u{202f}a\u{0301}\u{205f}",
        "\u{3000}\u{1f600}\0\u{1f9ea}\t",
    ];
    let literal = |s: &str| {
        let mut literal = String::from("\"");
        for unit in s.encode_utf16() {
            write!(literal, "\\u{unit:04x}").unwrap();
        }
        literal.push('"');
        literal
    };
    let mut checks = String::new();
    for input in cases {
        let trimmed = input.trim();
        write!(checks, "check({},{});", literal(input), literal(trimmed)).unwrap();
    }
    // All BMP elements are checked by the JS test. Test-only surrogate controls
    // supplement that corpus. Such strings have no native Rust Str counterpart.
    let native_space: Vec<_> = (0..=u32::from(u16::MAX))
        .filter(|value| char::from_u32(*value).is_some_and(char::is_whitespace))
        .collect();
    for profile in [PointerWidth::Bits32, PointerWidth::Bits64] {
        let unit = unit(
            profile,
            vec![instructions(Type::String), instructions(Type::Bool)],
            &["trim", "blank"],
        );
        for input in cases {
            for (index, expected) in [
                Value::String(input.trim().into()),
                Value::Bool(input.trim().is_empty()),
            ]
            .into_iter()
            .enumerate()
            {
                let mut fixture = Input(input, 0);
                assert_eq!(
                    unit.execute_with_host(
                        FunctionId(index),
                        &[],
                        8,
                        &mut unit.record_storage(),
                        &mut fixture
                    ),
                    Ok(expected)
                );
                assert_eq!(fixture.1, 1);
            }
        }
        let program = backend_js::lower_unit_with_host_imports(&unit, &[HostImport {
            capability: HostCapabilityId(0),
            specifier: "data:text/javascript,export function read(){return globalThis.fixture()}",
            exported_name: "read",
        }]).unwrap();
        assert!(!program.source().contains(".trim("));
        let script = format!(
            r#"
import assert from 'node:assert/strict';
let source = '';
for await (const part of process.stdin) source += part;
const m = await import('data:text/javascript,' + encodeURIComponent(source));
assert.deepEqual(Object.keys(m), ['blank', 'trim']);
function check(input, expected) {{
    let count = 0;
    globalThis.fixture = () => {{count++; return input;}};
    assert.equal(m.trim(), expected);
    assert.equal(m.blank(), expected === '');
    assert.equal(count, 2);
}}
const fail = () => {{throw Error('mutable String prototype was used');}};
[String.prototype.trim, String.prototype.slice, String.prototype.charCodeAt,
 String.prototype.replace] = [fail, fail, fail, fail];
const nativeWhitespace = new Set({native_space:?});
for (let unit = 0; unit < 65536; unit++) {{
    const ch = String.fromCharCode(unit);
    check('x'+ch, nativeWhitespace.has(unit) ? 'x' : 'x'+ch);
    check(ch+'x', nativeWhitespace.has(unit) ? 'x' : ch+'x');
    check(ch+'x'+ch, nativeWhitespace.has(unit) ? 'x' : ch+'x'+ch);
}}
{checks}
check(' \uD800\u0000\uDC00 ', '\uD800\u0000\uDC00');
const error = new TypeError('host failed');
globalThis.fixture = () => {{throw error;}};
assert.throws(() => m.trim(), caught => caught === error);
assert.throws(() => m.blank(), caught => caught === error);
console.log('RUST TEXT PARITY');
"#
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
            .write_all(program.source().as_bytes())
            .unwrap();
        let result = child.wait_with_output().unwrap();
        assert!(
            result.status.success(),
            "{}",
            String::from_utf8_lossy(&result.stderr)
        );
        assert_eq!(result.stdout, b"RUST TEXT PARITY\n");
        assert!(result.stderr.is_empty());
    }
}

#[test]
fn whitespace_ranges_match_native_on_every_unicode_scalar() {
    for code in 0..=0x10ffff {
        if let Some(ch) = char::from_u32(code) {
            assert_eq!(
                RUST_WHITE_SPACE_RANGES
                    .iter()
                    .any(|&(lo, hi)| (lo..=hi).contains(&ch)),
                ch.is_whitespace(),
                "U+{code:04X}"
            );
        }
    }
}

#[test]
fn text_operations_do_not_accept_owned_string_boolean_or_public_str() {
    for (operation, result) in [
        (Operation::StrTrim(ValueId(0)), Type::Str),
        (Operation::StrIsEmpty(ValueId(0)), Type::Bool),
    ] {
        for parameter in [Type::String, Type::Bool] {
            let invalid = Function {
                parameters: vec![parameter],
                result,
                blocks: vec![Block {
                    parameters: vec![(ValueId(0), parameter)],
                    instructions: vec![Instruction {
                        operation: operation.clone(),
                        result: ValueId(1),
                    }],
                    terminator: Terminator::Return(ValueId(1)),
                }],
            };
            assert!(matches!(
                invalid.validate(PointerWidth::Bits64),
                Err(ValidationError::TypeMismatch {expected: Type::Str, actual, ..}) if actual == parameter
            ));
        }
    }
    let profile = PointerWidth::Bits64;
    let unit = unit(profile, vec![instructions(Type::Str)], &["private_result"]);
    assert!(matches!(
        lower_unit_with_host_imports(
            &unit,
            &[HostImport {
                capability: HostCapabilityId(0),
                specifier: "./host.mjs",
                exported_name: "read"
            }]
        ),
        Err(LoweringError::UnsupportedSignature)
    ));

    let public_input = Function {
        parameters: vec![Type::Str],
        result: Type::Bool,
        blocks: vec![Block {
            parameters: vec![(ValueId(0), Type::Str)],
            instructions: vec![Instruction {
                operation: Operation::StrIsEmpty(ValueId(0)),
                result: ValueId(1),
            }],
            terminator: Terminator::Return(ValueId(1)),
        }],
    };
    let unit = CompilationUnit::validate(
        vec![public_input],
        vec![Export {
            name: "empty".into(),
            function: FunctionId(0),
        }],
        Boundary::CheckedRustScalars,
        profile,
    )
    .unwrap();
    assert_eq!(
        lower_unit(&unit).unwrap_err(),
        LoweringError::UnsupportedSignature
    );
}

#[cfg(feature = "compact-control")]
#[test]
fn compact_trim_checks_only_the_edges_of_an_already_trimmed_string() {
    let unit = unit(
        PointerWidth::Bits64,
        vec![instructions(Type::String)],
        &["trim"],
    );
    let program = lower_unit_with_host_imports(
        &unit,
        &[HostImport {
            capability: HostCapabilityId(0),
            specifier: "data:text/javascript,export function read(){return globalThis.fixture()}",
            exported_name: "read",
        }],
    )
    .unwrap();
    // Count calls in the test module only. No timing threshold or generated symbol ID.
    let script = r#"
import assert from 'node:assert/strict';
let source = '';
for await (const part of process.stdin) source += part;
source = source.replace(/function [\w$]+_rustWhitespace\([^)]*\)\s*\{/, '$&globalThis.probes++;');
const m = await import('data:text/javascript,' + encodeURIComponent(source));
const input = '🦀' + 'abc \u0085'.repeat(1000) + '🦀';
let reads = 0;
globalThis.fixture = () => {reads++; return input;};
globalThis.probes = 0;
assert.equal(m.trim(), input);
assert.equal(reads, 1);
assert.equal(globalThis.probes, 2);
for (const key of ['0', '-1']) {
    Object.defineProperty(String.prototype, key, {get() {throw Error('out-of-bounds read')}});
}
globalThis.fixture = () => '';
globalThis.probes = 0;
assert.equal(m.trim(), '');
assert.equal(globalThis.probes, 0);
"#;
    let mut child = Command::new("node")
        .args(["--input-type=module", "-e", script])
        .stdin(Stdio::piped())
        .spawn()
        .unwrap();
    child
        .stdin
        .take()
        .unwrap()
        .write_all(program.source().as_bytes())
        .unwrap();
    assert!(child.wait().unwrap().success());
}
