//! Tests use the unchanged revised extraction, never a handwritten call facsimile.
use super::revised_todo_leaves_fixture::{function_body, read};
use super::*;
use serde_json::{Value, json};
use std::io::Write;
use std::process::{Command, Stdio};

fn lower(source: &l::Source, name: &str) -> Result<Program> {
    let hosts = crate::llbc_host_capabilities::resolve(source, &read("LLBC_REVISED_TODO_HOSTS"))?;
    let (program, capabilities, _) = lower_hosted(
        source,
        &[name.to_owned()],
        source.translated.pointer_width()?,
        &hosts,
        true,
    )?;
    assert!(capabilities.is_empty());
    Ok(program)
}

fn checked(source: &l::Source, name: &str) -> c::CompilationUnit {
    let p = lower(source, name).unwrap();
    c::CompilationUnit::validate_with_hosts(
        p.functions,
        vec![c::Export {
            name: "run".into(),
            function: c::FunctionId(0),
        }],
        c::Boundary::CheckedRustText,
        source.translated.pointer_width().unwrap(),
        p.records,
        p.enums,
        vec![],
    )
    .unwrap()
}

fn node(unit: &c::CompilationUnit, cases: Vec<Value>) {
    let generate = || backend_js::lower_unit(unit).unwrap();
    let emitted = generate();
    assert_eq!(emitted.source(), generate().source());
    let code = format!(
        r#"import assert from "node:assert/strict";
        const {{run}}=await import("data:text/javascript,"+encodeURIComponent({}));
        for(const [input,expected] of {})assert.deepEqual(run(input),expected);
        for(const invalid of [null,0,{{}},new String("x"),"\ud800","\udfff"])assert.throws(()=>run(invalid));"#,
        json!(emitted.source()),
        json!(cases)
    );
    run_node(&code);
}

fn run_node(code: &str) {
    let mut child = Command::new("node")
        .arg("--input-type=module")
        .stdin(Stdio::piped())
        .spawn()
        .unwrap();
    child
        .stdin
        .take()
        .unwrap()
        .write_all(code.as_bytes())
        .unwrap();
    assert!(child.wait().unwrap().success());
}

mod codec;
mod native;
mod parser;
mod save;
mod source;

#[test]
#[ignore = "requires the saved revised LLBC and bindings"]
fn suffix_loop_and_prefix_search() {
    let source: l::Source = serde_json::from_slice(&read("LLBC_REVISED_TODO")).unwrap();
    assert_eq!(
        owned_text::Intrinsics::identify(&source)
            .unwrap()
            .patterns
            .values()
            .filter(|r| r.is_ok())
            .count(),
        6
    );
    let unit = checked(&source, "escapes_next");
    let mut cases = vec![];
    for input in ["", "a", "\\\"", "💡\\🚀", "é\u{301}", "\0\n", "\\"] {
        for i in 0..9 {
            let input = input.to_owned() + &"\\".repeat(i);
            let expected = input.chars().rev().take_while(|c| *c == '\\').count() % 2 != 0;
            assert_eq!(
                unit.execute(
                    c::FunctionId(0),
                    &[c::Value::Str(input.as_str().into())],
                    10000
                )
                .unwrap(),
                c::Value::Bool(expected)
            );
            cases.push(json!([input, expected]));
        }
    }
    node(&unit, cases);
    // Include callees so splitting out a second digit scan is caught too.
    let p = lower(&source, "decode_number").unwrap();
    assert_eq!(
        p.functions
            .iter()
            .flat_map(|f| &f.blocks)
            .flat_map(|b| &b.instructions)
            .filter(|i| matches!(i.operation, c::Operation::StrStripPrefix { .. }))
            .count(),
        1
    );
}

#[test]
#[ignore = "requires the saved revised LLBC and bindings"]
fn number_append_loop() {
    let source: l::Source = serde_json::from_slice(&read("LLBC_REVISED_TODO")).unwrap();
    let unit = checked(&source, "encode_number");
    let numbers = [
        0u32,
        1,
        10,
        15,
        99,
        100,
        101,
        1024,
        1010101,
        1_000_000_000,
        u32::MAX,
    ];
    for n in numbers {
        assert_eq!(
            unit.execute(
                c::FunctionId(0),
                &[c::Value::UInt {
                    ty: c::UInt::U32,
                    value: n.into()
                }],
                100_000
            )
            .unwrap(),
            c::Value::String(n.to_string().into())
        );
    }
    let code = backend_js::lower_unit(&unit).unwrap();
    assert_eq!(
        code.source(),
        backend_js::lower_unit(&unit).unwrap().source()
    );
    let script = format!(
        r#"import assert from "node:assert/strict";const {{run}}=await import("data:text/javascript,"+encodeURIComponent({}));for(const n of {})assert.equal(run(n),String(n));"#,
        json!(code.source()),
        json!(numbers)
    );
    assert!(
        Command::new("node")
            .args(["--input-type=module", "-e", &script])
            .status()
            .unwrap()
            .success()
    );
}
