//! Join the two unmodified private functions with a test-only Option
//! adapter. No public record or borrowed-text export is enabled.
use super::*;
use crate::llbc_unit::revised_todo_leaves_fixture::inst;
use c::{
    Block, BlockId, Edge, Function, FunctionId, Operation as Op, Terminator as End, Type,
    ValueId as Id,
};

fn joined(source: &l::Source) -> Result<(c::CompilationUnit, FunctionId)> {
    let hosts = crate::llbc_host_capabilities::resolve(source, &read("LLBC_REVISED_TODO_HOSTS"))?;
    let profile = source.translated.pointer_width()?;
    let encode = source
        .translated
        .fun_decls
        .iter()
        .flatten()
        .find(|f| f.item_meta.name.last().and_then(l::PathPart::ident) == Some("encode"))
        .unwrap()
        .def_id;
    let out = lower_configured(
        source,
        &["decode".into()],
        profile,
        &hosts,
        true,
        None,
        PrivateDependencies {
            callees: &[encode],
            hosts: &[],
        },
    )?;
    let encoder = out.calls[&encode].function;
    let (mut p, capabilities, _) = out.into_artifacts();
    assert!(capabilities.is_empty());
    let Type::OptionalRecord(layout) = p.functions[0].result else {
        panic!("missing decoded snapshot")
    };
    let adapter = FunctionId(p.functions.len());
    let edge = |i| Edge {
        target: BlockId(i),
        arguments: vec![],
    };
    p.functions.push(Function {
        parameters: vec![Type::Str],
        result: Type::Option(c::OptionPayload::String),
        blocks: vec![
            Block {
                parameters: vec![(Id(0), Type::Str)],
                instructions: vec![inst(
                    1,
                    Op::Call {
                        function: FunctionId(0),
                        arguments: vec![Id(0)],
                    },
                )],
                terminator: End::MatchOptionalRecord {
                    option: Id(1),
                    some: edge(1),
                    none: edge(2),
                },
            },
            Block {
                parameters: vec![(Id(2), Type::Record(layout))],
                instructions: vec![
                    inst(
                        3,
                        Op::RecordAllocate {
                            value: Id(2),
                            access: c::RecordAccess::ReadOnly,
                        },
                    ),
                    inst(
                        4,
                        Op::Call {
                            function: encoder,
                            arguments: vec![Id(3)],
                        },
                    ),
                    inst(5, Op::OptionSome(Id(4))),
                ],
                terminator: End::Return(Id(5)),
            },
            Block {
                parameters: vec![],
                instructions: vec![inst(6, Op::OptionNone(c::OptionPayload::String))],
                terminator: End::Return(Id(6)),
            },
        ],
    });
    Ok((
        c::CompilationUnit::validate_with_hosts(
            p.functions,
            vec![c::Export {
                name: "run".into(),
                function: adapter,
            }],
            c::Boundary::CheckedRustText,
            profile,
            p.records,
            p.enums,
            vec![],
        )
        .unwrap(),
        adapter,
    ))
}

pub(super) fn native(cases: &[String], codec: bool) -> Vec<Option<String>> {
    let root = std::path::Path::new(env!("CARGO_MANIFEST_DIR"))
        .parent()
        .unwrap();
    let dir = std::path::PathBuf::from(std::env::var_os("JSON_BUILD").unwrap());
    let bin = dir.join(format!("codec-oracle-{}-{codec}", std::process::id()));
    assert!(
        Command::new("rustc")
            .arg("--edition=2024")
            .arg(root.join("tools/revised_load_oracle.rs"))
            .arg("-o")
            .arg(&bin)
            .status()
            .unwrap()
            .success()
    );
    let mut child = Command::new(bin)
        .args(codec.then_some("--codec"))
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .spawn()
        .unwrap();
    let mut input = child.stdin.take().unwrap();
    for text in cases {
        input
            .write_all(&u32::try_from(text.len()).unwrap().to_le_bytes())
            .unwrap();
        input.write_all(text.as_bytes()).unwrap();
    }
    drop(input);
    let output = child.wait_with_output().unwrap();
    assert!(output.status.success());
    let lines = String::from_utf8(output.stdout).unwrap();
    let rows: Vec<_> = lines
        .lines()
        .map(|line| (line != "null").then(|| line.to_owned()))
        .collect();
    assert_eq!(rows.len(), cases.len());
    rows
}

#[test]
#[ignore = "needs the original revised extraction, hosts and JSON_BUILD"]
fn private_codec_against_native() {
    let source: l::Source = serde_json::from_slice(&read("LLBC_REVISED_TODO")).unwrap();
    let (unit, adapter) = joined(&source).unwrap();
    let mut cases = vec![
        "".to_owned(),
        "null".into(),
        "{}".into(),
        r#"{"version":1,"next_id":1,"tasks":[]}"#.into(),
    ];
    for title in [
        "",
        " left | right ",
        "é💡e\u{301}",
        "a,\"\\\n\r\t\u{0}",
        "\u{1f}$&$1",
        "\\\"",
        "x]}{",
    ] {
        let valid = format!(
            r#"{{"version":1,"next_id":4294967295,"tasks":[{{"id":0,"completed":false,"title":{}}},{{"id":4294967294,"completed":true,"title":"two"}}]}}"#,
            json!(title)
        );
        cases.extend([
            valid.clone(),
            valid.replace("false", "False"),
            valid.replace("true", "false"),
            valid.trim_end_matches('}').to_owned(),
        ]);
    }
    // Vary the integer immediately before the task fields and keep the title
    // spelling intact, including inputs that a general JSON parser would change.
    for id in [
        "0",
        "109",
        "4294967295",
        "",
        "01",
        "1e2",
        "4294967296",
        "42949672950",
    ] {
        cases.push(format!(
            r#"{{"version":1,"next_id":2,"tasks":[{{"id":{id},"completed":false,"title":"a\n\"b😀"}}]}}"#
        ));
    }
    for title in [
        "\n",
        "\0",
        r"\/",
        r"\u000a",
        r"\u000A",
        r"\n",
        r"\ud83d\ude00",
        "😀",
        r"\u0000",
    ] {
        cases.push(format!(
            r#"{{"version":1,"next_id":2,"tasks":[{{"id":10,"completed":false,"title":"A{title}B"}}]}}"#
        ));
    }
    let expected = native(&cases, true);
    assert!(expected.iter().flatten().count() >= 12);
    let mut node_cases = vec![];
    for (input, row) in cases.iter().zip(expected) {
        let actual = unit
            .execute(adapter, &[c::Value::Str(input.as_str().into())], 10_000_000)
            .unwrap();
        let c::Value::Option { value, .. } = actual else {
            panic!()
        };
        assert_eq!(
            value.as_deref(),
            row.as_deref()
                .map(|text| c::Value::String(text.into()))
                .as_ref(),
            "{input:?}"
        );
        node_cases.push(json!([input, row.map(|v| json!({"value":v}))]));
    }
    node(&unit, node_cases);
}

#[test]
#[ignore = "needs the original revised extraction and bindings"]
fn refuse_escaped_or_forged_fold() {
    let doc: Value = serde_json::from_slice(&read("LLBC_REVISED_TODO")).unwrap();
    let check = |input: Value| {
        let source: l::Source = serde_json::from_value(input).unwrap();
        let hosts =
            crate::llbc_host_capabilities::resolve(&source, &read("LLBC_REVISED_TODO_HOSTS"))
                .unwrap();
        let d = source
            .translated
            .fun_decls
            .iter()
            .flatten()
            .find(|f| f.item_meta.name.last().and_then(l::PathPart::ident) == Some("encode"))
            .unwrap();
        lower_configured(
            &source,
            &[],
            source.translated.pointer_width().unwrap(),
            &hosts,
            true,
            None,
            PrivateDependencies {
                callees: &[d.def_id],
                hosts: &[],
            },
        )
        .map(|_| ())
    };
    check(doc.clone()).unwrap();
    for (nested, i, key, bad) in [
        (false, 18, "/StorageDead", json!(9)),
        (
            false,
            19,
            "/Call/on_unwind/statements/0/kind/Drop/place/kind/Local",
            json!(10),
        ),
        (false, 19, "/Call/call/args/0/Move/kind/Local", json!(16)),
        (
            false,
            22,
            "/Call/on_unwind/statements/1/kind/Drop/fn_ptr/kind/Fun",
            json!(999999),
        ),
        (
            true,
            9,
            "/Call/on_unwind/statements/0/kind/Drop/place/kind/Local",
            json!(10),
        ),
        (true, 24, "/Call/call/args/1/Move/kind/Local", json!(23)),
        (
            true,
            24,
            "/Call/on_unwind/statements/0/kind/Drop/place/kind/Local",
            json!(54),
        ),
        (true, 27, "/Assign/1/Ref/kind", json!("Mut")),
        (true, 37, "/Assign/1/Use/0/Copy/1", json!(null)),
        (true, 62, "/Assign/1/Use/0/Copy/1", json!(null)),
        (true, 65, "/StorageDead", json!(54)),
        (
            true,
            98,
            "/Assign/1/Ref/place/kind/Projection/0/kind/Projection/0/kind/Local",
            json!(28),
        ),
        (true, 102, "/Call/call/args/0/Move/kind/Local", json!(66)),
        (
            true,
            108,
            "/Call/on_unwind/statements/2/kind/Drop/place/kind/Local",
            json!(43),
        ),
        (true, 136, "/StorageDead", json!(27)),
        (true, 137, "/StorageDead", json!(1)),
    ] {
        let mut input = doc.clone();
        let mut steps = function_body(&mut input, &["todomvc", "json", "encode"]);
        if nested {
            steps = steps[66]["kind"]["Loop"]["statements"]
                .as_array_mut()
                .unwrap();
        }
        let slot = steps[i]["kind"].pointer_mut(key).unwrap();
        assert_ne!(*slot, bad);
        *slot = bad;
        assert!(check(input).is_err(), "accepted {i} {key}");
    }
}
