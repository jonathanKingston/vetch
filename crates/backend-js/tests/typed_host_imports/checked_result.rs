use super::*;
use std::sync::Arc;

const ERROR: RecordId = RecordId(0);
const ERROR_TYPE: Type = Type::Record(ERROR);

fn layout(success: ResultPayload) -> ResultType {
    ResultType::new(success, ResultPayload::Value(OptionPayload::Record(ERROR)))
}

fn unit(success: ResultPayload) -> CompilationUnit {
    let layout = layout(success);
    let edge = |target| Edge {
        target: BlockId(target),
        arguments: vec![],
    };
    let types = [
        ("read", vec![], Type::Result(layout)),
        ("success", vec![layout.payload(ResultArm::Ok)], COUNT),
        ("failure", vec![Type::String], COUNT),
    ];
    build(
        Function {
            parameters: vec![],
            result: COUNT,
            blocks: vec![
                Block {
                    parameters: vec![],
                    instructions: vec![Instruction {
                        result: ValueId(0),
                        operation: Operation::HostCall {
                            capability: HostCapabilityId(0),
                            arguments: vec![],
                        },
                    }],
                    terminator: Terminator::MatchResult {
                        result: ValueId(0),
                        ok: edge(1),
                        err: edge(2),
                    },
                },
                Block {
                    parameters: vec![(ValueId(1), layout.payload(ResultArm::Ok))],
                    instructions: vec![step(2, 1, 1)],
                    terminator: Terminator::Return(ValueId(2)),
                },
                Block {
                    parameters: vec![(ValueId(3), ERROR_TYPE)],
                    instructions: vec![
                        Instruction {
                            result: ValueId(4),
                            operation: Operation::RecordField {
                                record: ValueId(3),
                                field: 0,
                            },
                        },
                        step(5, 2, 4),
                    ],
                    terminator: Terminator::Return(ValueId(5)),
                },
            ],
        },
        types
            .into_iter()
            .map(|(name, parameters, result)| HostCapability {
                name: name.into(),
                parameters,
                result,
            })
            .collect(),
        vec![RecordLayout {
            fields: vec![RecordField {
                name: "name".into(),
                ty: Type::String,
            }],
        }],
    )
}

struct ReferenceHost {
    next: Result<Value, HostFailure>,
    visited: Vec<(String, Vec<Value>)>,
}

impl Host for ReferenceHost {
    fn call(&mut self, host: &HostCapability, args: &[Value]) -> Result<Value, HostFailure> {
        self.visited.push((host.name.clone(), args.to_vec()));
        match host.name.as_str() {
            "read" => self.next.clone(),
            "success" => Ok(number(1)),
            "failure" => Ok(number(2)),
            _ => unreachable!("unexpected host"),
        }
    }
}

fn number(value: u64) -> Value {
    Value::UInt {
        ty: UInt::U32,
        value,
    }
}

#[test]
fn reference_host_only_enters_the_selected_result_arm() {
    let success = ResultPayload::Value(OptionPayload::UInt(UInt::U32));
    let unit = unit(success);
    let result = |arm, value| Value::Result {
        layout: layout(success),
        arm,
        payload: Arc::new(value),
    };
    let run = |next, visited: &[&str]| {
        let mut host = ReferenceHost {
            next,
            visited: vec![],
        };
        let mut storage = unit.record_storage();
        let value = unit.execute_with_host(FunctionId(0), &[], 50, &mut storage, &mut host);
        assert_eq!(
            host.visited
                .iter()
                .map(|(name, _)| name.as_str())
                .collect::<Vec<_>>(),
            visited
        );
        value
    };
    assert_eq!(
        run(Ok(result(ResultArm::Ok, number(0))), &["read", "success"]),
        Ok(number(1))
    );
    let name = Value::String("SyntaxError".into());
    assert_eq!(
        run(
            Ok(result(ResultArm::Err, Value::record(ERROR, vec![name]))),
            &["read", "failure"]
        ),
        Ok(number(2)),
    );
    assert_eq!(
        run(Ok(result(ResultArm::Ok, Value::Bool(false))), &["read"]),
        Err(ExecutionError::HostResultShape(HostCapabilityId(0)))
    );
    assert_eq!(
        run(
            Ok(result(ResultArm::Ok, number(u64::from(u32::MAX) + 1))),
            &["read"]
        ),
        Err(ExecutionError::HostResultOutOfRange(HostCapabilityId(0)))
    );
    let error = HostFailure {
        message: "native throw".into(),
    };
    assert_eq!(
        run(Err(error.clone()), &["read"]),
        Err(ExecutionError::HostFailure {
            capability: HostCapabilityId(0),
            error,
        })
    );
}

#[test]
fn oxc_decodes_owned_result_payloads_and_preserves_exceptions() {
    let host = data_module(
        "export function read() { trace.push('read'); return readResult(); }
         export function success(value) { trace.push(['ok', value]); return 1; }
         export function failure(name) { trace.push(['err', name]); return 2; }",
    );
    let imports = [
        binding(0, &host, "read"),
        binding(1, &host, "success"),
        binding(2, &host, "failure"),
    ];
    let cases = [
        (
            ResultPayload::Value(OptionPayload::UInt(UInt::U32)),
            "0",
            "[4294967296, -1, 1.5, 1n, '0']",
        ),
        (
            ResultPayload::Value(OptionPayload::Unit),
            "undefined",
            "[null, 0, false]",
        ),
        (
            ResultPayload::Value(OptionPayload::Bool),
            "false",
            "[null, 0, 'false']",
        ),
        (
            ResultPayload::Value(OptionPayload::String),
            "'💡é'",
            "[null, 0, '\\uD800']",
        ),
        (
            ResultPayload::Optional(OptionPayload::String),
            "{value: '💡é'}",
            "[undefined, {}, {value: 0}, {value: '\\uD800'}, {value: '', x: 0}]",
        ),
    ];
    let script = r#"
import assert from 'node:assert/strict';
let src = '';
for await (const chunk of process.stdin) src += chunk;
const {run} = await import('data:text/javascript,' + encodeURIComponent(src));
globalThis.trace = [];
const good = __GOOD__;
const invalidPayloads = __INVALID__;
globalThis.readResult = () => ({get ok() {trace.push('ok getter'); return good}});
assert.equal(run(), 1);
assert.deepEqual(trace.splice(0), ['read', 'ok getter', ['ok', good]]);
readResult = () => ({err: {get name() {trace.push('name getter'); return 'SyntaxError'}}});
assert.equal(run(), 2);
assert.deepEqual(trace.splice(0), ['read', 'name getter', ['err', 'SyntaxError']]);
for (const malformed of [null, [], {}, {ok: good, err: {name:'Error'}}, {err: {name:false}},
                        Object.create({ok: good}), ...invalidPayloads.map(ok => ({ok}))]) {
    readResult = () => malformed;
    assert.throws(run, TypeError);
    assert.deepEqual(trace.splice(0), ['read']);
}
const marker = new Error('original host exception');
for (const throwing of [() => {throw marker}, () => ({get ok() {throw marker}}),
                        () => new Proxy({}, {ownKeys() {throw marker}})]) {
    readResult = throwing;
    assert.throws(run, error => error === marker);
    assert.deepEqual(trace.splice(0), ['read']);
}
"#;
    for (success, good, invalid) in cases {
        let generated = lower_unit_with_host_imports(&unit(success), &imports).unwrap();
        let test = script
            .replace("__GOOD__", good)
            .replace("__INVALID__", invalid);
        let mut child = Command::new("node")
            .args(["--input-type=module", "-e", &test])
            .stdin(Stdio::piped())
            .stdout(Stdio::piped())
            .stderr(Stdio::piped())
            .spawn()
            .unwrap();
        child
            .stdin
            .take()
            .unwrap()
            .write_all(generated.source().as_bytes())
            .unwrap();
        let checked = child.wait_with_output().unwrap();
        assert!(
            checked.status.success(),
            "{}",
            String::from_utf8_lossy(&checked.stderr)
        );
    }
}

#[test]
fn a_private_result_transfers_only_its_payload_on_backward_edges() {
    let shape = ResultType::new(
        ResultPayload::Value(OptionPayload::UInt(UInt::U32)),
        ResultPayload::Value(OptionPayload::Bool),
    );
    let edge = |target| Edge {
        target: BlockId(target),
        arguments: vec![],
    };
    let match_arm = |arm, cursor, value| Block {
        parameters: vec![],
        instructions: vec![
            Instruction {
                result: ValueId(cursor),
                operation: Operation::Literal(value),
            },
            Instruction {
                result: ValueId(cursor + 1),
                operation: Operation::Result {
                    layout: shape,
                    arm,
                    payload: ValueId(cursor),
                },
            },
        ],
        terminator: Terminator::MatchResult {
            result: ValueId(cursor + 1),
            ok: edge(1),
            err: edge(2),
        },
    };
    let function = Function {
        parameters: vec![Type::Bool],
        result: COUNT,
        blocks: vec![
            Block {
                parameters: vec![(ValueId(0), Type::Bool)],
                instructions: vec![],
                terminator: Terminator::Branch {
                    condition: ValueId(0),
                    yes: edge(3),
                    no: edge(4),
                },
            },
            Block {
                parameters: vec![(ValueId(1), COUNT)],
                instructions: vec![],
                terminator: Terminator::Return(ValueId(1)),
            },
            Block {
                parameters: vec![(ValueId(2), Type::Bool)],
                instructions: vec![Instruction {
                    result: ValueId(3),
                    operation: Operation::Literal(number(7)),
                }],
                terminator: Terminator::Return(ValueId(3)),
            },
            match_arm(ResultArm::Ok, 4, number(21)),
            match_arm(ResultArm::Err, 6, Value::Bool(false)),
        ],
    };
    let unit = build(function, vec![], vec![]);
    for (flag, expected) in [(true, 21), (false, 7)] {
        assert_eq!(
            unit.execute(FunctionId(0), &[Value::Bool(flag)], 50),
            Ok(number(expected))
        );
    }
    let generated = backend_js::lower_unit(&unit).unwrap();
    // Compact control structures the graph by its real (acyclic) edges.
    assert_eq!(
        generated.source().contains("while"),
        !cfg!(feature = "compact-control"),
        "Result edges must participate in cycle detection"
    );
    let url = data_module(generated.source());
    let script = r#"
import assert from 'node:assert/strict';
const {run} = await import(process.argv[1]);
assert.equal(run(true), 21);
assert.equal(run(false), 7);
"#;
    let checked = Command::new("node")
        .args(["--input-type=module", "-e", script, &url])
        .output()
        .unwrap();
    assert!(
        checked.status.success(),
        "{}",
        String::from_utf8_lossy(&checked.stderr)
    );
}

#[test]
fn private_result_keeps_zero_handle_distinct_from_absence() {
    const HANDLE: RecordId = RecordId(0);
    let optional = Type::OptionalRecord(HANDLE);
    let layout = ResultType::new(
        ResultPayload::OptionalRecord(HANDLE),
        ResultPayload::Value(OptionPayload::Bool),
    );
    let edge = |target| Edge {
        target: BlockId(target),
        arguments: vec![],
    };
    let op = |id, operation| Instruction {
        result: ValueId(id),
        operation,
    };
    let make_result = |id, input, arm| {
        op(
            id,
            Operation::Result {
                layout,
                arm,
                payload: ValueId(input),
            },
        )
    };
    let matched = |input| Terminator::MatchResult {
        result: ValueId(input),
        ok: edge(3),
        err: edge(6),
    };
    let unit = build(
        Function {
            parameters: vec![Type::Bool, Type::Bool],
            result: COUNT,
            blocks: vec![
                Block {
                    parameters: vec![(ValueId(0), Type::Bool), (ValueId(1), Type::Bool)],
                    instructions: vec![],
                    terminator: Terminator::Branch {
                        condition: ValueId(0),
                        yes: Edge {
                            target: BlockId(1),
                            arguments: vec![ValueId(1)],
                        },
                        no: edge(2),
                    },
                },
                Block {
                    parameters: vec![(ValueId(2), Type::Bool)],
                    instructions: vec![],
                    terminator: Terminator::Branch {
                        condition: ValueId(2),
                        yes: edge(7),
                        no: edge(8),
                    },
                },
                Block {
                    parameters: vec![],
                    instructions: vec![
                        op(3, Operation::Literal(Value::Bool(false))),
                        make_result(4, 3, ResultArm::Err),
                    ],
                    terminator: matched(4),
                },
                Block {
                    parameters: vec![(ValueId(5), optional)],
                    instructions: vec![],
                    terminator: Terminator::MatchOptionalRecord {
                        option: ValueId(5),
                        some: edge(4),
                        none: edge(5),
                    },
                },
                Block {
                    parameters: vec![(ValueId(6), Type::Record(HANDLE))],
                    instructions: vec![op(
                        7,
                        Operation::RecordField {
                            record: ValueId(6),
                            field: 0,
                        },
                    )],
                    terminator: Terminator::Return(ValueId(7)),
                },
                Block {
                    parameters: vec![],
                    instructions: vec![op(8, Operation::Literal(number(1)))],
                    terminator: Terminator::Return(ValueId(8)),
                },
                Block {
                    parameters: vec![(ValueId(9), Type::Bool)],
                    instructions: vec![op(10, Operation::Literal(number(2)))],
                    terminator: Terminator::Return(ValueId(10)),
                },
                Block {
                    parameters: vec![],
                    instructions: vec![
                        op(11, Operation::Literal(number(0))),
                        op(
                            12,
                            Operation::Record {
                                record: HANDLE,
                                fields: vec![ValueId(11)],
                            },
                        ),
                        op(13, Operation::OptionalRecordSome(ValueId(12))),
                        make_result(14, 13, ResultArm::Ok),
                    ],
                    terminator: matched(14),
                },
                Block {
                    parameters: vec![],
                    instructions: vec![
                        op(15, Operation::OptionalRecordNone(HANDLE)),
                        make_result(16, 15, ResultArm::Ok),
                    ],
                    terminator: matched(16),
                },
            ],
        },
        vec![],
        vec![RecordLayout {
            fields: vec![RecordField {
                name: "raw".into(),
                ty: COUNT,
            }],
        }],
    );
    for (ok, some, expected) in [(true, true, 0), (true, false, 1), (false, true, 2)] {
        assert_eq!(
            unit.execute(FunctionId(0), &[Value::Bool(ok), Value::Bool(some)], 50),
            Ok(number(expected))
        );
    }
    let generated = backend_js::lower_unit(&unit).unwrap();
    let url = data_module(generated.source());
    let script = r#"
import assert from 'node:assert/strict';
const {run} = await import(process.argv[1]);
assert.equal(run(true, true), 0);
assert.equal(run(true, false), 1);
assert.equal(run(false, true), 2);
"#;
    let checked = Command::new("node")
        .args(["--input-type=module", "-e", script, &url])
        .output()
        .unwrap();
    assert!(
        checked.status.success(),
        "{}",
        String::from_utf8_lossy(&checked.stderr)
    );
}

#[test]
fn compact_decoders_share_only_equal_success_types_and_still_read_each_result() {
    let number = OptionPayload::UInt(UInt::U32);
    let capabilities = [
        ("first", number),
        ("second", number),
        ("flag", OptionPayload::Bool),
    ];
    let module = build(
        Function {
            parameters: vec![COUNT],
            result: COUNT,
            blocks: vec![Block {
                parameters: vec![(ValueId(0), COUNT)],
                instructions: (0..3).map(|i| step(i + 1, i, 0)).collect(),
                terminator: Terminator::Return(ValueId(0)),
            }],
        },
        capabilities
            .iter()
            .map(|&(name, payload)| HostCapability {
                name: name.into(),
                parameters: vec![COUNT],
                result: Type::Result(layout(ResultPayload::Value(payload))),
            })
            .collect(),
        vec![RecordLayout {
            fields: vec![RecordField {
                name: "name".into(),
                ty: Type::String,
            }],
        }],
    );
    let host = data_module("export const first=()=>read(1), second=()=>read(2), flag=()=>read(3);");
    let imports: Vec<_> = capabilities
        .iter()
        .enumerate()
        .map(|(i, (name, _))| binding(i, &host, name))
        .collect();
    let generated = lower_unit_with_host_imports(&module, &imports).unwrap();
    let source = generated.source();
    let decoders = source
        .lines()
        .filter(|s| s.starts_with("function ") && s.contains("_checkedResult("))
        .count();
    assert_eq!(
        decoders,
        if cfg!(feature = "compact-control") {
            2
        } else {
            3
        }
    );
    let script = r#"
import assert from 'node:assert/strict';
const {run} = await import('data:text/javascript,' + encodeURIComponent(process.argv[1]));
const marker = {}, calls = [];
let bad = 0;
globalThis.read = i => ({get ok() {
    calls.push(i);
    if (bad === -i) throw marker;
    if (bad === i) return i === 3 ? 0 : false;
    return i === 3 ? false : 0;
}});
assert.equal(run(7), 7);
assert.deepEqual(calls.splice(0), [1,2,3]);
for (bad of [1,2,3,-1,-2,-3]) {
    assert.throws(() => run(7), bad > 0 ? TypeError : e => e === marker);
    assert.deepEqual(calls.splice(0), [1,2,3].slice(0,Math.abs(bad)));
}
"#;
    assert!(
        Command::new("node")
            .args(["--input-type=module", "-e", script, source])
            .status()
            .unwrap()
            .success()
    );
}
