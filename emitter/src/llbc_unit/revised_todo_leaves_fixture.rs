//! Exercise the otherwise private storage and required-element helpers from
//! the unchanged revised TodoMVC extraction, through the shared target.
use super::*;
use c::{
    Block, BlockId, Edge, Export, Function, Instruction, Operation, Terminator, Type, Value,
    ValueId,
};
use serde_json::{Value as Json, json};
use std::{fmt::Write as _, fs, process::Command};

const COUNT: Type = Type::UInt(c::UInt::U32);
const SELECTOR: &str = "#élément-📝";

pub(super) fn read(name: &str) -> Vec<u8> {
    fs::read(std::env::var_os(name).unwrap()).unwrap()
}

fn lower(
    document: &Json,
    bindings: &[u8],
) -> Result<(
    Program,
    Vec<c::HostCapability>,
    HostTargets,
    c::PointerWidth,
)> {
    let source: l::Source = serde_json::from_value(document.clone()).unwrap();
    let profile = source.translated.pointer_width()?;
    let hosts = crate::llbc_host_capabilities::resolve(&source, bindings)?;
    let (program, capabilities, targets) = lower_hosted(
        &source,
        &["storage".into(), "required".into()],
        profile,
        &hosts,
        true,
    )?;
    Ok((program, capabilities, targets, profile))
}

pub(super) fn function_body<'a>(document: &'a mut Json, path: &[&str]) -> &'a mut Vec<Json> {
    document["translated"]["fun_decls"]
        .as_array_mut()
        .unwrap()
        .iter_mut()
        .filter_map(|slot| slot.get_mut("Ok"))
        .find(|decl| {
            crate::llbc::wire::path(decl["item_meta"]["name"].clone())
                .unwrap()
                .as_array()
                .is_some_and(|parts| {
                    parts
                        .iter()
                        .map(|part| part["Ident"][0].as_str())
                        .eq(path.iter().copied().map(Some))
                })
        })
        .unwrap()["body"]["Structured"]["body"]["statements"]
        .as_array_mut()
        .unwrap()
}

pub(super) fn inst(id: usize, operation: Operation) -> Instruction {
    Instruction {
        result: ValueId(id),
        operation,
    }
}

fn edge(target: usize) -> Edge {
    Edge {
        target: BlockId(target),
        arguments: vec![],
    }
}

fn close(
    (mut program, capabilities, targets, profile): (
        Program,
        Vec<c::HostCapability>,
        HostTargets,
        c::PointerWidth,
    ),
) -> (c::CompilationUnit, HostTargets) {
    let Type::OptionalRecord(storage) = program.functions[0].result else {
        panic!("expected private Option<Storage>");
    };
    assert!(program.functions[0].parameters.is_empty());
    let Type::Record(element) = program.functions[1].result else {
        panic!("expected private Element");
    };
    assert_eq!(program.functions[1].parameters, [Type::Str]);
    for record in [storage, element] {
        let [field] = program.records[record.0].fields.as_slice() else {
            panic!("expected one handle field");
        };
        assert_eq!((field.name.as_str(), field.ty), ("raw", COUNT));
    }

    // Test adapters expose only u32 values. The underlying app functions,
    // their selected source dependencies and imports remain as lowered.
    let storage_fn = c::FunctionId(program.functions.len());
    program.functions.push(Function {
        parameters: vec![],
        result: COUNT,
        blocks: vec![
            Block {
                parameters: vec![],
                instructions: vec![inst(
                    0,
                    Operation::Call {
                        function: c::FunctionId(0),
                        arguments: vec![],
                    },
                )],
                terminator: Terminator::MatchOptionalRecord {
                    option: ValueId(0),
                    some: edge(1),
                    none: edge(2),
                },
            },
            Block {
                parameters: vec![(ValueId(1), Type::Record(storage))],
                instructions: vec![inst(
                    2,
                    Operation::RecordField {
                        record: ValueId(1),
                        field: 0,
                    },
                )],
                terminator: Terminator::Return(ValueId(2)),
            },
            Block {
                parameters: vec![],
                instructions: vec![inst(
                    3,
                    Operation::Literal(Value::UInt {
                        ty: c::UInt::U32,
                        value: 0,
                    }),
                )],
                terminator: Terminator::Return(ValueId(3)),
            },
        ],
    });
    let required_fn = c::FunctionId(program.functions.len());
    program.functions.push(Function {
        parameters: vec![],
        result: COUNT,
        blocks: vec![Block {
            parameters: vec![],
            instructions: vec![
                inst(0, Operation::Literal(Value::Str(SELECTOR.into()))),
                inst(
                    1,
                    Operation::Call {
                        function: c::FunctionId(1),
                        arguments: vec![ValueId(0)],
                    },
                ),
                inst(
                    2,
                    Operation::RecordField {
                        record: ValueId(1),
                        field: 0,
                    },
                ),
            ],
            terminator: Terminator::Return(ValueId(2)),
        }],
    });
    let unit = c::CompilationUnit::validate_with_hosts(
        program.functions,
        [("storageRaw", storage_fn), ("requiredRaw", required_fn)]
            .into_iter()
            .map(|(name, function)| Export {
                name: name.into(),
                function,
            })
            .collect(),
        c::Boundary::CheckedRustScalars,
        profile,
        program.records,
        program.enums,
        capabilities,
    )
    .unwrap();
    (unit, targets)
}

pub(super) fn data_url(source: &str) -> String {
    let mut url = "data:text/javascript,".to_owned();
    for byte in source.bytes() {
        write!(&mut url, "%{byte:02X}").unwrap();
    }
    url
}

#[test]
#[ignore = "requires the unchanged revised TodoMVC Charon input and generated Lean host table"]
fn revised_todo_result_leaf_targets() {
    let source: Json = serde_json::from_slice(&read("LLBC_REVISED_TODO")).unwrap();
    let bindings = read("LLBC_REVISED_TODO_HOSTS");

    // Test-only host imports. The generated module still decodes the original
    // typed host signatures before calling the unchanged leaf helpers.
    let host = data_url(
        r#"
        export function dom_local_storage() {
            trace.push(['storage']); return incoming();
        }
        export function dom_query(parent, selector) {
            trace.push(['query', parent, selector]); return incoming();
        }
    "#,
    );
    let generate = |document: &Json| {
        let (unit, targets) = close(lower(document, &bindings).unwrap());
        assert!(targets.wire_imports.is_empty() && targets.wire_fields.is_empty());
        assert_eq!(targets.imports.len(), 2);
        let imports = targets
            .imports
            .iter()
            .map(|target| {
                assert_eq!(target.specifier, "./dom-checked.mjs");
                assert!(matches!(
                    target.exported_name.as_str(),
                    "dom_local_storage" | "dom_query"
                ));
                backend_js::HostImport {
                    capability: target.capability,
                    specifier: &host,
                    exported_name: &target.exported_name,
                }
            })
            .collect::<Vec<_>>();
        let module = backend_js::lower_unit_with_host_imports(&unit, &imports).unwrap();
        (module, crate::declarations::emit(&unit).unwrap())
    };
    let (first, declarations) = generate(&source);
    let (repeat, repeat_declarations) = generate(&source);
    assert_eq!(first.source(), repeat.source());
    assert_eq!(declarations, repeat_declarations);

    let script = r#"
        import assert from 'node:assert/strict';
        globalThis.trace = [];
        const {storageRaw, requiredRaw} = await import(process.argv[1]);
        const selector = process.argv[2];
        const modes = [
            [storageRaw, ['storage'], 0],
            [requiredRaw, ['query', 0, selector], undefined],
        ];
        for (const [invoke, path, absent] of modes) {
            const trap = {name: 'Error', message: 'Rust panic'};
            for (const raw of [1, 372, 0xffffffff]) {
                globalThis.incoming = () => ({
                    get ok() { trace.push(['ok']); return raw; },
                });
                assert.equal(invoke(), raw);
                assert.deepEqual(trace.splice(0), [path, ['ok']]);
            }
            incoming = () => ({ok: 0});
            if (absent === undefined) assert.throws(invoke, trap);
            else assert.equal(invoke(), absent);
            assert.deepEqual(trace.splice(0), [path]);
            incoming = () => ({get err() {
                trace.push(['err']);
                return {get name() { trace.push(['name']); return 'SecurityError'; }};
            }});
            if (absent === undefined) assert.throws(invoke, trap);
            else assert.equal(invoke(), absent);
            assert.deepEqual(trace.splice(0), [path, ['err'], ['name']]);
            for (const malformed of [{ok: -1}, {ok: 2 ** 32}, {ok: 1, err: {}}, {err: {name: 1}}]) {
                incoming = () => malformed;
                assert.throws(invoke, {name: 'TypeError', message: 'Invalid Rust value'});
                assert.deepEqual(trace.splice(0), [path]);
            }
            const original = {message: 'original host exception'};
            incoming = () => {throw original;};
            assert.throws(invoke, error => error === original);
            assert.deepEqual(trace.splice(0), [path]);
            incoming = () => ({get ok() {trace.push(['ok']); throw original;}});
            assert.throws(invoke, error => error === original);
            assert.deepEqual(trace.splice(0), [path, ['ok']]);
        }
    "#;
    let output = Command::new("node")
        .args(["--input-type=module", "-e", script])
        .args([data_url(first.source()), SELECTOR.into()])
        .output()
        .unwrap();
    let stderr = String::from_utf8_lossy(&output.stderr);
    assert!(
        output.status.success(),
        "{}",
        stderr
            .lines()
            .take(24)
            .filter(|line| !line.contains("data:text/javascript,"))
            .collect::<Vec<_>>()
            .join("\n")
    );

    let mut forged_copy = source.clone();
    let steps = function_body(&mut forged_copy, &["js_dom", "local_storage"]);
    let branch = &mut steps
        .iter_mut()
        .find_map(|step| step["kind"].get_mut("Switch"))
        .unwrap()["branches"][0]["statements"]
        .as_array_mut()
        .unwrap();
    let copy_witness = branch
        .iter()
        .find_map(|step| step.pointer("/kind/Assign/1/Use/0/Copy/1").cloned())
        .unwrap();
    let payload = branch
        .iter_mut()
        .find_map(|step| step.pointer_mut("/kind/Assign/1/Aggregate/1/0"))
        .unwrap();
    *payload = json!({"Copy":[payload["Move"].clone(), copy_witness]});
    assert_eq!(
        lower(&forged_copy, &bindings).err().unwrap(),
        "Result construction requires an owned local Option record move",
    );

    let mut altered_cleanup = source.clone();
    let steps = function_body(&mut altered_cleanup, &["todomvc", "view", "found"]);
    let failure = steps
        .iter_mut()
        .find_map(|step| step.pointer_mut("/kind/Switch/branches/1/statements"))
        .unwrap()
        .as_array_mut()
        .unwrap();
    let unwind = failure
        .iter_mut()
        .find_map(|step| step.pointer_mut("/kind/Panic/on_unwind/statements"))
        .unwrap();
    unwind[1]["kind"] = json!({"StorageLive":1});
    assert_eq!(
        lower(&altered_cleanup, &bindings).err().unwrap(),
        "literal panic refuses observable or unclassified unwind effects",
    );

    let mut changed = source;
    let searcher = changed["translated"]["type_decls"].as_array_mut().unwrap().iter_mut().filter_map(|slot| slot.get_mut("Ok")).find(|decl| {
        crate::llbc::wire::path(decl["item_meta"]["name"].clone()).unwrap() == json!([{"Ident":["core",0]},{"Ident":["str",0]},{"Ident":["pattern",0]},{"Ident":["StrSearcher",0]}])
    }).unwrap();
    searcher["generics"]["regions"][0]["variance"] = json!("Invariant");
    assert_eq!(
        lower(&changed, &bindings).err().unwrap(),
        "alias or opaque nominal trait argument requires separate admission",
    );
}

#[test]
#[ignore = "requires revised TodoMVC LLBC and generated host witnesses"]
fn revised_todo_checked_receiver_leaves() {
    let source: l::Source = serde_json::from_slice(&read("LLBC_REVISED_TODO")).unwrap();
    let hosts =
        crate::llbc_host_capabilities::resolve(&source, &read("LLBC_REVISED_TODO_HOSTS")).unwrap();
    let callee = |name: &str| {
        let matches = source
            .translated
            .fun_decls
            .iter()
            .flatten()
            .filter(|decl| {
                decl.item_meta.name.last().and_then(l::PathPart::ident) == Some(name)
                    && decl.src.get("InherentImpl").is_some()
            })
            .map(|decl| decl.def_id)
            .collect::<Vec<_>>();
        assert_eq!(matches.len(), 1, "{name}");
        matches[0]
    };
    let ids = [callee("get_item"), callee("focus")];
    let lowered = lower_configured(
        &source,
        &[],
        source.translated.pointer_width().unwrap(),
        &hosts,
        true,
        None,
        PrivateDependencies {
            callees: &ids,
            hosts: &[],
        },
    )
    .unwrap();
    assert_eq!(lowered.functions.len(), 2);
    for (idx, expected) in ["dom_storage_get_item", "dom_focus"].iter().enumerate() {
        let leaf = &lowered.records.readonly_host_leaves[&ids[idx]];
        assert_eq!(
            leaf.result,
            crate::scalar_core::readonly_host_leaf::Output::CheckedResult
        );
        assert!(matches!(lowered.functions[idx].result, Type::Result(_)));
        assert!(
            lowered
                .targets
                .imports
                .iter()
                .any(|import| import.exported_name == *expected)
        );
    }
    // A typed test caller observes both Result lanes and the nested Option.
    // No checked Result or receiver reference becomes a public JS argument.
    let profile = source.translated.pointer_width().unwrap();
    let (mut program, capabilities, targets) = lowered.into_artifacts();
    let mut exports = vec![];
    for (index, name) in ["lookup", "action"].into_iter().enumerate() {
        let method = &program.functions[index];
        let Type::RecordRef {
            record,
            access: c::RecordAccess::ReadOnly,
        } = method.parameters[0]
        else {
            panic!()
        };
        let Type::Result(layout) = method.result else {
            panic!()
        };
        let mut instructions = vec![
            inst(
                0,
                Operation::Literal(Value::UInt {
                    ty: c::UInt::U32,
                    value: 37,
                }),
            ),
            inst(
                1,
                Operation::Record {
                    record,
                    fields: vec![ValueId(0)],
                },
            ),
            inst(
                2,
                Operation::RecordAllocate {
                    value: ValueId(1),
                    access: c::RecordAccess::ReadOnly,
                },
            ),
        ];
        let mut arguments = vec![ValueId(2)];
        if index == 0 {
            arguments.push(ValueId(3));
            instructions.push(inst(3, Operation::Literal(Value::Str(SELECTOR.into()))));
        }
        instructions.push(inst(
            4,
            Operation::Call {
                function: c::FunctionId(index),
                arguments,
            },
        ));
        let outcome = |parameters, value| Block {
            parameters,
            instructions: vec![inst(
                8 + value as usize,
                Operation::Literal(Value::UInt {
                    ty: c::UInt::U32,
                    value,
                }),
            )],
            terminator: Terminator::Return(ValueId(8 + value as usize)),
        };
        let ok = vec![(ValueId(5), layout.payload(c::ResultArm::Ok))];
        let err = vec![(ValueId(6), layout.payload(c::ResultArm::Err))];
        let mut blocks = vec![
            Block {
                parameters: vec![],
                instructions,
                terminator: Terminator::MatchResult {
                    result: ValueId(4),
                    ok: edge(1),
                    err: edge(2),
                },
            },
            if index == 0 {
                Block {
                    parameters: ok,
                    instructions: vec![],
                    terminator: Terminator::MatchOptionalRecord {
                        option: ValueId(5),
                        some: edge(3),
                        none: edge(4),
                    },
                }
            } else {
                outcome(ok, 1)
            },
            outcome(err, 0),
        ];
        if index == 0 {
            blocks.extend([
                outcome(vec![(ValueId(7), Type::String)], 2),
                outcome(vec![], 1),
            ]);
        }
        exports.push(Export {
            name: name.into(),
            function: c::FunctionId(program.functions.len()),
        });
        program.functions.push(Function {
            parameters: vec![],
            result: COUNT,
            blocks,
        });
    }
    let unit = c::CompilationUnit::validate_with_hosts(
        program.functions,
        exports,
        c::Boundary::CheckedRustScalars,
        profile,
        program.records,
        program.enums,
        capabilities,
    )
    .unwrap();
    let host = data_url(
        r#"
        export function dom_storage_get_item(...args) {return incoming(args)}
        export function dom_focus(...args) {return incoming(args)}
    "#,
    );
    let imports = targets
        .imports
        .iter()
        .map(|target| backend_js::HostImport {
            capability: target.capability,
            specifier: &host,
            exported_name: &target.exported_name,
        })
        .collect::<Vec<_>>();
    let generate = || backend_js::lower_unit_with_host_imports(&unit, &imports).unwrap();
    let first = generate();
    assert_eq!(first.source(), generate().source());
    let script = r#"
        import assert from 'node:assert/strict';
        const {lookup, action} = await import(process.argv[1]);
        for (const [invoke, args, payload] of [[lookup, [37,process.argv[2]], null], [action,[37],undefined]]) {
            const calls = [];
            let value = {ok:payload};
            globalThis.incoming = a => { calls.push(a); return value; };
            assert.equal(invoke(),1);
            value = {err:{name:'InvalidStateError'}};
            assert.equal(invoke(),0);
            assert.deepEqual(calls,[args,args]);
            for (value of [{ok:1},{err:{name:1}},{ok:payload,err:{name:'bad'}}]) assert.throws(invoke);
            const original = {};
            incoming = () => {throw original};
            assert.throws(invoke, e=>e===original);
        }
        for (const value of ['', '💡', 'a\0b']) {
            incoming = () => ({ok:{value}});
            assert.equal(lookup(), 2);
        }
        for (const value of [false, 0, '\ud800']) {
            incoming = () => ({ok:{value}});
            assert.throws(lookup);
        }
        const original = {};
        incoming = () => ({ok:{get value() {throw original}}});
        assert.throws(lookup,e=>e===original);
    "#;
    let output = Command::new("node")
        .args(["--input-type=module", "-e", script])
        .args([data_url(first.source()), SELECTOR.into()])
        .output()
        .unwrap();
    assert!(
        output.status.success(),
        "{}",
        String::from_utf8_lossy(&output.stderr)
            .lines()
            .filter(|line| !line.contains("data:text/javascript,"))
            .take(18)
            .collect::<Vec<_>>()
            .join("\n")
    );

    let records = source_records(&source, profile, &hosts, true).unwrap();
    let original = source
        .translated
        .fun_decls
        .iter()
        .flatten()
        .find(|d| d.def_id == ids[0])
        .unwrap();
    let mut document: Json = serde_json::from_slice(&read("LLBC_REVISED_TODO")).unwrap();
    let method = document["translated"]["fun_decls"]
        .as_array_mut()
        .unwrap()
        .iter_mut()
        .filter_map(|slot| slot.get_mut("Ok"))
        .find(|d| d["def_id"] == ids[0])
        .unwrap();
    let check = |changed: Json| {
        let decl = serde_json::from_value(changed).unwrap();
        crate::scalar_core::readonly_host_leaf::check(&source, &decl, &records).unwrap_err()
    };
    let mut changed = method.clone();
    changed["signature"]["inputs"][1]["Untagged"]["Ref"][0] = json!({"Var":{"Free":0}});
    assert!(check(changed).contains("optional String lookup"));
    let mut changed = method.clone();
    let steps = &mut changed["body"]["Structured"]["body"]["statements"];
    steps[5]["kind"]["Call"]["call"]["args"]
        .as_array_mut()
        .unwrap()
        .swap(0, 1);
    assert_eq!(check(changed), "readonly leaf place identity/type mismatch");
    let mut changed = method.clone();
    changed["body"]["Structured"]["body"]["statements"][5]["kind"]["Call"]["dest"]["ty"] =
        original.signature["inputs"][1].clone();
    assert!(check(changed).contains("exact host Result type"));
}
