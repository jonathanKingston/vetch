use super::*;
use crate::scalar_core::{self, optional_drops, owned_text};
use c::{FunctionId, HostCapabilityId, Type, Value as CoreValue, ValueId};

const MATCH_TEXT: &str = ".e\u{301}\0🦀";
const TARGET_TEXT: &str = "li[data-id]";
const EVENT: c::RecordId = c::RecordId(0);
const ELEMENT: c::RecordId = c::RecordId(1);
const BINDINGS: &[u8] = br#"{
    "imports":{"dom_closest":["./fixture-host.mjs","dom_closest"],"dom_get_id":["./fixture-host.mjs","dom_get_id"]},
    "host_signatures":{"dom_closest":[["u32","text"],"u32"],"dom_get_id":[["u32"],"u32"]}
}"#;
const SCENARIOS: [(u32, u32, u32, Option<&str>); 6] = [
    (0, 0, 17, None),
    (1, 5, 0, None),
    (u32::MAX, 77, u32::MAX, None),
    (7, u32::MAX, 1, None),
    (3, 0, 0, Some("dom_closest")),
    (9, 4, 0, Some("dom_get_id")),
];

fn records<'a>(source: &'a l::Source, bytes: &[u8], bindings: &[u8]) -> RecordContext<'a> {
    let lib_source = serde_json::from_slice(bytes).unwrap();
    let resolved = llbc_host_capabilities::resolve(&lib_source, bindings).unwrap();
    let option = l::option_schema::identify(source).unwrap();
    let mut ctx = RecordContext {
        option_declaration: source
            .translated
            .type_decls
            .iter()
            .flatten()
            .find(|decl| Some(decl.def_id) == option),
        option_drops: optional_drops::Intrinsics::identify(source, option).unwrap(),
        owned_text: owned_text::Intrinsics::identify(source).unwrap(),
        host_regions: resolved
            .into_iter()
            .map(|cap| (cap.declaration, cap.readonly_regions))
            .collect(),
        promoted_globals: source
            .translated
            .global_decls
            .iter()
            .flatten()
            .map(|global| (global.def_id, global))
            .collect(),
        shared_profile: Some(source.translated.pointer_width().unwrap()),
        ..RecordContext::default()
    };
    let methods = ["closest", "id"];
    let capabilities = [
        (named(source, "dom_closest").def_id, vec![WORD, Type::Str]),
        (named(source, "dom_get_id").def_id, vec![WORD]),
    ];
    for (index, (method, (host, params))) in methods.into_iter().zip(capabilities).enumerate() {
        let decl = named(source, method);
        let leaf = check(source, decl, &ctx).unwrap();
        assert_eq!(leaf.host, host);
        ctx.ids
            .insert(leaf.receiver, if index == 0 { EVENT } else { ELEMENT });
        ctx.host_signatures.insert(
            host,
            host_calls::HostSignature {
                capability: HostCapabilityId(index),
                parameters: params,
                result: WORD,
            },
        );
        ctx.readonly_host_leaves.insert(decl.def_id, leaf);
    }
    ctx.layouts = (0..2)
        .map(|_| c::RecordLayout {
            fields: vec![c::RecordField {
                name: "raw".into(),
                ty: WORD,
            }],
        })
        .collect();
    ctx
}

fn shell(id: FunctionId, result: Type, selector: Option<&str>) -> c::Function {
    use c::Operation::*;
    let v = ValueId;
    let mut effects = vec![
        Record {
            record: EVENT,
            fields: vec![v(0)],
        },
        RecordAllocate {
            value: v(1),
            access: c::RecordAccess::ReadOnly,
        },
    ];
    let mut args = vec![v(2)];
    if let Some(selector) = selector {
        effects.push(Literal(CoreValue::Str(selector.into())));
        args.push(v(3));
    }
    effects.push(Call {
        function: id,
        arguments: args,
    });
    let returned = effects.len();
    let instruction = |(i, operation)| c::Instruction {
        result: v(i + 1),
        operation,
    };
    let mut entry = c::Block {
        parameters: vec![(v(0), WORD)],
        instructions: effects.into_iter().enumerate().map(instruction).collect(),
        terminator: c::Terminator::Return(v(returned)),
    };
    let (result, blocks) =
        if result == Type::Option(core_ir::OptionPayload::UInt(core_ir::UInt::U32)) {
            let edge = |index| c::Edge {
                target: c::BlockId(index),
                arguments: vec![],
            };
            entry.terminator = c::Terminator::MatchOptionalRecord {
                option: v(returned),
                some: edge(1),
                none: edge(2),
            };
            (
                WORD,
                vec![
                    entry,
                    c::Block {
                        parameters: vec![(v(returned + 1), WORD)],
                        instructions: vec![],
                        terminator: c::Terminator::Return(v(returned + 1)),
                    },
                    c::Block {
                        parameters: vec![],
                        instructions: vec![instruction((returned + 1, Literal(word(0))))],
                        terminator: c::Terminator::Return(v(returned + 2)),
                    },
                ],
            )
        } else {
            (result, vec![entry])
        };
    c::Function {
        parameters: vec![WORD],
        result,
        blocks,
    }
}

fn build(source: &l::Source, mut ctx: RecordContext<'_>) -> c::CompilationUnit {
    let declarations = ["target_id", "matches", "closest", "id", "optional_element"]
        .map(|name| named(source, name));
    for declaration in &declarations[..2] {
        let plan =
            crate::llbc_storage_plan::check_optional_observer_for_test(source, declaration, &ctx)
                .unwrap();
        ctx.storage_plans.insert(declaration.def_id, plan);
    }
    let calls = declarations
        .iter()
        .enumerate()
        .map(|(i, d)| {
            let sig: l::Signature = serde_json::from_value(d.signature.clone()).unwrap();
            (
                d.def_id,
                CallSignature {
                    function: FunctionId(i),
                    parameters: sig
                        .inputs
                        .iter()
                        .map(|ty| ctx.ty(ty.get()).unwrap())
                        .collect(),
                    result: ctx.ty(sig.output.get()).unwrap(),
                },
            )
        })
        .collect::<BTreeMap<_, _>>();
    let presence = declarations[1].def_id;
    ctx.storage_plans.get_mut(&presence).unwrap().readonly_frame = false;
    assert_eq!(
        scalar_core::lower_raw(declarations[1], &calls, &ctx)
            .err()
            .as_deref(),
        Some("Some arm requires an immediate move of its nominal record payload")
    );
    ctx.storage_plans.get_mut(&presence).unwrap().readonly_frame = true;
    let mut functions = declarations
        .iter()
        .map(|d| {
            if let Some(leaf) = ctx.readonly_host_leaves.get(&d.def_id) {
                lower(leaf, &calls[&d.def_id], &ctx, &calls).unwrap()
            } else {
                scalar_core::lower_raw(d, &calls, &ctx)
                    .unwrap_or_else(|reason| panic!("{}: {reason}", d.def_id))
            }
        })
        .collect::<Vec<_>>();
    let mut exports = Vec::new();
    for (id, name, selector) in [
        (0, "find_target", None),
        (1, "find_match", Some(MATCH_TEXT)),
    ] {
        exports.push(c::Export {
            name: name.into(),
            function: FunctionId(functions.len()),
        });
        functions.push(shell(FunctionId(id), functions[id].result, selector));
    }
    c::CompilationUnit::validate_with_hosts(
        functions,
        exports,
        c::Boundary::CheckedRustScalars,
        source.translated.pointer_width().unwrap(),
        ctx.layouts,
        vec![],
        vec![
            c::HostCapability {
                name: "dom_closest".into(),
                parameters: vec![WORD, Type::Str],
                result: WORD,
            },
            c::HostCapability {
                name: "dom_get_id".into(),
                parameters: vec![WORD],
                result: WORD,
            },
        ],
    )
    .unwrap()
}

struct SelectedHost<'a> {
    node: u32,
    logical_id: u32,
    fail: Option<&'a str>,
    seen: Vec<(String, Vec<CoreValue>)>,
}

impl c::Host for SelectedHost<'_> {
    fn call(
        &mut self,
        host: &c::HostCapability,
        args: &[CoreValue],
    ) -> std::result::Result<CoreValue, c::HostFailure> {
        self.seen.push((host.name.clone(), args.to_vec()));
        if self.fail == Some(host.name.as_str()) {
            return Err(c::HostFailure {
                message: "original".into(),
            });
        }
        Ok(word(if host.name == "dom_closest" {
            self.node
        } else {
            self.logical_id
        }))
    }
}

fn run(unit: &c::CompilationUnit) {
    for (raw, node, logical_id, fail) in SCENARIOS {
        for (export, selector) in unit.exports().iter().zip([TARGET_TEXT, MATCH_TEXT]) {
            let target = selector == TARGET_TEXT;
            let mut host = SelectedHost {
                node,
                logical_id,
                fail,
                seen: vec![],
            };
            let result = unit.execute_with_host(
                export.function,
                &[word(raw)],
                200,
                &mut unit.record_storage(),
                &mut host,
            );
            if fail == Some("dom_closest") || (target && node != 0 && fail == Some("dom_get_id")) {
                let capability = HostCapabilityId(usize::from(fail == Some("dom_get_id")));
                assert_eq!(
                    result,
                    Err(c::ExecutionError::HostFailure {
                        capability,
                        error: c::HostFailure {
                            message: "original".into()
                        }
                    })
                );
            } else if target {
                assert_eq!(result, Ok(word(if node == 0 { 0 } else { logical_id })));
            } else {
                assert_eq!(result, Ok(CoreValue::Bool(node != 0)));
            }
            let mut expected = vec![(
                "dom_closest".into(),
                vec![word(raw), CoreValue::Str(selector.into())],
            )];
            if target && node != 0 && fail != Some("dom_closest") {
                expected.push(("dom_get_id".into(), vec![word(node)]));
            }
            assert_eq!(expected, host.seen);
        }
    }
    let imports = [
        backend_js::HostImport {
            capability: HostCapabilityId(0),
            specifier: "data:text/javascript,export const dom_closest=(...args)=>globalThis.callClosest('dom_closest',args)",
            exported_name: "dom_closest",
        },
        backend_js::HostImport {
            capability: HostCapabilityId(1),
            specifier: "data:text/javascript,export const dom_get_id=(...args)=>globalThis.callClosest('dom_get_id',args)",
            exported_name: "dom_get_id",
        },
    ];
    let output = backend_js::lower_unit_with_host_imports(unit, &imports).unwrap();
    let script = r#"
        import assert from 'node:assert/strict';
        let source='';
        for await (const chunk of process.stdin) source+=chunk;
        const app=await import('data:text/javascript,'+encodeURIComponent(source));
        const exact=Object.freeze({});
        for (const [raw,node,id,fail] of JSON.parse(process.argv[1])) {
            for (const [name,selector] of [['find_target','li[data-id]'],['find_match','.e\u0301\0🦀']]) {
                const seen=[];
                globalThis.callClosest=(op,args)=>{
                    seen.push([op,args]);
                    if(op===fail) throw exact;
                    return op==='dom_closest'?node:id;
                };
                const isTarget=name==='find_target';
                if (fail==='dom_closest' || isTarget && node!==0 && fail==='dom_get_id') {
                    assert.throws(()=>app[name](raw),e=>e===exact);
                } else if (isTarget) {
                    assert.equal(app[name](raw),node===0 ? 0 : id);
                } else assert.equal(app[name](raw),node!==0);
                const expected=[['dom_closest',[raw,selector]]];
                if (isTarget && node!==0 && fail!=='dom_closest') expected.push(['dom_get_id',[node]]);
                assert.deepEqual(seen,expected);
            }
        }
    "#;
    let mut node = Command::new("node")
        .args([
            "--input-type=module",
            "-e",
            script,
            &serde_json::to_string(&SCENARIOS).unwrap(),
        ])
        .stdin(Stdio::piped())
        .stderr(Stdio::piped())
        .spawn()
        .unwrap();
    node.stdin
        .take()
        .unwrap()
        .write_all(output.source().as_bytes())
        .unwrap();
    let result = node.wait_with_output().unwrap();
    assert!(
        result.status.success(),
        "{}",
        String::from_utf8_lossy(&result.stderr)
    );
}

fn observe(path: &Path, bindings: &[u8]) {
    let bytes = fs::read(path).unwrap();
    let source = serde_json::from_slice(&bytes).unwrap();
    run(&build(&source, records(&source, &bytes, bindings)));
    refusals(&source, &bytes, bindings);
}

#[test]
#[ignore = "requires unchanged TodoMVC and fresh native/Wasm optional observers"]
fn actual_and_fresh_event_closest_observers() {
    let retained = std::env::var_os("LLBC_READONLY_LEAF_ACTUAL").unwrap();
    let bindings = fs::read(std::env::var_os("LLBC_READONLY_LEAF_BINDINGS").unwrap()).unwrap();
    observe(Path::new(&retained), &bindings);
    let fresh = std::env::var_os("LLBC_CLOSEST_FIXTURE").unwrap();
    for profile in ["host", "wasm32"] {
        observe(&Path::new(&fresh).join(format!("{profile}.llbc")), BINDINGS);
    }
}

fn raw_definition(doc: &mut Value, id: l::Id) -> &mut Value {
    doc["translated"]["fun_decls"]
        .as_array_mut()
        .unwrap()
        .iter_mut()
        .filter_map(|slot| slot.get_mut("Ok"))
        .find(|decl| decl["def_id"] == id)
        .unwrap()
}

fn refusals(source: &l::Source, bytes: &[u8], bindings: &[u8]) {
    let raw: Value = serde_json::from_slice(bytes).unwrap();
    let matches = named(source, "matches").def_id;
    let closest = named(source, "closest").def_id;
    let id = named(source, "id").def_id;
    let ctx = records(source, bytes, bindings);
    for changed in [
        "fallback",
        "extra option use",
        "premature lifetime",
        "false Some",
        "wrong producer",
        "actual payload use",
    ] {
        let mut forged = raw.clone();
        let definition = raw_definition(&mut forged, matches);
        let rows = statements(definition);
        let dispatch = rows
            .iter()
            .position(|stmt| stmt["kind"].get("Switch").is_some())
            .unwrap();
        let producer = rows
            .iter()
            .position(|stmt| stmt["kind"].get("Call").is_some())
            .unwrap();
        let option = rows[dispatch]["kind"]["Switch"]["data"]["scrutinee"]["Discriminant"].clone();
        let switch = &mut rows[dispatch]["kind"]["Switch"];
        match changed {
            "fallback" => switch["data"]["fallback"] = json!(0),
            "extra option use" => rows.insert(
                dispatch,
                json!({"id":99_999, "kind":{"Borrowck":{"FakeRead":option}}}),
            ),
            "premature lifetime" => {
                switch["branches"][1]["statements"]
                    .as_array_mut()
                    .unwrap()
                    .remove(1);
            }
            "false Some" => {
                switch["branches"][1]["statements"][0]["kind"]["Assign"][1]["Use"][0]["Const"]["Untagged"]
                    ["kind"]["Bool"] = json!(false)
            }
            "wrong producer" => {
                rows[producer]["kind"]["Call"]["call"]["func"]["Regular"]["kind"]["Fun"] = json!(id)
            }
            "actual payload use" => switch["branches"][1]["statements"]
                .as_array_mut()
                .unwrap()
                .insert(
                    0,
                    json!({"id":99_999,"kind":{"Borrowck":{"FakeRead":option}}}),
                ),
            _ => unreachable!(),
        }
        let altered: l::Source = serde_json::from_value(forged).unwrap();
        let declaration = named(&altered, "matches");
        let l::Body::Structured(body) = serde_json::from_value(declaration.body.clone()).unwrap()
        else {
            unreachable!()
        };
        let proof = scalar_core::optional_records::observer::check(&body, &declaration.body, &ctx);
        assert!(
            matches!(proof, Ok(None) | Err(_)),
            "accepted altered optional observation: {changed}"
        );
    }
    for changed in ["wrong host", "wrong selector region", "mutable reborrow"] {
        let mut altered = raw.clone();
        let definition = raw_definition(&mut altered, closest);
        let rows = statements(definition);
        let host = rows
            .iter()
            .position(|stmt| stmt["kind"].get("Call").is_some())
            .unwrap();
        match changed {
            "wrong host" => {
                rows[host]["kind"]["Call"]["call"]["func"]["Regular"]["kind"]["Fun"] = json!(id)
            }
            "wrong selector region" => {
                rows[host]["kind"]["Call"]["call"]["func"]["Regular"]["generics"]["regions"][0] =
                    json!({"Body":99_999})
            }
            "mutable reborrow" => rows[host - 1]["kind"]["Assign"][1]["Ref"]["kind"] = json!("Mut"),
            _ => unreachable!(),
        }
        let altered: l::Source = serde_json::from_value(altered).unwrap();
        assert!(
            check(&altered, named(&altered, "closest"), &ctx).is_err(),
            "accepted altered leaf: {changed}"
        );
    }
}
