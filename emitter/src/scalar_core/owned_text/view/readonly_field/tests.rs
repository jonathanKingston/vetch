use super::*;
use crate::scalar_core::{CallSignature, c, owned_text, readonly_host_leaf};
use llbc_emit_js::llbc_host_capabilities;
use serde_json::json;
use std::{collections::BTreeMap, fs, path::Path};

const HOSTS: [(&str, &str, &[&str]); 5] = [
    ("set_attribute", "dom_attribute", &["u32", "text", "text"]),
    ("set_checked", "dom_set_checked", &["u32", "bool"]),
    ("set_text", "dom_text", &["u32", "text"]),
    ("set_value", "dom_set_value", &["u32", "text"]),
    ("focus", "dom_focus", &["u32"]),
];
const WORD: c::Type = c::Type::UInt(c::UInt::U32);
const ELEMENT: c::RecordId = c::RecordId(0);
const ROW: c::RecordId = c::RecordId(1);
const TITLE: &str = "\0 e\u{301} 🚀 \n";

fn named<'a>(source: &'a l::Source, name: &str) -> &'a l::Declaration {
    source
        .translated
        .fun_decls
        .iter()
        .flatten()
        .find(|d| d.item_meta.name.last().and_then(l::PathPart::ident) == Some(name))
        .unwrap()
}

fn layout_setup<'a>(
    bytes: &[u8],
    source: &'a l::Source,
    authorized: Option<&[u8]>,
) -> (RecordContext<'a>, Vec<c::HostCapability>, StableOwner) {
    let decl = named(source, "update_row");
    let element = decl.signature["inputs"][0]["Untagged"]["Ref"][1]["Untagged"]["Adt"]["id"]
        .as_u64()
        .unwrap() as l::Id;
    let row = decl.signature["inputs"][1]["Untagged"]["Ref"][1]["Untagged"]["Adt"]["id"]
        .as_u64()
        .unwrap() as l::Id;
    let mut ctx = RecordContext {
        shared_profile: Some(source.translated.pointer_width().unwrap()),
        promoted_globals: source
            .translated
            .global_decls
            .iter()
            .flatten()
            .map(|g| (g.def_id, g))
            .collect(),
        owned_text: owned_text::Intrinsics::identify(source).unwrap(),
        ids: BTreeMap::from([(element, ELEMENT), (row, ROW)]),
        ..RecordContext::default()
    };
    ctx.layouts = [element, row]
        .into_iter()
        .map(|id| {
            let declaration = source
                .translated
                .type_decls
                .iter()
                .flatten()
                .find(|d| d.def_id == id)
                .unwrap();
            c::RecordLayout {
                fields: declaration.kind["Struct"]
                    .as_array()
                    .unwrap()
                    .iter()
                    .map(|field| {
                        let ty: l::Untagged<l::Type> =
                            serde_json::from_value(field["ty"].clone()).unwrap();
                        c::RecordField {
                            name: field["name"].as_str().unwrap().into(),
                            ty: ctx.ty(ty.get()).unwrap(),
                        }
                    })
                    .collect(),
            }
        })
        .collect();
    let capability_source = serde_json::from_slice(bytes).unwrap();
    let bindings = json!({
        "imports": HOSTS.into_iter().map(|(_, symbol, _)| (symbol, json!(["./test-host.mjs",symbol]))).collect::<BTreeMap<_,_>>(),
        "host_signatures": HOSTS.into_iter().map(|(_, symbol, types)| (symbol,json!([types,"unit"]))).collect::<BTreeMap<_,_>>()
    });
    let fixture_bindings = serde_json::to_vec(&bindings).unwrap();
    let capabilities = llbc_host_capabilities::resolve(
        &capability_source,
        authorized.unwrap_or(&fixture_bindings),
    )
    .unwrap();
    let mut hosts = Vec::new();
    for cap in capabilities
        .into_iter()
        .filter(|cap| HOSTS.iter().any(|(_, name, _)| *name == cap.symbol))
    {
        let params: Vec<_> = cap
            .parameters
            .iter()
            .map(|param| match param.contract.as_str() {
                "u32" => WORD,
                "text" => c::Type::Str,
                "bool" => c::Type::Bool,
                contract => panic!("unexpected scoped fixture host contract {contract}"),
            })
            .collect();
        ctx.host_regions
            .insert(cap.declaration, cap.readonly_regions);
        ctx.host_signatures.insert(
            cap.declaration,
            host_calls::HostSignature {
                capability: c::HostCapabilityId(hosts.len()),
                parameters: params.clone(),
                result: c::Type::Unit,
            },
        );
        hosts.push(c::HostCapability {
            name: cap.symbol,
            parameters: params,
            result: c::Type::Unit,
        });
    }
    for (name, _, _) in HOSTS {
        let declaration = named(source, name);
        ctx.readonly_host_leaves.insert(
            declaration.def_id,
            readonly_host_leaf::check(source, declaration, &ctx).unwrap(),
        );
    }
    (
        ctx,
        hosts,
        StableOwner {
            parameter: 2,
            record: row,
            field: 2,
        },
    )
}

fn replay(path: &Path, exact: bool) {
    let bytes = fs::read(path).unwrap();
    let source: l::Source = serde_json::from_slice(&bytes).unwrap();
    let decl = named(&source, "update_row");
    let child = named(&source, "child");
    let authorized =
        exact.then(|| fs::read(std::env::var_os("LLBC_TITLE_BINDINGS").unwrap()).unwrap());
    let (mut ctx, hosts, owner) = layout_setup(&bytes, &source, authorized.as_deref());
    let independent = BTreeSet::from([child.def_id]);
    let contract = Contract::certify(&source, decl, &ctx, owner, independent.clone()).unwrap();
    assert_eq!(contract.aliases.len(), 3);
    if exact {
        assert_eq!((contract.receiver, contract.carrier), (17, 16));
        assert_eq!(contract.aliases, BTreeSet::from([29, 36, 44]));
    }
    assert!(
        Contract::certify(&source, decl, &ctx, owner, BTreeSet::new())
            .err()
            .expect("expected original-source refusal")
            .contains("unapproved call")
    );
    assert!(
        Contract::certify(
            &source,
            decl,
            &ctx,
            StableOwner { field: 1, ..owner },
            independent
        )
        .is_err()
    );
    let l::Body::Structured(body) = serde_json::from_value(decl.body.clone()).unwrap() else {
        unreachable!()
    };
    let original = &decl.body["Structured"]["body"]["statements"];
    let call_destinations = original
        .as_array()
        .unwrap()
        .iter()
        .filter_map(|row| {
            let call = &row["kind"]["Call"];
            (call["call"]["func"]["Regular"]["kind"]["Fun"].as_u64() == Some(child.def_id as u64))
                .then(|| call["dest"]["kind"]["Local"].as_u64().unwrap() as l::Id)
        })
        .collect();
    let element = *ctx.ids.iter().find(|(_, id)| **id == ELEMENT).unwrap().0;
    let shape = |region, record| Shape::Reference {
        region: RegionIdentity::Free(region),
        record,
        access: Access::Shared,
    };
    let mut plan = FunctionPlan::traversal_test(decl.def_id, owner.record, owner.record);
    plan.parameters = vec![shape(0, element), shape(1, owner.record), Shape::Bool];
    plan.result = Shape::Unit;
    plan.storage_locals = call_destinations;
    assert!(Plan::build(&body, &decl.body, &ctx, &Default::default()).is_err());
    assert!(
        contract
            .check_plan(&decl.body.clone(), Some(&plan))
            .is_err()
    );
    assert!(contract.check_plan(&decl.body, None).is_err());
    ctx.storage_plans.insert(decl.def_id, plan);
    ctx.readonly_field_text.insert(decl.def_id, contract);
    let calls = [child]
        .into_iter()
        .chain(HOSTS.map(|(name, _, _)| named(&source, name)))
        .enumerate()
        .map(|(i, d)| {
            let sig: l::Signature = serde_json::from_value(d.signature.clone()).unwrap();
            (
                d.def_id,
                CallSignature {
                    function: c::FunctionId(i + 1),
                    parameters: sig
                        .inputs
                        .iter()
                        .map(|p| ctx.ty(p.get()).unwrap())
                        .collect(),
                    result: ctx.ty(sig.output.get()).unwrap(),
                },
            )
        })
        .collect();
    let lowered = crate::scalar_core::lower_raw(decl, &calls, &ctx).unwrap();
    let original = &ctx.readonly_field_text[&decl.def_id];
    check_refusals(
        &bytes,
        authorized.as_deref(),
        original.receiver,
        *original.aliases.first().unwrap(),
        original.carrier,
    );
    validate_effects(&source, lowered, ctx, calls, hosts, child.def_id);
}

#[test]
#[ignore = "requires the retained TodoMVC LLBC extraction"]
fn original_readonly_title_scope() {
    replay(
        Path::new(&std::env::var_os("LLBC_TITLE_ACTUAL").unwrap()),
        true,
    );
}

#[test]
#[ignore = "requires fresh pinned native/Wasm field-view LLBC"]
fn fresh_readonly_title_scope() {
    let fresh = std::env::var_os("LLBC_TITLE_FIXTURE").unwrap();
    for target in ["host.llbc", "wasm32.llbc"] {
        replay(&Path::new(&fresh).join(target), false);
    }
}

use std::{
    io::Write,
    process::{Command, Stdio},
};

fn word(value: u32) -> c::Value {
    c::Value::UInt {
        ty: c::UInt::U32,
        value: value.into(),
    }
}

fn arguments(parameters: &[c::Type]) -> Vec<(c::ValueId, c::Type)> {
    parameters
        .iter()
        .copied()
        .enumerate()
        .map(|(i, ty)| (c::ValueId(i), ty))
        .collect()
}

fn instruction(result: usize, operation: c::Operation) -> c::Instruction {
    c::Instruction {
        result: c::ValueId(result),
        operation,
    }
}

/// The test-only child uses the checked private signature and a mock DOM
/// lookup. The original caller and all five host leaves are actually lowered.
fn lookup(signature: &CallSignature, mock: c::HostCapabilityId) -> c::Function {
    use c::{Operation::*, ValueId as V};
    c::Function {
        parameters: signature.parameters.clone(),
        result: c::Type::Record(ELEMENT),
        blocks: vec![c::Block {
            parameters: arguments(&signature.parameters),
            instructions: vec![
                instruction(
                    2,
                    RecordRead {
                        record: V(0),
                        field: 0,
                    },
                ),
                instruction(
                    3,
                    HostCall {
                        capability: mock,
                        arguments: vec![V(2), V(1)],
                    },
                ),
                instruction(
                    4,
                    Record {
                        record: ELEMENT,
                        fields: vec![V(3)],
                    },
                ),
            ],
            terminator: c::Terminator::Return(V(4)),
        }],
    }
}

fn entry(title: &str) -> c::Function {
    use c::{Operation::*, ValueId as V};
    let parameters = vec![c::Type::Bool, c::Type::Bool];
    c::Function {
        parameters: parameters.clone(),
        result: c::Type::Unit,
        blocks: vec![c::Block {
            parameters: arguments(&parameters),
            instructions: vec![
                instruction(2, Literal(word(17))),
                instruction(
                    3,
                    Record {
                        record: ELEMENT,
                        fields: vec![V(2)],
                    },
                ),
                instruction(
                    4,
                    RecordAllocate {
                        value: V(3),
                        access: c::RecordAccess::ReadOnly,
                    },
                ),
                instruction(5, Literal(c::Value::Str(title.into()))),
                instruction(6, StringFromStr(V(5))),
                instruction(
                    7,
                    Record {
                        record: ROW,
                        fields: vec![V(2), V(0), V(6)],
                    },
                ),
                instruction(
                    8,
                    RecordAllocate {
                        value: V(7),
                        access: c::RecordAccess::ReadOnly,
                    },
                ),
                instruction(
                    9,
                    Call {
                        function: c::FunctionId(0),
                        arguments: vec![V(4), V(8), V(1)],
                    },
                ),
            ],
            terminator: c::Terminator::Return(V(9)),
        }],
    }
}

type Trace = Vec<(String, Vec<c::Value>)>;

fn trace(done: bool, editing: bool, title: &str) -> Trace {
    let val = |text: &str| c::Value::Str(text.into());
    let name = |name: &str| name.to_owned();
    let handle = || word(17);
    let class = match (editing, done) {
        (true, true) => "completed editing",
        (true, false) => "editing",
        (false, true) => "completed",
        _ => "",
    };
    let mut actions = vec![
        (
            name("dom_attribute"),
            vec![handle(), val("class"), val(class)],
        ),
        (name("test_child"), vec![handle(), val(".toggle")]),
        (
            name("dom_set_checked"),
            vec![handle(), c::Value::Bool(done)],
        ),
        (
            name("dom_attribute"),
            vec![handle(), val("aria-label"), val(title)],
        ),
        (name("test_child"), vec![handle(), val("label")]),
        (name("dom_text"), vec![handle(), val(title)]),
    ];
    if editing {
        actions.extend([
            (name("test_child"), vec![handle(), val(".edit")]),
            (name("dom_set_value"), vec![handle(), val(title)]),
            (name("dom_focus"), vec![handle()]),
        ]);
    }
    actions
}

fn validate_effects(
    source: &l::Source,
    lowered: c::Function,
    ctx: RecordContext<'_>,
    calls: BTreeMap<l::Id, CallSignature>,
    mut hosts: Vec<c::HostCapability>,
    child: l::Id,
) {
    let lookup_id = c::HostCapabilityId(hosts.len());
    hosts.push(c::HostCapability {
        name: "test_child".into(),
        parameters: vec![WORD, c::Type::Str],
        result: WORD,
    });
    let mut functions = vec![lowered, lookup(&calls[&child], lookup_id)];
    for (leaf, _, _) in HOSTS {
        let id = named(source, leaf).def_id;
        assert_eq!(functions.len(), calls[&id].function.0);
        functions.push(
            readonly_host_leaf::lower(&ctx.readonly_host_leaves[&id], &calls[&id], &ctx, &calls)
                .unwrap(),
        );
    }
    let mut exports = Vec::new();
    for (name, title) in [("run", ""), ("run_unicode", TITLE)] {
        exports.push(c::Export {
            name: name.into(),
            function: c::FunctionId(functions.len()),
        });
        functions.push(entry(title));
    }
    let unit = c::CompilationUnit::validate_with_hosts(
        functions,
        exports,
        c::Boundary::CheckedRustScalars,
        source.translated.pointer_width().unwrap(),
        ctx.layouts,
        vec![],
        hosts,
    )
    .unwrap();
    let mut vectors = Vec::new();
    for (export, title) in unit.exports().iter().zip(["", TITLE]) {
        for done in [false, true] {
            for editing in [false, true] {
                let expected = trace(done, editing, title);
                for stop in 0..=expected.len() {
                    let mut host = Recorder {
                        stop,
                        trace: vec![],
                    };
                    let result = unit.execute_with_host(
                        export.function,
                        &[c::Value::Bool(done), c::Value::Bool(editing)],
                        400,
                        &mut unit.record_storage(),
                        &mut host,
                    );
                    if let Some((name, _)) = expected.get(stop) {
                        let capability = c::HostCapabilityId(
                            unit.host_capabilities()
                                .iter()
                                .position(|cap| &cap.name == name)
                                .unwrap(),
                        );
                        assert_eq!(
                            result,
                            Err(c::ExecutionError::HostFailure {
                                capability,
                                error: original_error()
                            })
                        );
                        assert_eq!(host.trace, expected[..=stop]);
                    } else {
                        assert_eq!(result, Ok(c::Value::Unit));
                        assert_eq!(host.trace, expected);
                    }
                }
                vectors.push(json!([
                    export.name,
                    done,
                    editing,
                    expected
                        .iter()
                        .map(|(name, args)| json!([
                            name,
                            args.iter().map(as_json).collect::<Vec<_>>()
                        ]))
                        .collect::<Vec<_>>()
                ]));
            }
        }
    }
    let modules = unit
        .host_capabilities()
        .iter()
        .map(|cap| {
            format!(
                "data:text/javascript,export const {}=(...args)=>globalThis.titleEffect('{}',args)",
                cap.name, cap.name
            )
        })
        .collect::<Vec<_>>();
    let imports = unit
        .host_capabilities()
        .iter()
        .zip(&modules)
        .enumerate()
        .map(|(i, (cap, specifier))| backend_js::HostImport {
            capability: c::HostCapabilityId(i),
            specifier,
            exported_name: &cap.name,
        })
        .collect::<Vec<_>>();
    let generated = backend_js::lower_unit_with_host_imports(&unit, &imports).unwrap();
    let checks = r#"
        import assert from 'node:assert/strict';
        let script = '';
        for await (const part of process.stdin) script += part;
        const app = await import('data:text/javascript,' + encodeURIComponent(script));
        const original = Object.freeze({title:'original'});
        for (const [run, done, edit, expected] of JSON.parse(process.argv[1])) {
            for (let stop=0; stop<=expected.length; stop++) {
                const seen=[];
                globalThis.titleEffect=(name,args)=>{
                    seen.push([name,args]);
                    if (seen.length-1===stop) throw original;
                    if (name==='test_child') return args[0];
                };
                if (stop<expected.length) assert.throws(()=>app[run](done,edit),e=>e===original);
                else assert.equal(app[run](done,edit),undefined);
                assert.deepEqual(seen,expected.slice(0,stop+1));
            }
        }
    "#;
    let mut process = Command::new("node")
        .args([
            "--input-type=module",
            "-e",
            checks,
            &serde_json::to_string(&vectors).unwrap(),
        ])
        .stdin(Stdio::piped())
        .stderr(Stdio::piped())
        .spawn()
        .unwrap();
    process
        .stdin
        .take()
        .unwrap()
        .write_all(generated.source().as_bytes())
        .unwrap();
    let output = process.wait_with_output().unwrap();
    assert!(
        output.status.success(),
        "{}",
        String::from_utf8_lossy(&output.stderr)
    );
}

fn as_json(value: &c::Value) -> Value {
    match value {
        c::Value::UInt { value, .. } => json!(value),
        c::Value::Bool(value) => json!(value),
        c::Value::Str(value) => json!(value.as_ref()),
        v => panic!("unexpected scoped host value {v:?}"),
    }
}

fn original_error() -> c::HostFailure {
    c::HostFailure {
        message: "original".into(),
    }
}

struct Recorder {
    stop: usize,
    trace: Trace,
}

impl c::Host for Recorder {
    fn call(
        &mut self,
        capability: &c::HostCapability,
        arguments: &[c::Value],
    ) -> std::result::Result<c::Value, c::HostFailure> {
        self.trace
            .push((capability.name.clone(), arguments.to_vec()));
        if self.trace.len() - 1 == self.stop {
            return Err(original_error());
        }
        Ok(if capability.name == "test_child" {
            arguments[0].clone()
        } else {
            c::Value::Unit
        })
    }
}

fn check_refusals(
    bytes: &[u8],
    authorized: Option<&[u8]>,
    receiver: l::Id,
    first_alias: l::Id,
    carrier: l::Id,
) {
    let original: Value = serde_json::from_slice(bytes).unwrap();
    for (change, diagnostic) in [
        ("mutable field", "immutable String borrow"),
        ("moved owner", "cannot pass its owner"),
        ("alias metadata", "string reborrow pointer metadata"),
        ("early carrier drop", "escapes its local scope"),
        ("effectful unwind", "refuses call unwind effects"),
        (
            "out of order unwind",
            "unwind retires the wrong original parameters",
        ),
        ("unscoped call", "requires exact readonly call metadata"),
        (
            "unauthorized text slot",
            "requires an authorized readonly text slot",
        ),
    ] {
        let mut altered = original.clone();
        let source: l::Source = serde_json::from_slice(bytes).unwrap();
        let declaration = named(&source, "update_row").def_id;
        let setter = named(&source, "set_attribute").def_id;
        let raw = altered["translated"]["fun_decls"]
            .as_array_mut()
            .unwrap()
            .iter_mut()
            .filter_map(|slot| slot.get_mut("Ok"))
            .find(|d| d["def_id"] == declaration)
            .unwrap();
        let owner = raw["body"]["Structured"]["locals"]["locals"]
            .as_array()
            .unwrap()
            .iter()
            .find(|local| local["index"] == 2)
            .unwrap()["ty"]
            .clone();
        let rows = raw["body"]["Structured"]["body"]["statements"]
            .as_array_mut()
            .unwrap();
        let dest = |row: &Value, id| row["kind"]["Assign"][0]["kind"]["Local"] == id;
        let assignment = rows.iter().position(|row| dest(row, receiver)).unwrap();
        let alias = rows.iter().position(|row| dest(row, first_alias)).unwrap();
        let consumer = rows
            .iter()
            .position(|row| {
                row["kind"]["Call"]["call"]["args"]
                    .as_array()
                    .is_some_and(|args| {
                        args.iter()
                            .any(|arg| arg["Move"]["kind"]["Local"] == first_alias)
                    })
            })
            .unwrap();
        let call = &mut rows[consumer]["kind"]["Call"];
        match change {
            "mutable field" => rows[assignment]["kind"]["Assign"][1]["Ref"]["kind"] = json!("Mut"),
            "moved owner" => {
                call["call"]["args"][0] = json!({"Move":{"kind":{"Local":2},"ty":owner}})
            }
            "alias metadata" => {
                rows[alias]["kind"]["Assign"][1]["Ref"]["ptr_metadata"]["Read"]["kind"]["Projection"]
                    [0]["kind"]["Local"] = json!(2)
            }
            "early carrier drop" => rows.insert(alias, json!({"kind":{"StorageDead":carrier}})),
            "effectful unwind" => {
                call["on_unwind"]["statements"][0]["kind"] = json!("UndefinedBehavior")
            }
            "out of order unwind" => call["on_unwind"]["statements"]
                .as_array_mut()
                .unwrap()
                .swap(0, 1),
            "unscoped call" => {
                call["call"]["func"]["Regular"]["generics"]["regions"][0] = json!({"Body":9999})
            }
            "unauthorized text slot" => {}
            _ => unreachable!(),
        }
        let altered: l::Source = serde_json::from_value(altered).unwrap();
        let (mut ctx, _, owner) = layout_setup(bytes, &altered, authorized);
        if change == "unauthorized text slot" {
            ctx.readonly_host_leaves
                .get_mut(&setter)
                .unwrap()
                .static_text_argument = Some(2);
        }
        let error = Contract::certify(
            &altered,
            named(&altered, "update_row"),
            &ctx,
            owner,
            BTreeSet::from([named(&altered, "child").def_id]),
        )
        .err()
        .expect("expected original-source refusal");
        assert!(
            error.contains(diagnostic),
            "{change}: expected {diagnostic}, found {error}"
        );
    }
}
