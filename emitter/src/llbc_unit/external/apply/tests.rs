use super::*;
use crate::{
    external_core::{host, instruction},
    llbc as l, llbc_host_capabilities,
    scalar_core::{RecordContext, optional_drops, owned_text, vectors},
};
use backend_js::{CheckedExternalTargets, HostImport};
use std::{
    io::Write,
    process::{Command, Stdio},
};

const APP: c::RecordId = c::RecordId(0);
const MODEL: c::RecordId = c::RecordId(1);
const ROOT: c::FunctionId = c::FunctionId(0);
const APPLY: c::FunctionId = c::FunctionId(1);
const SAVE: c::FunctionId = c::FunctionId(2);
const RENDER: c::FunctionId = c::FunctionId(3);
const U32: c::Type = super::super::U32;

fn field(name: &str, ty: c::Type) -> c::RecordField {
    c::RecordField {
        name: name.into(),
        ty,
    }
}

fn witness(source: &l::Source, bindings: &[u8]) -> Sites {
    let approved = llbc_host_capabilities::resolve(source, bindings).unwrap();
    let write = approved
        .iter()
        .find(|host| host.symbol == "dom_write_json")
        .unwrap();
    let option = l::option_schema::identify(source).unwrap();
    let records = RecordContext {
        option_declaration: source
            .translated
            .type_decls
            .iter()
            .flatten()
            .find(|decl| Some(decl.def_id) == option),
        option_drops: optional_drops::Intrinsics::identify(source, option).unwrap(),
        vectors: vectors::Intrinsics::identify(source).unwrap(),
        owned_text: owned_text::Intrinsics::identify(source).unwrap(),
        promoted_globals: source
            .translated
            .global_decls
            .iter()
            .flatten()
            .map(|decl| (decl.def_id, decl))
            .collect(),
        ..RecordContext::default()
    };
    let named = |name| {
        source
            .translated
            .fun_decls
            .iter()
            .flatten()
            .find(|decl| decl.item_meta.name.last().and_then(l::PathPart::ident) == Some(name))
            .unwrap()
            .def_id
    };
    llbc_host_capabilities::apply::check(source, named("apply"), named("render"), write, &records)
        .unwrap()
}

fn emitted(model_field: usize, editing_field: usize, profile: c::PointerWidth) -> String {
    let mut capabilities = vec![];
    let mut abi = c::ExternalAbi {
        roots: vec![ROOT],
        capabilities: vec![],
    };
    let layout = ApplyLayout {
        app: APP,
        model: MODEL,
        model_field,
        editing_field,
    };
    let model = layout.model_type();
    let optional = layout.editing_type();
    let apply = lower_live_apply(
        &layout,
        SAVE,
        RENDER,
        &mut Effects {
            function: APPLY,
            capabilities: &mut capabilities,
            abi: &mut abi,
        },
    );

    // Independent test consumers isolate the apply schedule.
    let mut observe = |name: &str, function, parameters: Vec<c::Type>| {
        let checked = c::HostCapabilityId(capabilities.len());
        capabilities.push(c::HostCapability {
            name: name.into(),
            parameters: vec![U32],
            result: c::Type::Unit,
        });
        let effect = Effects {
            function,
            capabilities: &mut capabilities,
            abi: &mut abi,
        }
        .add(
            "observe_model",
            c::ExternalEffect::CallU32Field {
                record: MODEL,
                field: 0,
                checked_host: checked,
            },
            &[model],
            c::Type::Unit,
        );
        let function = c::Function {
            blocks: vec![c::Block {
                parameters: parameters
                    .iter()
                    .enumerate()
                    .map(|(i, &ty)| (c::ValueId(i), ty))
                    .collect(),
                instructions: vec![host(2, effect, &[0])],
                terminator: c::Terminator::Return(c::ValueId(2)),
            }],
            parameters,
            result: c::Type::Unit,
        };
        (checked, function)
    };
    let (write, save) = observe("write", SAVE, vec![model]);
    let (show, render) = observe("show", RENDER, vec![model, optional]);
    let input = c::Type::External(c::ExternalType::Record {
        record: APP,
        access: super::super::RW,
    });
    let share = Effects {
        function: ROOT,
        capabilities: &mut capabilities,
        abi: &mut abi,
    }
    .add(
        "share_app",
        c::ExternalEffect::ShareRecord { record: APP },
        &[input],
        apply.parameters[0],
    );
    let driver = c::Function {
        parameters: vec![input, U32],
        result: c::Type::Unit,
        blocks: vec![c::Block {
            parameters: vec![(c::ValueId(0), input), (c::ValueId(1), U32)],
            instructions: vec![
                host(2, share, &[0]),
                super::super::word(3, 1),
                instruction(
                    4,
                    c::Operation::Compare {
                        ty: U32,
                        op: c::Comparison::Equal,
                        left: c::ValueId(1),
                        right: c::ValueId(3),
                    },
                ),
                instruction(
                    5,
                    c::Operation::Call {
                        function: APPLY,
                        arguments: vec![c::ValueId(2), c::ValueId(4)],
                    },
                ),
            ],
            terminator: c::Terminator::Return(c::ValueId(5)),
        }],
    };
    let effects: Vec<_> = abi.capabilities.iter().map(|cap| cap.id).collect();
    let unit = c::CompilationUnit::validate_with_external_hosts(
        vec![driver, apply, save, render],
        vec![c::Export {
            name: "test_apply".into(),
            function: ROOT,
        }],
        profile,
        vec![
            c::RecordLayout {
                fields: vec![
                    field("model", c::Type::Record(MODEL)),
                    field(
                        "editing",
                        c::Type::Option(c::OptionPayload::UInt(c::UInt::U32)),
                    ),
                ],
            },
            c::RecordLayout {
                fields: vec![field("next_id", U32)],
            },
        ],
        vec![],
        capabilities,
        abi,
    )
    .unwrap();
    let fixture = "data:text/javascript,export function write(id){globalThis.write(id)};export function show(id){globalThis.show(id)}";
    backend_js::lower_unit_with_external_targets(
        &unit,
        &[
            HostImport {
                capability: write,
                specifier: fixture,
                exported_name: "write",
            },
            HostImport {
                capability: show,
                specifier: fixture,
                exported_name: "show",
            },
        ],
        &[],
        None,
        CheckedExternalTargets {
            roots: &[ROOT],
            effects: &effects,
        },
    )
    .unwrap()
    .source()
    .to_owned()
}

#[test]
#[ignore = "requires unchanged full TodoMVC Charon artifact and generated DOM bindings"]
fn unchanged_apply_orders_checked_save_and_fresh_render_captures() {
    let original = std::env::var_os("LLBC_LIVE_SNAPSHOT_ACTUAL").unwrap();
    let bindings = std::env::var_os("LLBC_APPLY_BINDINGS").unwrap();
    let source: l::Source = serde_json::from_slice(&std::fs::read(original).unwrap()).unwrap();
    let sites = witness(&source, &std::fs::read(bindings).unwrap());
    let js = emitted(
        sites.render_model.field,
        sites.render_editing.field,
        source.translated.pointer_width().unwrap(),
    );
    compare(&js)
}

pub(in crate::llbc_unit::external) fn revised_observer() {
    use crate::llbc_unit::revised_todo_leaves_fixture::read;
    use crate::scalar_core::owned_text::projected_mut::hash_change::apply;
    let source: l::Source = serde_json::from_slice(&read("LLBC_REVISED_TODO")).unwrap();
    let named = |name| {
        source
            .translated
            .fun_decls
            .iter()
            .flatten()
            // Free functions only: js-dom merges into the same crate and has
            // methods such as `CanvasRenderingContext2d::save`.
            .find(|f| {
                f.item_meta.name.last().and_then(l::PathPart::ident) == Some(name)
                    && f.item_meta.name.iter().all(|part| part.ident().is_some())
            })
            .unwrap()
            .def_id
    };
    let owner = source
        .translated
        .type_decls
        .iter()
        .flatten()
        .find(|f| f.item_meta.name.last().and_then(l::PathPart::ident) == Some("App"))
        .unwrap()
        .def_id;
    let sites = apply::delegated(&source, named("apply"), owner).unwrap();
    assert_eq!(sites.save, named("save"));
    assert_eq!(sites.renderer, named("render"));
    let profile = source.translated.pointer_width().unwrap();
    let js = emitted(sites.model_field, sites.editing_field, profile);
    assert_eq!(js, emitted(sites.model_field, sites.editing_field, profile));
    compare(&js)
}

fn compare(js: &str) {
    let test = r#"
        import assert from 'node:assert/strict';
        let source = '';
        for await (const chunk of process.stdin) source += chunk;
        const {test_apply: apply} = await import('data:text/javascript,' + encodeURIComponent(source));
        const trace = [];
        let replacement, mode, saveCalls = 0;
        const hostError = new Error('checked write failure');
        const modelError = new Error('fresh model failure');
        const editError = new Error('fresh editing failure');
        globalThis.write = id => {
            trace.push('save:' + id);
            saveCalls++;
            if (mode === 'host') throw hostError;
            replacement = {next_id: 9};
        };
        globalThis.show = id => {trace.push('render:' + id);};
        function fresh(nextMode) {
            mode = nextMode;
            replacement = undefined;
            let entered = false;
            const original = {next_id: 3};
            return {
                get model() {
                    if (entered) {
                        trace.push(replacement ? 'new-model' : 'old-model');
                        if (replacement && mode === 'model') throw modelError;
                    }
                    return replacement || original;
                },
                get editing() {
                    if (entered) {
                        trace.push('editing');
                        if (mode === 'editing') throw editError;
                    }
                    entered = true;
                    return null;
                },
            };
        }
        apply(fresh(), 1);
        assert.deepEqual(trace.splice(0), ['old-model', 'save:3', 'new-model', 'editing', 'render:9']);
        apply(fresh(), 0);
        assert.deepEqual(trace.splice(0), ['old-model', 'editing', 'render:3']);
        assert.equal(saveCalls, 1);
        assert.throws(() => apply(fresh('host'), 1), error => error === hostError);
        assert.deepEqual(trace.splice(0), ['old-model', 'save:3']);
        assert.throws(() => apply(fresh('model'), 1), error => error === modelError);
        assert.deepEqual(trace.splice(0), ['old-model', 'save:3', 'new-model']);
        assert.throws(() => apply(fresh('editing'), 1), error => error === editError);
        assert.deepEqual(trace, ['old-model', 'save:3', 'new-model', 'editing']);
        assert.equal(saveCalls, 4);
    "#;
    let mut child = Command::new("node")
        .args(["--input-type=module", "--eval", test])
        .stdin(Stdio::piped())
        .spawn()
        .unwrap();
    child
        .stdin
        .take()
        .unwrap()
        .write_all(js.as_bytes())
        .unwrap();
    assert!(child.wait().unwrap().success());
}
