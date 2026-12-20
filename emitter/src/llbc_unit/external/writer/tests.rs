//! A test-only live model entry for the original private writer. Its
//! receiver is shared directly after the public external guard.
use super::*;
use crate::{
    external_core::{Effects, RW, call, host},
    llbc_unit::{PrivateDependencies, lower_configured, revised_todo_leaves_fixture::read},
    scalar_core::vectors::bounded_map::live_snapshot::certify,
};
use backend_js::{CheckedExternalTargets, HostImport};
use std::{fs, path::PathBuf};

fn generated(source: &l::Source) -> (String, String) {
    let profile = source.translated.pointer_width().unwrap();
    let hosts =
        crate::llbc_host_capabilities::resolve(source, &read("LLBC_REVISED_TODO_HOSTS")).unwrap();
    let named = |name: &str| {
        source
            .translated
            .fun_decls
            .iter()
            .flatten()
            // Free functions only: js-dom merges into the same crate and has
            // methods such as `CanvasRenderingContext2d::save`.
            .find(|d| {
                d.item_meta.name.last().and_then(l::PathPart::ident) == Some(name)
                    && d.item_meta.name.iter().all(|part| part.ident().is_some())
            })
            .unwrap()
    };
    let snapshot = certify(source, named("snapshot")).unwrap();
    let writer = named("save").def_id;
    let mut out = lower_configured(
        source,
        &[],
        profile,
        &hosts,
        true,
        None,
        PrivateDependencies {
            callees: &[writer],
            hosts: &[],
        },
    )
    .unwrap();
    let model = out.records.ids[&snapshot.roles().model];
    let original = out.calls[&writer].function;
    let producer = out.calls[&snapshot.declaration().def_id].function;
    let ordinary = &out.functions[original.0];
    assert!(specialize(ordinary.clone(), model, original, producer).is_err());
    let mut forged = ordinary.clone();
    let block = forged
        .blocks
        .iter_mut()
        .find(|b| {
            b.instructions
                .iter()
                .any(|s| matches!(s.operation,Op::Call{function,..} if function==producer))
        })
        .unwrap();
    block.instructions.swap(0, 1);
    assert!(specialize(forged, model, producer, original).is_err());
    out.targets.external = Some(c::ExternalAbi {
        roots: vec![],
        capabilities: vec![],
    });
    let role = append(writer, model, &snapshot, &mut out).unwrap();
    let root = c::FunctionId(out.functions.len());
    let live = Type::External(c::ExternalType::Record {
        record: model,
        access: RW,
    });
    let abi = out.targets.external.as_mut().unwrap();
    abi.roots.push(root);
    let share = Effects {
        function: root,
        abi,
        capabilities: &mut out.capabilities,
    }
    .add(
        "share",
        c::ExternalEffect::ShareRecord { record: model },
        &[live],
        role.parameters[0],
    );
    out.functions.push(c::Function {
        parameters: vec![live],
        result: Type::Unit,
        blocks: vec![c::Block {
            parameters: vec![(c::ValueId(0), live)],
            instructions: vec![host(1, share, &[0]), call(2, role.function, &[1])],
            terminator: c::Terminator::Return(c::ValueId(2)),
        }],
    });
    let (program, capabilities, targets) = out.into_artifacts();
    let abi = targets.external.unwrap();
    let effects = abi.capabilities.iter().map(|e| e.id).collect::<Vec<_>>();
    let pack = abi
        .capabilities
        .iter()
        .find(|e| matches!(e.effect, c::ExternalEffect::OwnDetachedRecord { .. }))
        .unwrap()
        .id;
    let validate = |caps| {
        c::CompilationUnit::validate_with_external_hosts(
            program.functions.clone(),
            vec![c::Export {
                name: "write".into(),
                function: root,
            }],
            profile,
            program.records.clone(),
            program.enums.clone(),
            caps,
            abi.clone(),
        )
    };
    let unit = validate(capabilities.clone()).unwrap();
    for i in 0..4 {
        let mut bad = capabilities.clone();
        let h = &mut bad[pack.0];
        match i {
            0 => h.parameters[2] = live,
            1 => h.result = Type::Record(model),
            2 => h.parameters[1] = Type::Bool,
            3 => {
                h.parameters[2] = Type::External(c::ExternalType::DetachedVector { element: model })
            }
            _ => unreachable!(),
        }
        assert!(validate(bad).is_err());
    }
    let imports = targets
        .imports
        .iter()
        .map(|t| HostImport {
            specifier: &t.specifier,
            capability: t.capability,
            exported_name: &t.exported_name,
        })
        .collect::<Vec<_>>();
    assert_eq!(imports.len(), 2);
    let lower = |effects: &[c::HostCapabilityId]| {
        backend_js::lower_unit_with_external_targets(
            &unit,
            &imports,
            &[],
            None,
            CheckedExternalTargets {
                roots: &[root],
                effects,
            },
        )
    };
    assert!(
        lower(
            &effects
                .iter()
                .copied()
                .filter(|id| *id != pack)
                .collect::<Vec<_>>()
        )
        .is_err()
    );
    let module = lower(&effects).unwrap();
    (
        module.source().to_owned(),
        crate::declarations::emit(&unit).unwrap(),
    )
}

#[test]
#[ignore = "requires revised LLBC and checked hosts"]
fn revised_todo_live_storage() {
    let input = read("LLBC_REVISED_TODO");
    let generate = || generated(&serde_json::from_slice(&input).unwrap());
    let (js, ts) = generate();
    let next = generate();
    assert_eq!(js, next.0);
    assert_eq!(ts, next.1);
    let dir = PathBuf::from(std::env::var_os("LLBC_REVISED_TODO_STORAGE_FIXTURE").unwrap());
    fs::create_dir_all(&dir).unwrap();
    fs::write(dir.join("shared.mjs"), js).unwrap();
    fs::write(dir.join("shared.d.mts"), ts).unwrap();
}
