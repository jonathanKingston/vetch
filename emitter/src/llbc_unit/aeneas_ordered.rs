//! Private, proof-driver-only join. The proposed schedule is taken from
//! elaborated Aeneas declarations. The original borrow, unwind and host
//! authorities must independently witness every step, including commit order.
//! Neither a manifest nor a public CLI can supply this capability.
use super::*;
use crate::scalar_core::vectors::external_remove::fixed::{Plan, Step};
use serde::Deserialize;
#[cfg(test)]
use std::{env, fs, path::PathBuf};

#[derive(Clone, Deserialize)]
#[serde(deny_unknown_fields)]
pub(super) struct Schedule {
    selector: String,
    initial: Vec<String>,
    terminal: String,
}

const REFUSE: &str = "ordered functional schedule differs from the live witness";

pub(super) fn path(item: &l::ItemMeta, expected: &[&str]) -> bool {
    item.name.len() == expected.len()
        && item.name.iter().zip(expected).all(|(part, name)| {
            matches!(part, l::PathPart::Ident { ident: (text, tag) } if text == name && tag == 0)
        })
}

impl Schedule {
    pub(super) fn join(
        &self,
        source: &l::Source,
        root: &l::Declaration,
        live: external::WritableRoot,
    ) -> Result<external::WritableRoot> {
        let external::WritableRoot::Ordered(plan) = live else {
            return Err(REFUSE.into());
        };
        let function = |id, name: &[&str]| {
            source
                .translated
                .fun_decls
                .iter()
                .flatten()
                .any(|d| d.def_id == id && path(&d.item_meta, name))
        };
        let record = |id, name: &[&str], fields: &[&str]| {
            source.translated.type_decls.iter().flatten().any(|d| {
                d.def_id == id
                    && path(&d.item_meta, name)
                    && d.kind["Struct"].as_array().is_some_and(|rows| {
                        rows.iter()
                            .map(|r| r["name"].as_str())
                            .eq(fields.iter().copied().map(Some))
                    })
            })
        };
        if !path(&root.item_meta, &["todomvc", "unmount"])
            || !record(
                plan.record,
                &["todomvc", "App"],
                &["model", "editing", "listeners"],
            )
            || !function(plan.lookup, &["todomvc", "view", "required"])
            || self.selector != plan.selector
            || self.initial.len() + 1 != plan.steps.len()
        {
            return Err(REFUSE.into());
        }
        let mut steps = Vec::with_capacity(plan.steps.len());
        for ((kind, window), step) in self
            .initial
            .iter()
            .map(|s| (s, false))
            .chain(std::iter::once((&self.terminal, true)))
            .zip(plan.steps)
        {
            if step.field != 2
                || step.element_field != 0
                || step.receiver_field != 0
                || !record(step.element, &["js_dom", "Function"], &["raw"])
                || !function(step.host, &["js_dom", "dom_remove_event_listener"])
                || !function(step.consume, &["todomvc", "view", "done"])
                || step.receiver.is_some() != window
                || step
                    .receiver
                    .is_some_and(|id| !function(id, &["todomvc", "window"]))
                || kind != &step.text
            {
                return Err(REFUSE.into());
            }
            steps.push(Step {
                text: kind.clone(),
                receiver: if window { step.receiver } else { None },
                ..step
            });
        }
        Ok(external::WritableRoot::Ordered(Plan {
            selector: self.selector.clone(),
            steps,
            ..plan
        }))
    }
}

#[test]
#[ignore = "requires a successful scoped Lean replay and the same original live source"]
fn functional_teardown_from_checked_schedule() {
    let dir = PathBuf::from(env::var_os("AENEAS_ORDERED_REPLAY").unwrap());
    let source: l::Source =
        serde_json::from_slice(&fs::read(env::var_os("LLBC_REVISED_TODO").unwrap()).unwrap())
            .unwrap();
    assert!(!source.has_errors);
    assert_eq!(source.charon_version, "0.1.336");
    assert_eq!(source.translated.preset, "Aeneas");
    assert_eq!(source.translated.crate_name, "todomvc");
    let input = fs::read(dir.join("schedule.json")).unwrap();
    let schedule: Schedule = serde_json::from_slice(&input).unwrap();
    let bindings = fs::read(env::var_os("LLBC_REVISED_TODO_HOSTS").unwrap()).unwrap();
    let hosts = crate::llbc_host_capabilities::resolve(&source, &bindings).unwrap();
    let profile = source.translated.pointer_width().unwrap();
    let compile = |schedule: &Schedule| {
        lower_selected(
            &source,
            &["unmount".into()],
            profile,
            &hosts,
            super::InputMode::Wire,
            Some(ExternalSelection {
                actions: None,
                exported: &BTreeSet::from([0]),
                bindings: Some(&bindings),
                ordered: Some(schedule),
                mount: None,
            }),
            PrivateDependencies::default(),
        )
    };
    let build = || {
        let (p, caps, targets) = compile(&schedule).unwrap().into_artifacts();
        let unit = c::CompilationUnit::validate_with_external_hosts(
            p.functions,
            vec![c::Export {
                name: "unmount".into(),
                function: c::FunctionId(0),
            }],
            profile,
            p.records,
            p.enums,
            caps,
            targets.external.clone().unwrap(),
        )
        .unwrap();
        (
            external::emit_replay(&unit, &targets),
            crate::declarations::emit(&unit).unwrap(),
        )
    };
    let (module, declarations) = build();
    let repeat = build();
    assert_eq!(repeat.0, module);
    assert_eq!(repeat.1, declarations);
    for mutate in [
        |v: &mut Schedule| v.selector.push('!'),
        |v: &mut Schedule| v.initial.swap(0, 1),
        |v: &mut Schedule| {
            v.initial.pop();
        },
        |v: &mut Schedule| v.initial.push(v.terminal.clone()),
        |v: &mut Schedule| std::mem::swap(&mut v.terminal, &mut v.initial[0]),
    ] {
        let mut bad = schedule.clone();
        mutate(&mut bad);
        assert!(matches!(compile(&bad),Err(e) if e==REFUSE));
    }
    fs::write(dir.join("unmount.mjs"), module).unwrap();
    fs::write(dir.join("unmount.d.mts"), declarations).unwrap();
}
