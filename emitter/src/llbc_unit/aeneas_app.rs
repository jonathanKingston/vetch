//! Private Aeneas application assembly. The trusted driver checks the
//! declarations and exact artifacts before invoking this test. The original
//! Charon closure is required independently for the live ABI, borrows, drops,
//! failing prefixes and DOM capabilities. Neither input replaces the other.
use super::*;
use crate::scalar_core::vectors::external_remove::fixed::registration::{
    Constructor, Handler, Registration,
};
use serde::Deserialize;
#[cfg(test)]
use std::{env, fs, path::PathBuf};

const REFUSE: &str = "functional registration differs from the live source";

#[derive(Clone, Deserialize)]
#[serde(deny_unknown_fields)]
pub(super) struct Mount {
    create: String,
    update: String,
    observe: String,
    registrations: List,
    handlers: Vec<Application>,
}
#[derive(Clone, Deserialize)]
#[serde(deny_unknown_fields)]
struct List {
    focus: String,
    root: String,
    sites: Vec<Site>,
}
#[derive(Clone, Deserialize)]
#[serde(deny_unknown_fields)]
struct Site {
    factory: bool,
    kind: String,
    name: [String; 2],
    target: u32,
}
#[derive(Clone, Deserialize)]
#[serde(untagged, deny_unknown_fields)]
enum Application {
    Forward {
        callee: String,
        flag: Option<bool>,
    },
    ClearAndObserve {
        update: String,
        observe: String,
        flag: bool,
    },
}

fn unique(source: &l::Source, local: &str) -> Result<l::Id> {
    let mut matches = source.translated.fun_decls.iter().flatten().filter(|d| {
        d.item_meta.is_local
            && !d.item_meta.is_extern
            && d.src == "Normal"
            && aeneas_ordered::path(&d.item_meta, &[&source.translated.crate_name, local])
    });
    match (matches.next(), matches.next()) {
        (Some(d), None) => Ok(d.def_id),
        _ => Err(REFUSE.into()),
    }
}

impl Application {
    fn bind(&self, source: &l::Source, original: Handler) -> Result<Handler> {
        match (self, original) {
            (
                Self::Forward { callee, flag },
                Handler::Forward {
                    callee: expected,
                    flag: arg,
                },
            ) => {
                let callee = unique(source, callee)?;
                if callee != expected || *flag != arg {
                    return Err(REFUSE.into());
                }
                Ok(Handler::Forward {
                    callee,
                    flag: *flag,
                })
            }
            (
                Self::ClearAndObserve {
                    update,
                    observe,
                    flag,
                },
                Handler::ClearAndObserve {
                    update: u,
                    observe: o,
                    flag: b,
                },
            ) => {
                let update = unique(source, update)?;
                let observe = unique(source, observe)?;
                if (update, observe, *flag) != (u, o, b) {
                    return Err(REFUSE.into());
                }
                Ok(Handler::ClearAndObserve {
                    update,
                    observe,
                    flag: *flag,
                })
            }
            _ => Err(REFUSE.into()),
        }
    }
}

impl Mount {
    pub(super) fn bind(
        &self,
        source: &l::Source,
        declaration: &l::Declaration,
        live: Constructor,
    ) -> Result<Constructor> {
        if unique(source, "mount")? != declaration.def_id {
            return Err(REFUSE.into());
        }
        let create = unique(source, &self.create)?;
        let update = unique(source, &self.update)?;
        let observe = unique(source, &self.observe)?;
        let manifest = &self.registrations;
        let initial = live.initial;
        if (create, update, observe) != (initial.create, initial.update, initial.observe)
            || initial.flag
            || manifest.root != live.selector
            || manifest.focus != initial.selector
            || manifest.sites.len() != live.registrations.len()
            || self.handlers.len() != manifest.sites.len()
        {
            return Err(REFUSE.into());
        }
        let mut registrations = Vec::new();
        for ((site, application), witness) in manifest
            .sites
            .iter()
            .zip(&self.handlers)
            .zip(live.registrations)
        {
            let target = unique(source, &site.name[1])?;
            if site.name[0] != source.translated.crate_name
                || target != site.target as usize
                || target != witness.target
                || site.kind != witness.attach.text
                || site.factory != witness.attach.receiver.is_some()
            {
                return Err(REFUSE.into());
            }
            let body = application.bind(source, witness.body)?;
            registrations.push(Registration {
                target,
                body,
                attach: vectors::external_remove::fixed::Step {
                    text: site.kind.clone(),
                    ..witness.attach
                },
                ..witness
            });
        }
        let mut initial = initial;
        initial.create = create;
        initial.update = update;
        initial.observe = observe;
        initial.selector = manifest.focus.clone();
        Ok(Constructor {
            initial,
            selector: manifest.root.clone(),
            registrations,
            ..live
        })
    }
}

#[test]
#[ignore = "requires the checked whole Aeneas closure, source schedules and authorized DOM bindings"]
fn emit_scoped_application() {
    let dir = PathBuf::from(env::var_os("AENEAS_APP_CHECKED").unwrap());
    let read = |name| fs::read(dir.join(name)).unwrap();
    let manifest: Mount = serde_json::from_slice(&read("roles.json")).unwrap();
    let ordered: aeneas_ordered::Schedule = serde_json::from_slice(&read("schedule.json")).unwrap();
    let source: l::Source =
        serde_json::from_slice(&fs::read(env::var_os("AENEAS_NAMED_INPUT").unwrap()).unwrap())
            .unwrap();
    assert_eq!(source.charon_version, "0.1.336");
    assert_eq!(source.translated.preset, "Aeneas");
    assert_eq!(source.translated.crate_name, "todomvc");
    assert!(!source.has_errors);
    let profile = source.translated.pointer_width().unwrap();
    let bindings = fs::read(env::var_os("LLBC_REVISED_TODO_HOSTS").unwrap()).unwrap();
    let hosts = crate::llbc_host_capabilities::resolve(&source, &bindings).unwrap();
    let compile = |mount: &Mount, removal: &aeneas_ordered::Schedule| {
        lower_selected(
            &source,
            &["mount".into(), "unmount".into()],
            profile,
            &hosts,
            super::InputMode::Wire,
            Some(ExternalSelection {
                actions: None,
                exported: &BTreeSet::from([0, 1]),
                bindings: Some(&bindings),
                ordered: Some(removal),
                mount: Some(mount),
            }),
            PrivateDependencies::default(),
        )
    };
    let build = || {
        let (program, caps, targets) = compile(&manifest, &ordered).unwrap().into_artifacts();
        let exports = ["mount", "unmount"]
            .into_iter()
            .enumerate()
            .map(|(i, name)| c::Export {
                name: name.into(),
                function: c::FunctionId(i),
            })
            .collect();
        let unit = c::CompilationUnit::validate_with_external_hosts(
            program.functions,
            exports,
            profile,
            program.records,
            program.enums,
            caps,
            targets.external.clone().unwrap(),
        )
        .unwrap();
        (
            external::emit_replay(&unit, &targets),
            crate::declarations::emit(&unit).unwrap(),
        )
    };
    let first = build();
    let repeat = build();
    assert_eq!(first, repeat);
    for mutate in [
        |app: &mut Mount| app.handlers.swap(0, 1),
        |app: &mut Mount| app.registrations.sites.swap(0, 1),
        |app: &mut Mount| app.registrations.sites[0].target += 1,
        |app: &mut Mount| app.registrations.sites[0].factory = true,
        |app: &mut Mount| app.registrations.sites[0].name[0].push('x'),
        |app: &mut Mount| app.registrations.sites[0].kind.push('x'),
        |app: &mut Mount| app.registrations.focus.push('x'),
        |app: &mut Mount| app.observe.clone_from(&app.update),
        |app: &mut Mount| {
            app.handlers.pop();
        },
        |app: &mut Mount| {
            let Application::Forward { flag, .. } = &mut app.handlers[4] else {
                panic!("missing focus-out")
            };
            assert_eq!(*flag, Some(true));
            *flag = Some(false);
        },
    ] {
        let mut bad = manifest.clone();
        mutate(&mut bad);
        assert!(matches!(compile(&bad,&ordered),Err(e) if e==REFUSE));
    }
    for (subdir, (module, declarations)) in [("first-app", first), ("repeat-app", repeat)] {
        let dest = dir.join(subdir);
        fs::create_dir(&dest).unwrap();
        fs::write(dest.join("todo-dom.mjs"), module).unwrap();
        fs::write(dest.join("todo-dom.d.mts"), declarations).unwrap();
    }
}
