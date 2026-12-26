//! Lower the closed traversal after the LLBC source check.
use super::{Effects, Result};
use crate::{
    external_core::{BoolMapLayout, lower_conditional_bool_map},
    llbc as l,
    scalar_core::vectors::bounded_map::set_all::Witness,
};
use core_ir as c;
use std::collections::BTreeMap;

pub(super) fn lower(
    witness: &Witness,
    layouts: &BTreeMap<l::Id, c::RecordId>,
    effects: &mut Effects<'_>,
) -> Result<c::Function> {
    let layout = |nominal| {
        layouts
            .get(&nominal)
            .copied()
            .ok_or("set_all requires the exact checked Model and Task layouts")
    };
    Ok(lower_conditional_bool_map(
        BoolMapLayout {
            model: layout(witness.model)?,
            row: layout(witness.task)?,
            vector_field: witness.vector_field,
            bool_field: witness.item_field,
        },
        effects,
    ))
}

#[cfg(test)]
mod tests {
    use super::super::{RO, RW, U32, host, instruction, word};
    use super::*;
    const BOOL: c::Type = c::Type::Bool;
    use backend_js::{CheckedExternalTargets, HostImport};
    use std::{
        fs,
        io::Write,
        path::{Path, PathBuf},
        process::{Command, Stdio},
    };

    const ROOT: c::FunctionId = c::FunctionId(0);
    const LOOP: c::FunctionId = c::FunctionId(1);
    const REPORT: c::HostCapabilityId = c::HostCapabilityId(0);
    const MODEL: c::RecordId = c::RecordId(0);
    const ROW: c::RecordId = c::RecordId(1);

    fn source(path: &Path) -> l::Source {
        serde_json::from_slice(&fs::read(path).unwrap()).unwrap()
    }

    fn witness(source: &l::Source) -> Witness {
        let mut candidates = source.translated.fun_decls.iter().flatten().filter(|decl| {
            decl.item_meta.name.last().and_then(l::PathPart::ident) == Some("set_all")
        });
        let id = candidates.next().unwrap().def_id;
        assert!(candidates.next().is_none());
        crate::scalar_core::vectors::bounded_map::set_all::check(source, id).unwrap()
    }

    fn schema(fields: &[(&str, c::Type)]) -> c::RecordLayout {
        c::RecordLayout {
            fields: fields
                .iter()
                .map(|(name, ty)| c::RecordField {
                    name: (*name).into(),
                    ty: *ty,
                })
                .collect(),
        }
    }

    fn build(witness: &Witness, actual: bool) -> c::CompilationUnit {
        let mut capabilities = vec![c::HostCapability {
            name: "report_set_all".into(),
            parameters: vec![BOOL],
            result: c::Type::Unit,
        }];
        let mut abi = c::ExternalAbi {
            roots: vec![ROOT],
            capabilities: vec![],
        };
        let mut effects = Effects {
            function: LOOP,
            capabilities: &mut capabilities,
            abi: &mut abi,
        };
        assert!(lower(witness, &BTreeMap::new(), &mut effects).is_err());
        let set_all = lower(
            witness,
            &BTreeMap::from([(witness.model, MODEL), (witness.task, ROW)]),
            &mut effects,
        )
        .unwrap();
        let input = set_all.parameters[0];
        let driver = c::Function {
            parameters: vec![input, U32],
            result: c::Type::Unit,
            blocks: vec![c::Block {
                parameters: vec![(c::ValueId(0), input), (c::ValueId(1), U32)],
                instructions: vec![
                    word(2, 1),
                    instruction(
                        3,
                        c::Operation::Compare {
                            ty: U32,
                            op: c::Comparison::Equal,
                            left: c::ValueId(1),
                            right: c::ValueId(2),
                        },
                    ),
                    instruction(
                        4,
                        c::Operation::Call {
                            function: LOOP,
                            arguments: vec![c::ValueId(0), c::ValueId(3)],
                        },
                    ),
                    host(5, REPORT, &[4]),
                ],
                terminator: c::Terminator::Return(c::ValueId(5)),
            }],
        };
        let vector = c::Type::Vector(c::VectorElement::Record(ROW));
        let (layouts, enums) = if actual {
            (
                vec![
                    schema(&[
                        ("tasks", vector),
                        ("next_id", U32),
                        ("filter", c::Type::Enum(c::EnumId(0))),
                    ]),
                    schema(&[("id", U32), ("done", BOOL), ("title", c::Type::String)]),
                ],
                vec![c::EnumLayout {
                    discriminants: vec![0, 1, 2],
                }],
            )
        } else {
            (
                vec![
                    schema(&[("entries", vector)]),
                    schema(&[("key", U32), ("selected", BOOL)]),
                ],
                vec![],
            )
        };
        c::CompilationUnit::validate_with_external_hosts(
            vec![driver, set_all],
            vec![c::Export {
                name: "test_set_all".into(),
                function: ROOT,
            }],
            witness.pointer_width,
            layouts,
            enums,
            capabilities,
            abi,
        )
        .unwrap()
    }

    fn compiled(unit: &c::CompilationUnit) -> String {
        let imports = [HostImport {
            capability: REPORT,
            specifier: "data:text/javascript,export function report(value){globalThis.reportSetAll(value)}",
            exported_name: "report",
        }];
        let allowed = [1, 2, 3, 4, 5, 6, 7].map(c::HostCapabilityId);
        backend_js::lower_unit_with_external_targets(
            unit,
            &imports,
            &[],
            None,
            CheckedExternalTargets {
                roots: &[ROOT],
                effects: &allowed,
            },
        )
        .unwrap()
        .source()
        .to_owned()
    }

    fn node(code: &str, emitted: &str) -> std::process::Output {
        let mut child = Command::new("node")
            .args(["--input-type=module", "--eval", code])
            .stdin(Stdio::piped())
            .stdout(Stdio::piped())
            .stderr(Stdio::piped())
            .spawn()
            .unwrap();
        child
            .stdin
            .take()
            .unwrap()
            .write_all(emitted.as_bytes())
            .unwrap();
        let output = child.wait_with_output().unwrap();
        assert!(
            output.status.success(),
            "{}",
            String::from_utf8_lossy(&output.stderr)
        );
        output
    }

    #[test]
    #[ignore = "requires the exact retained LLBC and legacy TodoMVC module"]
    fn unchanged_set_all_core_and_oxc_match_legacy_late_observations() {
        let input = std::env::var_os("LLBC_SET_ALL_ACTUAL").unwrap();
        let unit = build(&witness(&source(Path::new(&input))), true);
        let mut host = Reference {
            values: [false, false],
            late_failure: true,
            trace: vec![],
        };
        let model = c::Value::External(c::ExternalHandle::new(
            c::ExternalType::Record {
                record: MODEL,
                access: RW,
            },
            0,
        ));
        let result = unit.execute_with_host(
            LOOP,
            &[model, c::Value::Bool(true)],
            200,
            &mut unit.record_storage(),
            &mut host,
        );
        assert!(matches!(result, Err(c::ExecutionError::HostFailure { .. })));
        assert_eq!(host.values, [true, false]);
        assert_eq!(
            host.trace,
            [
                "set_all_guard_capture",
                "set_all_guard",
                "set_all_index_capture",
                "set_all_index",
                "set_all_read",
                "set_all_equals",
                "set_all_write",
                "set_all_guard_capture",
                "set_all_guard",
                "set_all_index_capture",
                "set_all_index",
                "set_all_read",
            ]
        );

        node(
            r#"
            import assert from 'node:assert/strict';
            import {readFileSync} from 'node:fs';
            import {pathToFileURL} from 'node:url';
            let source = '';
            for await (const chunk of process.stdin) source += chunk;
            const data = code => 'data:text/javascript,' + encodeURIComponent(code);
            const {test_set_all} = await import(data(source));
            const legacyPath = pathToFileURL(process.env.LLBC_SET_ALL_LEGACY);
            const legacy = readFileSync(legacyPath,'utf8').replace(/from "(\.\/[^"]+)"/g,
                (_, path) => 'from ' + JSON.stringify(new URL(path, legacyPath).href));
            const {set_all} = await import(data(legacy + '\nexport { $f_set_all as set_all };'));

            const first = ['capture:0','length:0','capture:1','length:1','index:1.0','get:first'];
            const written = [...first,'set:first:true'];
            const second = ['capture:2','length:2','capture:3','length:3'];
            const tail = ['capture:4','length:4'];
            const expected = {
                empty: ['capture:0','length:0'],
                equal: [...first,'capture:2','length:2'],
                raw: [...written,'capture:2','length:2'],
                aliases: [...written,...second,'index:3.1','get:first',...tail],
                model: [...written,'capture:2'],
                index: [...written,...second,'index:3.1'],
                read: [...written,...second,'index:3.1','get:late'],
                write: [...written,...second,'index:3.1','get:late','set:late:true'],
                short: [...written,...second],
            };
            function run(mode, candidate) {
                const trace = [], fail = {};
                let captures = 0, admit = candidate, result, error;
                let first = mode === 'raw' ? 'true' : mode === 'equal', later = false;
                const item = {
                    get done() { trace.push('get:first'); return first; },
                    set done(value) { trace.push('set:first:' + String(value)); first = value; },
                };
                const last = {
                    get done() {trace.push('get:late'); if (mode === 'read') throw fail; return later;},
                    set done(value) {trace.push('set:late:' + String(value)); if (mode === 'write') throw fail; later=value;},
                };
                const model = {
                    next_id: 2, filter: 0,
                    get tasks() {
                        if (admit) {admit = false; return [];}
                        const cap = captures++;
                        trace.push('capture:' + cap);
                        if (mode === 'model' && cap === 2) throw fail;
                        const count = mode === 'empty' ? 0
                            : mode === 'short' && cap === 3 ? 1
                            : ['equal','raw'].includes(mode) ? 1 : 2;
                        return new Proxy([], {get(_, key) {
                            if (key === 'length') {trace.push('length:' + cap); return count;}
                            trace.push('index:' + cap + '.' + key);
                            assert.equal(cap % 2,1);
                            if (key === '1' && mode === 'index') throw fail;
                            return key === '0' || mode === 'aliases' ? item : last;
                        }});
                    },
                };
                globalThis.reportSetAll = value => { result = value; };
                try {
                    if (candidate) test_set_all(model,1);
                    else result = set_all(model,true);
                } catch (caught) { error = caught; }
                assert.deepEqual(trace, expected[mode]);
                if (['model','read','write','index'].includes(mode)) assert.equal(error, fail);
                else if (mode === 'short') assert.equal(error?.message,'Rust panic');
                else assert.equal(error, undefined);
                if (!['empty','equal'].includes(mode)) assert.equal(first,true);
                return {trace,result,first,later,error: error === fail ? 'same' : error?.message};
            }
            for (const mode of Object.keys(expected)) assert.deepEqual(run(mode,true),run(mode,false),mode);
        "#,
            &compiled(&unit),
        );
    }

    struct Reference {
        values: [bool; 2],
        late_failure: bool,
        trace: Vec<String>,
    }

    impl c::Host for Reference {
        fn call(
            &mut self,
            capability: &c::HostCapability,
            arguments: &[c::Value],
        ) -> std::result::Result<c::Value, c::HostFailure> {
            let effect = capability.name.rsplit('/').next().unwrap();
            self.trace.push(effect.into());
            let value = |kind, token| c::Value::External(c::ExternalHandle::new(kind, token));
            let cursor = |value: &c::Value| match value {
                c::Value::UInt {
                    ty: c::UInt::U32,
                    value,
                } => *value,
                _ => panic!("typed cursor"),
            };
            let row = |value: &c::Value| match value {
                c::Value::External(handle) => handle.token() as usize,
                _ => panic!("typed record"),
            };
            Ok(match effect {
                "set_all_guard_capture" => value(
                    c::ExternalType::Vector {
                        element: ROW,
                        access: RO,
                    },
                    0,
                ),
                "set_all_guard" => c::Value::Bool(cursor(&arguments[1]) < 2),
                "set_all_index_capture" => value(
                    c::ExternalType::Vector {
                        element: ROW,
                        access: RW,
                    },
                    1,
                ),
                "set_all_index" => value(
                    c::ExternalType::Record {
                        record: ROW,
                        access: RW,
                    },
                    cursor(&arguments[1]),
                ),
                "set_all_read" => {
                    let index = row(&arguments[0]);
                    if self.late_failure && index == 1 {
                        return Err(c::HostFailure {
                            message: "late read".into(),
                        });
                    }
                    value(
                        c::ExternalType::DataObservation {
                            record: ROW,
                            field: 1,
                        },
                        index as u64,
                    )
                }
                "set_all_equals" => {
                    c::Value::Bool(arguments[1] == c::Value::Bool(self.values[row(&arguments[0])]))
                }
                "set_all_write" => {
                    self.values[row(&arguments[0])] = arguments[1] == c::Value::Bool(true);
                    c::Value::Unit
                }
                _ => panic!("unexpected reference host effect {effect}"),
            })
        }
    }

    #[test]
    #[ignore = "requires fresh Charon source from the scoped Rust fixture"]
    fn fresh_set_all_public_root_returns_bool_and_keeps_commits_after_failure() {
        let input = fs::read(std::env::var_os("LLBC_SET_ALL_FIXTURE").unwrap()).unwrap();
        let manifest = br#"{"roots":["set_all"],"exports":[{"name":"apply_to_rows","function":0}],"boundary":"checked_rust_scalars"}"#;
        let (unit, targets) = crate::compilation::compile_hosted_llbc_external(
            &input,
            manifest,
            br#"{"imports":{},"host_signatures":{}}"#,
        )
        .unwrap();
        assert!(targets.imports.is_empty());
        assert_eq!(targets.external.unwrap().roots, [ROOT]);
        let model = c::Value::External(c::ExternalHandle::new(
            c::ExternalType::Record {
                record: MODEL,
                access: RW,
            },
            0,
        ));
        let run = |host: &mut Reference, value| {
            unit.execute_with_host(
                ROOT,
                &[model.clone(), c::Value::Bool(value)],
                200,
                &mut unit.record_storage(),
                host,
            )
        };
        let mut host = Reference {
            values: [false, false],
            late_failure: true,
            trace: vec![],
        };
        assert!(
            matches!(run(&mut host,true), Err(c::ExecutionError::HostFailure {error, ..}) if error.message == "late read")
        );
        assert_eq!(host.values, [true, false]);
        host.late_failure = false;
        assert_eq!(run(&mut host, true), Ok(c::Value::Bool(true)));
        assert_eq!(host.values, [true, true]);
        host.trace.clear();
        assert_eq!(run(&mut host, true), Ok(c::Value::Bool(false)));
        assert!(host.trace.iter().all(|effect| effect != "set_all_write"));
        assert_eq!(run(&mut host, false), Ok(c::Value::Bool(true)));
        assert_eq!(host.values, [false, false]);
    }

    fn native_oracle() -> String {
        let dir = std::env::temp_dir().join(format!("llbc-set-all-native-{}", std::process::id()));
        fs::create_dir_all(&dir).unwrap();
        let file = dir.join("main.rs");
        let executable = dir.join("native");
        let fixture = PathBuf::from(env!("CARGO_MANIFEST_DIR"))
            .join("../tools/llbc_set_all_source_fixture.rs");
        let mut runner = format!("include!({fixture:?});\n");
        runner.push_str(r#"
            fn main() {
                for initial in [&[][..], &[false,true][..], &[true][..], &[false,false,false][..]] {
                    let mut collection=Collection {
                        entries:initial.iter().enumerate().map(|(key,&selected)|Entry{key:key as u32,selected}).collect(),
                    };
                    for next in [true,true,false,false,true] {
                        let changed=set_all(&mut collection,next);
                        let map:String=collection.entries.iter().map(|entry| if entry.selected {'1'} else {'0'}).collect();
                        println!("{changed}:{map}");
                    }
                }
            }
        "#);
        fs::write(&file, runner).unwrap();
        let compiler = std::env::var_os("RUSTC").unwrap_or_else(|| "rustc".into());
        let build = Command::new(compiler)
            .arg("--edition=2024")
            .arg(&file)
            .arg("-o")
            .arg(&executable)
            .output()
            .unwrap();
        assert!(
            build.status.success(),
            "{}",
            String::from_utf8_lossy(&build.stderr)
        );
        let output = Command::new(&executable).output().unwrap();
        assert!(output.status.success());
        String::from_utf8(output.stdout).unwrap()
    }

    #[test]
    #[ignore = "requires fresh Charon source from the scoped Rust fixture"]
    fn fresh_set_all_oxc_matches_native_on_both_pointer_profiles() {
        let path = std::env::var_os("LLBC_SET_ALL_FIXTURE").unwrap();
        let unit = build(&witness(&source(Path::new(&path))), false);
        let stdout=node(r#"
            let source = '';
            for await (const chunk of process.stdin) source += chunk;
            const {test_set_all:run} = await import('data:text/javascript,'+encodeURIComponent(source));
            let changed;
            globalThis.reportSetAll = value => {changed=value};
            for (const initial of [[],[false,true],[true],[false,false,false]]) {
                const collection={entries:initial.map((selected,key)=>({key,selected}))};
                for (const next of [true,true,false,false,true]) {
                    changed=undefined;
                    run(collection,Number(next));
                    console.log(changed+':'+collection.entries.map(row=>Number(row.selected)).join(''));
                }
            }
        "#,&compiled(&unit)).stdout;
        assert_eq!(String::from_utf8(stdout).unwrap(), native_oracle());
    }
}
