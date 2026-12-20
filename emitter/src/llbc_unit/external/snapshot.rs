//! Map original LLBC snapshot roles to the shared live Core layout.
use crate::{
    external_core::snapshot::Layout, llbc as l,
    scalar_core::vectors::bounded_map::live_snapshot::LiveSnapshot,
};
use core_ir as c;
use std::collections::BTreeMap;

impl Layout {
    pub(crate) fn from_source(
        source: &LiveSnapshot<'_>,
        records: &BTreeMap<l::Id, c::RecordId>,
    ) -> super::Result<Self> {
        let roles = source.roles();
        let get = |nominal| {
            records
                .get(&nominal)
                .copied()
                .ok_or("live snapshot requires its exact model, data row and result layouts")
        };
        Ok(Self {
            model: get(roles.model)?,
            row: get(roles.task)?,
            saved_row: get(roles.saved_task)?,
            snapshot: get(roles.snapshot)?,
            vector_field: roles.input.1,
            id_field: roles.row_fields[0].field,
            done_field: roles.row_fields[1].field,
            title_field: roles.row_fields[2].field,
            next_id_field: roles.next_id.field,
        })
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::external_core::{Effects, RO, U32, host, instruction, snapshot::lower};
    use backend_js::{CheckedExternalTargets, CheckedOwnedRecordImport};
    use std::{
        io::Write,
        process::{Command, Stdio},
    };

    const APP: c::RecordId = c::RecordId(0);
    const MODEL: c::RecordId = c::RecordId(1);
    const ROW: c::RecordId = c::RecordId(2);
    const SAVED_ROW: c::RecordId = c::RecordId(3);
    const SNAPSHOT: c::RecordId = c::RecordId(4);
    const ROOT: c::FunctionId = c::FunctionId(0);
    const SAVE: c::FunctionId = c::FunctionId(1);
    const HOST: c::HostCapabilityId = c::HostCapabilityId(0);

    fn schema(fields: &[(&str, c::Type)]) -> c::RecordLayout {
        c::RecordLayout {
            fields: fields
                .iter()
                .map(|&(name, ty)| c::RecordField {
                    name: name.into(),
                    ty,
                })
                .collect(),
        }
    }

    fn fixture_layout() -> Layout {
        Layout {
            model: MODEL,
            row: ROW,
            saved_row: SAVED_ROW,
            snapshot: SNAPSHOT,
            vector_field: 0,
            id_field: 0,
            done_field: 1,
            title_field: 2,
            next_id_field: 1,
        }
    }

    fn emitted(profile: c::PointerWidth, layout: Layout, version: u32) -> String {
        let mut capabilities = vec![c::HostCapability {
            name: "write".into(),
            parameters: vec![c::Type::Str, c::Type::Record(SNAPSHOT)],
            result: c::Type::Unit,
        }];
        let mut abi = c::ExternalAbi {
            roots: vec![ROOT],
            capabilities: vec![],
        };
        let save = lower(
            layout,
            "fixture",
            version,
            HOST,
            &mut Effects {
                function: SAVE,
                capabilities: &mut capabilities,
                abi: &mut abi,
            },
        );
        let input = c::Type::External(c::ExternalType::Record {
            record: APP,
            access: super::super::RW,
        });
        let capture = Effects {
            function: ROOT,
            capabilities: &mut capabilities,
            abi: &mut abi,
        }
        .add(
            "capture",
            c::ExternalEffect::CaptureRecord {
                record: APP,
                field: 0,
                parent_access: super::super::RW,
                access: RO,
            },
            &[input],
            save.parameters[0],
        );
        let driver = c::Function {
            parameters: vec![input],
            result: c::Type::Unit,
            blocks: vec![c::Block {
                parameters: vec![(c::ValueId(0), input)],
                instructions: vec![
                    host(1, capture, &[0]),
                    instruction(
                        2,
                        c::Operation::Call {
                            function: SAVE,
                            arguments: vec![c::ValueId(1)],
                        },
                    ),
                ],
                terminator: c::Terminator::Return(c::ValueId(2)),
            }],
        };
        let effects: Vec<_> = abi.capabilities.iter().map(|entry| entry.id).collect();
        let vector = |element| c::Type::Vector(c::VectorElement::Record(element));
        let unit = c::CompilationUnit::validate_with_external_hosts(
            vec![driver, save],
            vec![c::Export {
                name: "test_save".into(),
                function: ROOT,
            }],
            profile,
            vec![
                schema(&[("model", c::Type::Record(MODEL))]),
                schema(&[("tasks", vector(ROW)), ("next_id", U32)]),
                schema(&[
                    ("id", U32),
                    ("done", c::Type::Bool),
                    ("title", c::Type::String),
                ]),
                schema(&[
                    ("id", U32),
                    ("completed", c::Type::Bool),
                    ("title", c::Type::String),
                ]),
                schema(&[
                    ("version", U32),
                    ("next_id", U32),
                    ("rows", vector(SAVED_ROW)),
                ]),
            ],
            vec![],
            capabilities,
            abi,
        )
        .unwrap();
        backend_js::lower_unit_with_external_targets(
            &unit, &[],
            &[CheckedOwnedRecordImport {
                capability: HOST,
                specifier: "data:text/javascript,export function save(key,data){globalThis.checked(key,data)}",
                exported_name: "save",
            }],
            None,
            CheckedExternalTargets { roots: &[ROOT], effects: &effects },
        ).unwrap().source().to_owned()
    }

    #[test]
    #[ignore = "requires the pinned existing full TodoMVC Charon artifact"]
    fn unchanged_snapshot_roles_bind_into_core() {
        use crate::scalar_core::vectors::bounded_map::live_snapshot::certify;
        let file = std::env::var_os("LLBC_LIVE_SNAPSHOT_ACTUAL").unwrap();
        let source: l::Source = serde_json::from_slice(&std::fs::read(file).unwrap()).unwrap();
        let mut candidates = source
            .translated
            .fun_decls
            .iter()
            .flatten()
            .filter(|decl| {
                decl.item_meta.name.last().and_then(l::PathPart::ident) == Some("snapshot")
            })
            .filter_map(|decl| certify(&source, decl).ok());
        let original = candidates.next().expect("checked unchanged snapshot");
        assert!(candidates.next().is_none());
        let roles = original.roles();
        let records = BTreeMap::from([
            (roles.model, MODEL),
            (roles.task, ROW),
            (roles.saved_task, SAVED_ROW),
            (roles.snapshot, SNAPSHOT),
        ]);
        let layout = Layout::from_source(&original, &records).unwrap();
        assert!(Layout::from_source(&original, &BTreeMap::new()).is_err());
        assert_eq!(
            emitted(roles.pointer_width, layout, roles.version_value),
            emitted(roles.pointer_width, fixture_layout(), 1),
        );
    }

    #[test]
    fn snapshot_recaptures_live_index_and_hands_off_after_loop() {
        let node = r#"
            import assert from 'node:assert/strict';
            let source = '';
            for await (const chunk of process.stdin) source += chunk;
            const {test_save: save} = await import('data:text/javascript,' + encodeURIComponent(source));
            let seen;
            const log = [];
            const note = label => {log[log.length] = label;};
            const originalError = new Error('row getter failure');
            const pushError = new Error('push failure');
            globalThis.checked = (key, data) => {
                note('host');
                assert.equal(key, 'fixture');
                seen = data;
            };
            function input(mode) {
                let captures = 0;
                let nextIds = 0;
                const row = {
                    get id() {note('id'); return 0xffffffff;},
                    get done() {note('done'); return true;},
                    get title() {
                        note('title');
                        if (mode === 'throw') throw originalError;
                        return 'current row';
                    },
                };
                return {model: {
                    get tasks() {
                        ++captures;
                        if (captures === 1) return [];
                        note('capture' + captures);
                        if (captures === 3) {
                            return {
                                get length() {note('bounds'); return mode === 'short' ? 0 : 1;},
                                get 0() {note('index'); return row;},
                            };
                        }
                        return {get length() {note('header'); return '0.5';}};
                    },
                    get next_id() {
                        if (++nextIds <= 3) return 1;
                        note('next');
                        return 0xffffffff;
                    },
                }};
            }
            save(input());
            assert.deepEqual(seen, {
                version: 1, next_id: 0xffffffff,
                rows: [{id: 0xffffffff, completed: true, title: 'current row'}],
            });
            const full = ['capture2','header','capture3','bounds','index','id','done','title',
                          'capture4','header','next','host'];
            assert.deepEqual(log.splice(0), full);
            assert.throws(() => save(input('short')), {message:'Rust panic'});
            assert.deepEqual(log.splice(0), full.slice(0, 4));
            assert.throws(() => save(input('throw')), error => error === originalError);
            assert.deepEqual(log.splice(0), full.slice(0, 8));
            const originalPush = Array.prototype.push;
            let failure;
            try {
                Array.prototype.push = () => {throw pushError;};
                save(input());
            } catch (error) {
                failure = error;
            } finally {
                Array.prototype.push = originalPush;
            }
            assert.equal(failure, pushError);
            assert.deepEqual(log, full.slice(0, 8));
        "#;
        for profile in [c::PointerWidth::Bits32, c::PointerWidth::Bits64] {
            let mut child = Command::new("node")
                .args(["--input-type=module", "--eval", node])
                .stdin(Stdio::piped())
                .spawn()
                .unwrap();
            child
                .stdin
                .take()
                .unwrap()
                .write_all(emitted(profile, fixture_layout(), 1).as_bytes())
                .unwrap();
            assert!(child.wait().unwrap().success());
        }
    }
}
