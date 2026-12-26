//! Core bodies for the checked external removal and toggle schedules.
use super::{Effects, RO, RW, U32, edge, host, instruction, word};
type Result<T> = std::result::Result<T, String>;
use crate::{
    llbc as l,
    scalar_core::vectors::bounded_map::indexed_removal::{
        Clear,
        change::{Change, Wrapper},
    },
};
use core_ir as c;
use std::collections::BTreeMap;

const BOOL: c::Type = c::Type::Bool;

fn record(record: c::RecordId, access: c::RecordAccess) -> c::Type {
    c::Type::External(c::ExternalType::Record { record, access })
}

struct Search {
    model: c::Type,
    task: c::RecordId,
    row: c::Type,
    writable_row: c::Type,
    writable: c::Type,
    capture: c::HostCapabilityId,
    capture_write: c::HostCapabilityId,
    guard: c::HostCapabilityId,
    index: c::HostCapabilityId,
    remove: c::HostCapabilityId,
}

impl Search {
    fn bind(
        model: l::Id,
        task: l::Id,
        vector_field: usize,
        layouts: &BTreeMap<l::Id, c::RecordId>,
        effects: &mut Effects<'_>,
    ) -> Result<Self> {
        let nominal = |id| {
            layouts
                .get(&id)
                .copied()
                .ok_or("indexed removal requires its exact checked Model and Task layouts")
        };
        let model = nominal(model)?;
        let task = nominal(task)?;
        let model_ref = record(model, RW);
        let row = record(task, RO);
        let writable_row = record(task, RW);
        let vector = |access| {
            c::Type::External(c::ExternalType::Vector {
                element: task,
                access,
            })
        };
        let capture = effects.add(
            "capture",
            c::ExternalEffect::CaptureVector {
                record: model,
                field: vector_field,
                access: RO,
            },
            &[model_ref],
            vector(RO),
        );
        let writable = vector(RW);
        let capture_write = effects.add(
            "capture_write",
            c::ExternalEffect::CaptureVector {
                record: model,
                field: vector_field,
                access: RW,
            },
            &[model_ref],
            writable,
        );
        let guard = effects.add(
            "below_length",
            c::ExternalEffect::IndexU32BelowLength { element: task },
            &[vector(RO), U32],
            BOOL,
        );
        let index = effects.add(
            "index",
            c::ExternalEffect::IndexU32Record {
                element: task,
                access: RO,
            },
            &[vector(RO), U32],
            row,
        );
        let remove = effects.add(
            "remove",
            c::ExternalEffect::RemoveU32At { element: task },
            &[writable, U32],
            row,
        );
        Ok(Self {
            model: model_ref,
            task,
            row,
            writable_row,
            writable,
            capture,
            capture_write,
            guard,
            index,
            remove,
        })
    }

    fn boolean_observation(
        &self,
        field: usize,
        effects: &mut Effects<'_>,
    ) -> (c::HostCapabilityId, c::HostCapabilityId) {
        let observation = c::Type::External(c::ExternalType::DataObservation {
            record: self.task,
            field,
        });
        let read = effects.add(
            "read_done",
            c::ExternalEffect::ReadDataField {
                record: self.task,
                field,
                access: RO,
            },
            &[self.row],
            observation,
        );
        let truthy = effects.add(
            "truthy_done",
            c::ExternalEffect::TruthyBool {
                record: self.task,
                field,
            },
            &[observation],
            BOOL,
        );
        (read, truthy)
    }
}

fn literal(id: usize, v: bool) -> c::Instruction {
    instruction(id, c::Operation::Literal(c::Value::Bool(v)))
}

fn next_cursor(id: usize, cursor: usize, one: usize) -> c::Instruction {
    instruction(
        id,
        c::Operation::Binary {
            ty: c::UInt::U32,
            op: c::Arithmetic::Add,
            overflow: c::Overflow::Checked,
            left: c::ValueId(cursor),
            right: c::ValueId(one),
        },
    )
}

fn parameters<const N: usize>(ids: [usize; N], types: [c::Type; N]) -> Vec<(c::ValueId, c::Type)> {
    ids.into_iter().map(c::ValueId).zip(types).collect()
}

pub(crate) fn lower_clear(
    witness: &Clear,
    layouts: &BTreeMap<l::Id, c::RecordId>,
    effects: &mut Effects<'_>,
) -> Result<c::Function> {
    let search = Search::bind(
        witness.model,
        witness.task,
        witness.vector_field,
        layouts,
        effects,
    )?;
    let (read, truthy) = search.boolean_observation(witness.search.field, effects);
    let model = search.model;
    let frame = [model, BOOL, U32];
    Ok(c::Function {
        parameters: vec![model],
        result: BOOL,
        blocks: vec![
            c::Block {
                parameters: parameters([0], [model]),
                instructions: vec![literal(1, false), word(2, 0)],
                terminator: c::Terminator::Jump(edge(1, &[0, 1, 2])),
            },
            c::Block {
                parameters: parameters([3, 4, 5], frame),
                instructions: vec![
                    host(6, search.capture, &[3]),
                    host(7, search.guard, &[6, 5]),
                ],
                terminator: c::Terminator::Branch {
                    condition: c::ValueId(7),
                    yes: edge(2, &[3, 4, 5]),
                    no: edge(5, &[4]),
                },
            },
            c::Block {
                parameters: parameters([8, 9, 10], frame),
                instructions: vec![
                    host(11, search.capture, &[8]),
                    host(12, search.index, &[11, 10]),
                    host(13, read, &[12]),
                    host(14, truthy, &[13]),
                ],
                terminator: c::Terminator::Branch {
                    condition: c::ValueId(14),
                    yes: edge(3, &[8, 10]),
                    no: edge(4, &[8, 9, 10]),
                },
            },
            c::Block {
                parameters: parameters([15, 16], [model, U32]),
                instructions: vec![
                    host(17, search.capture_write, &[15]),
                    host(18, search.remove, &[17, 16]),
                    literal(19, true),
                ],
                // The next row has shifted to the same cursor.
                terminator: c::Terminator::Jump(edge(1, &[15, 19, 16])),
            },
            c::Block {
                parameters: parameters([20, 21, 22], frame),
                instructions: vec![word(23, 1), next_cursor(24, 22, 23)],
                terminator: c::Terminator::Jump(edge(1, &[20, 21, 24])),
            },
            c::Block {
                parameters: parameters([25], [BOOL]),
                instructions: vec![],
                terminator: c::Terminator::Return(c::ValueId(25)),
            },
        ],
    })
}

pub(crate) fn lower_change(
    witness: &Change,
    layouts: &BTreeMap<l::Id, c::RecordId>,
    id: c::Type,
    effects: &mut Effects<'_>,
) -> Result<c::Function> {
    if id != U32
        && !matches!(
            id,
            c::Type::External(c::ExternalType::U32Observation { .. })
        )
    {
        return Err(
            "indexed change requires a checked scalar or its original opaque field read".into(),
        );
    }
    let search = Search::bind(
        witness.model,
        witness.task,
        witness.vector_field,
        layouts,
        effects,
    )?;
    let task = search.task;
    let field = witness.search.field;
    let observation = c::Type::External(c::ExternalType::U32Observation {
        record: task,
        field,
    });
    let read_id = effects.add(
        "read_id",
        c::ExternalEffect::ReadU32Field {
            record: task,
            field,
            access: RO,
        },
        &[search.row],
        observation,
    );
    let same_id = effects.add(
        "same_id",
        c::ExternalEffect::CompareObservedU32 {
            op: c::Comparison::Equal,
        },
        &[observation, id],
        BOOL,
    );
    let (read, truthy) = search.boolean_observation(witness.toggle_field, effects);
    let index_write = effects.add(
        "index_write",
        c::ExternalEffect::IndexU32Record {
            element: task,
            access: RW,
        },
        &[search.writable, U32],
        search.writable_row,
    );
    let write = effects.add(
        "write_done",
        c::ExternalEffect::WriteDataField {
            record: task,
            field: witness.toggle_field,
        },
        &[search.writable_row, BOOL],
        c::Type::Unit,
    );
    let model = search.model;
    let frame = [model, id, BOOL, U32];
    Ok(c::Function {
        parameters: vec![model, id, BOOL],
        result: BOOL,
        blocks: vec![
            c::Block {
                parameters: parameters([0, 1, 2], [model, id, BOOL]),
                instructions: vec![word(3, 0)],
                terminator: c::Terminator::Jump(edge(1, &[0, 1, 2, 3])),
            },
            c::Block {
                parameters: parameters([4, 5, 6, 7], frame),
                instructions: vec![
                    host(8, search.capture, &[4]),
                    host(9, search.guard, &[8, 7]),
                ],
                terminator: c::Terminator::Branch {
                    condition: c::ValueId(9),
                    yes: edge(2, &[4, 5, 6, 7]),
                    no: edge(8, &[]),
                },
            },
            c::Block {
                parameters: parameters([10, 11, 12, 13], frame),
                instructions: vec![
                    host(14, search.capture, &[10]),
                    host(15, search.index, &[14, 13]),
                    host(16, read_id, &[15]),
                    host(17, same_id, &[16, 11]),
                ],
                terminator: c::Terminator::Branch {
                    condition: c::ValueId(17),
                    yes: edge(3, &[10, 12, 13]),
                    no: edge(6, &[10, 11, 12, 13]),
                },
            },
            c::Block {
                parameters: parameters([18, 19, 20], [model, BOOL, U32]),
                instructions: vec![],
                terminator: c::Terminator::Branch {
                    condition: c::ValueId(19),
                    yes: edge(4, &[18, 20]),
                    no: edge(5, &[18, 20]),
                },
            },
            c::Block {
                parameters: parameters([21, 22], [model, U32]),
                instructions: vec![
                    host(23, search.capture_write, &[21]),
                    host(24, search.remove, &[23, 22]),
                ],
                terminator: c::Terminator::Jump(edge(7, &[])),
            },
            c::Block {
                parameters: parameters([25, 26], [model, U32]),
                instructions: vec![
                    host(27, search.capture, &[25]),
                    host(28, search.index, &[27, 26]),
                    host(29, read, &[28]),
                    host(30, search.capture_write, &[25]),
                    host(31, index_write, &[30, 26]),
                    host(32, truthy, &[29]),
                    instruction(33, c::Operation::Not(c::ValueId(32))),
                    host(34, write, &[31, 33]),
                ],
                terminator: c::Terminator::Jump(edge(7, &[])),
            },
            c::Block {
                parameters: parameters([35, 36, 37, 38], frame),
                instructions: vec![word(39, 1), next_cursor(40, 38, 39)],
                terminator: c::Terminator::Jump(edge(1, &[35, 36, 37, 40])),
            },
            c::Block {
                parameters: vec![],
                instructions: vec![literal(41, true)],
                terminator: c::Terminator::Return(c::ValueId(41)),
            },
            c::Block {
                parameters: vec![],
                instructions: vec![literal(42, false)],
                terminator: c::Terminator::Return(c::ValueId(42)),
            },
        ],
    })
}

pub(crate) fn lower_wrapper(
    witness: &Wrapper,
    model: c::RecordId,
    change: c::FunctionId,
    id: c::Type,
) -> c::Function {
    let model = record(model, RW);
    c::Function {
        parameters: vec![model, id],
        result: BOOL,
        blocks: vec![c::Block {
            parameters: parameters([0, 1], [model, id]),
            instructions: vec![
                literal(2, witness.removes),
                instruction(
                    3,
                    c::Operation::Call {
                        function: change,
                        arguments: vec![c::ValueId(0), c::ValueId(1), c::ValueId(2)],
                    },
                ),
            ],
            terminator: c::Terminator::Return(c::ValueId(3)),
        }],
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::scalar_core::vectors::bounded_map::indexed_removal as source_check;
    use backend_js::{CheckedExternalTargets, HostImport};
    use std::{
        fs,
        io::Write,
        path::PathBuf,
        process::{Command, Stdio},
    };

    const MODEL: c::RecordId = c::RecordId(0);
    const ROW: c::RecordId = c::RecordId(1);
    const REPORT: c::HostCapabilityId = c::HostCapabilityId(0);
    const CLEAR: c::FunctionId = c::FunctionId(3);
    const CHANGE: c::FunctionId = c::FunctionId(4);
    const REMOVE: c::FunctionId = c::FunctionId(5);
    const TOGGLE: c::FunctionId = c::FunctionId(6);
    const ROOTS: [c::FunctionId; 3] = [c::FunctionId(0), c::FunctionId(1), c::FunctionId(2)];

    fn named(source: &l::Source, name: &str) -> l::Id {
        let mut entries = source
            .translated
            .fun_decls
            .iter()
            .flatten()
            .filter(|entry| {
                entry.item_meta.is_local
                    && !entry.item_meta.is_extern
                    && entry.item_meta.name.last().and_then(l::PathPart::ident) == Some(name)
            });
        let target = entries.next().unwrap().def_id;
        assert!(entries.next().is_none());
        target
    }
    fn driver(callee: c::FunctionId, args: Vec<c::Type>) -> c::Function {
        let arguments = (0..args.len()).map(c::ValueId).collect();
        let call = instruction(
            args.len(),
            c::Operation::Call {
                function: callee,
                arguments,
            },
        );
        let result = args.len() + 1;
        let report = host(result, REPORT, &[args.len()]);
        c::Function {
            parameters: args.clone(),
            result: c::Type::Unit,
            blocks: vec![c::Block {
                parameters: args
                    .into_iter()
                    .enumerate()
                    .map(|(id, ty)| (c::ValueId(id), ty))
                    .collect(),
                instructions: vec![call, report],
                terminator: c::Terminator::Return(c::ValueId(result)),
            }],
        }
    }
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
    fn build(source: &l::Source, actual: bool) -> c::CompilationUnit {
        let clear = source_check::clear(source, named(source, "clear_completed")).unwrap();
        let change = source_check::change::change(
            source,
            if actual { 115 } else { named(source, "change") },
        )
        .unwrap();
        let remove = source_check::change::wrapper(
            source,
            if actual { 117 } else { named(source, "remove") },
            &change,
            true,
        )
        .unwrap();
        let toggle =
            source_check::change::wrapper(source, named(source, "toggle"), &change, false).unwrap();
        assert_eq!((clear.model, clear.task), (change.model, change.task));
        let mapping = BTreeMap::from([(clear.model, MODEL), (clear.task, ROW)]);
        let mut hosts = vec![c::HostCapability {
            name: "observe".into(),
            parameters: vec![BOOL],
            result: c::Type::Unit,
        }];
        let mut abi = c::ExternalAbi {
            roots: ROOTS.to_vec(),
            capabilities: vec![],
        };
        let clear = lower_clear(
            &clear,
            &mapping,
            &mut Effects {
                function: CLEAR,
                capabilities: &mut hosts,
                abi: &mut abi,
            },
        )
        .unwrap();
        let change = lower_change(
            &change,
            &mapping,
            U32,
            &mut Effects {
                function: CHANGE,
                capabilities: &mut hosts,
                abi: &mut abi,
            },
        )
        .unwrap();
        let model = record(MODEL, RW);
        let vector = c::Type::Vector(c::VectorElement::Record(ROW));
        let (model_layout, enums) = if actual {
            (
                schema(&[
                    ("tasks", vector),
                    ("next_id", U32),
                    ("filter", c::Type::Enum(c::EnumId(0))),
                ]),
                vec![c::EnumLayout {
                    discriminants: vec![0, 1, 2],
                }],
            )
        } else {
            (schema(&[("tasks", vector)]), vec![])
        };
        c::CompilationUnit::validate_with_external_hosts(
            vec![
                driver(CLEAR, vec![model]),
                driver(REMOVE, vec![model, U32]),
                driver(TOGGLE, vec![model, U32]),
                clear,
                change,
                lower_wrapper(&remove, MODEL, CHANGE, U32),
                lower_wrapper(&toggle, MODEL, CHANGE, U32),
            ],
            ROOTS
                .into_iter()
                .zip(["clear", "remove", "toggle"])
                .map(|(function, name)| c::Export {
                    function,
                    name: name.into(),
                })
                .collect(),
            source.translated.pointer_width().unwrap(),
            vec![
                model_layout,
                schema(&[("id", U32), ("done", BOOL), ("title", c::Type::String)]),
            ],
            enums,
            hosts,
            abi,
        )
        .unwrap()
    }
    fn emit(unit: &c::CompilationUnit) -> String {
        let hosts = [HostImport {
            capability: REPORT,
            specifier: "data:text/javascript,export function observe(value){globalThis.removalResult(value)}",
            exported_name: "observe",
        }];
        let effects: Vec<_> = (1..unit.host_capabilities().len())
            .map(c::HostCapabilityId)
            .collect();
        backend_js::lower_unit_with_external_targets(
            unit,
            &hosts,
            &[],
            None,
            CheckedExternalTargets {
                roots: &ROOTS,
                effects: &effects,
            },
        )
        .unwrap()
        .source()
        .to_owned()
    }
    fn run_js(body: &str, emitted: &str) -> String {
        let mut run = Command::new("node")
            .args(["--input-type=module", "--eval", body])
            .stdin(Stdio::piped())
            .stdout(Stdio::piped())
            .stderr(Stdio::piped())
            .spawn()
            .unwrap();
        run.stdin
            .take()
            .unwrap()
            .write_all(emitted.as_bytes())
            .unwrap();
        let out = run.wait_with_output().unwrap();
        assert!(
            out.status.success(),
            "{}",
            String::from_utf8_lossy(&out.stderr)
        );
        String::from_utf8(out.stdout).unwrap()
    }
    fn read_source(env: &str) -> l::Source {
        serde_json::from_slice(&fs::read(std::env::var_os(env).unwrap()).unwrap()).unwrap()
    }

    #[test]
    #[ignore = "requires exact retained full LLBC and legacy TodoMVC output"]
    fn original_indexed_removal_matches_standalone_legacy_traces() {
        let unit = build(&read_source("LLBC_INDEXED_REMOVAL_ACTUAL"), true);
        let mut reference = Reference {
            committed: false,
            trace: vec![],
        };
        let model = c::Value::External(c::ExternalHandle::new(
            c::ExternalType::Record {
                record: MODEL,
                access: RW,
            },
            0,
        ));
        assert!(matches!(
            unit.execute_with_host(
                CLEAR,
                &[model],
                100,
                &mut unit.record_storage(),
                &mut reference
            ),
            Err(c::ExecutionError::HostFailure { .. })
        ));
        assert!(reference.committed);
        assert_eq!(
            reference.trace,
            [
                "capture",
                "below_length",
                "capture",
                "index",
                "read_done",
                "truthy_done",
                "capture_write",
                "remove",
                "capture",
                "below_length"
            ]
        );

        run_js(
            r#"
            import assert from "node:assert/strict";
            import {readFileSync} from "node:fs";
            import {pathToFileURL} from "node:url";
            let source = "";
            for await (const chunk of process.stdin) source += chunk;
            const data = code => "data:text/javascript," + encodeURIComponent(code);
            const candidate = await import(data(source));
            const saved = pathToFileURL(process.env.LLBC_INDEXED_REMOVAL_LEGACY);
            const oldText=readFileSync(saved,"utf8").replace(/from "(\.\/[^"]+)"/g,
                (_,path)=>"from "+JSON.stringify(new URL(path,saved).href));
            const reference = await import(data(oldText + "\nexport { $f_clear_completed as clear, $f_remove$117 as remove, $f_toggle as toggle };"));
            const cases = [
                ["clear", [], "", false, []],
                ["clear", [[2,false],[9,"truthy"],[8,true]], "", true, [[2,false]]],
                ["clear", [[9,true],[8,true]], "late-read", "same", [[8,true]]],
                ["clear", [[9,true]], "short-remove", "Rust panic", [[9,true]]],
                ["clear", [[9,true]], "removed-slot", "same", []],
                ["clear", [[9,true]], "method", "same", []],
                ["remove", [["9",false],[9,true]], "", true, [["9",false]]],
                ["remove", [[7,true]], "", false, [[7,true]]],
                ["remove", [[9,true]], "id", "same", [[9,true]]],
                ["remove", [["9",false],[9,true]], "removed-slot", "same", [["9",false]]],
                ["toggle", [[9,"false"]], "", true, [[9,false]]],
                ["remove", [[9,true]], "replace-vector", true, [[9,true]]],
                ["toggle", [[9,true]], "replace-row", true, [[9,true]]],
            ];
            function run([action,initial,mode,expected,remaining], compiled){
                let result, error, captures=0;
                let guard=compiled;
                const trace=[], marker={mode};
                const entry = ([key,done])=>({
                    key, flag:done,
                    get id(){ trace.push("id:"+key); if(mode==="id")throw marker; return key; },
                    get done(){ trace.push("done:"+key); if(mode==="late-read" && key===8)throw marker; return this.flag; },
                    set done(value){ trace.push("write:"+key+":"+value); this.flag=value; },
                });
                const old=initial.map(entry), replacement=[[71,true]].map(entry);
                const model={next_id:2,filter:0,get tasks(){
                    if(guard){guard=false;return [];}
                    const cap=captures++;
                    trace.push("capture:"+cap);
                    const data=mode==="replace-vector"&&cap===2||mode==="replace-row"&&cap===3 ? replacement : old;
                    const capture=new Proxy(data,{get(target,key,receiver){
                        if(key==="length"){
                            trace.push("length:"+cap);
                            return mode==="short-remove"&&cap===2 ? 0 : target.length;
                        }
                        if(key==="splice"){
                            trace.push("splice.get:"+cap);
                            return function(index,count){
                                assert.equal(this,capture);
                                assert.equal(count,1);
                                trace.push("splice.call:"+cap+":"+index);
                                const removed=target.splice(index,count);
                                if(mode==="method")throw marker;
                                return {get 0(){trace.push("result:"+cap);if(mode==="removed-slot")throw marker;return removed[0];}};
                            };
                        }
                        trace.push("index:"+cap+":"+key);
                        return Reflect.get(target,key,receiver);
                    }});
                    return capture;
                }};
                globalThis.removalResult=value=>{result=value;};
                try{
                    if(compiled)candidate[action](model,9);
                    else result=reference[action](model,9);
                } catch(caught){error=caught;}
                const outcome=error===marker?"same":error?.message??result;
                assert.equal(outcome,expected);
                const state=rows=>rows.map(row=>[row.key,row.flag]);
                assert.deepEqual(state(old),remaining);
                if(mode==="replace-vector")assert.deepEqual(state(replacement),[]);
                if(mode==="replace-row")assert.deepEqual(state(replacement),[[71,false]]);
                return {trace,outcome,remaining:state(old),replacement:state(replacement)};
            }
            for(const test of cases)assert.deepEqual(run(test,true),run(test,false),test);
        "#,
            &emit(&unit),
        );
    }

    struct Reference {
        committed: bool,
        trace: Vec<String>,
    }

    impl c::Host for Reference {
        fn call(
            &mut self,
            capability: &c::HostCapability,
            arguments: &[c::Value],
        ) -> std::result::Result<c::Value, c::HostFailure> {
            let name = capability.name.rsplit('/').next().unwrap();
            self.trace.push(name.into());
            let handle = |kind, token| c::Value::External(c::ExternalHandle::new(kind, token));
            Ok(match name {
                "capture" => handle(
                    c::ExternalType::Vector {
                        element: ROW,
                        access: RO,
                    },
                    11,
                ),
                "capture_write" => handle(
                    c::ExternalType::Vector {
                        element: ROW,
                        access: RW,
                    },
                    12,
                ),
                "below_length" => {
                    if self.committed {
                        return Err(c::HostFailure {
                            message: "later capture length".into(),
                        });
                    }
                    c::Value::Bool(true)
                }
                "index" => handle(
                    c::ExternalType::Record {
                        record: ROW,
                        access: RO,
                    },
                    13,
                ),
                "read_done" => handle(
                    c::ExternalType::DataObservation {
                        record: ROW,
                        field: 1,
                    },
                    14,
                ),
                "truthy_done" => c::Value::Bool(true),
                "remove" => {
                    assert_eq!(
                        arguments[1],
                        c::Value::UInt {
                            ty: c::UInt::U32,
                            value: 0
                        }
                    );
                    self.committed = true;
                    handle(
                        c::ExternalType::Record {
                            record: ROW,
                            access: RO,
                        },
                        13,
                    )
                }
                _ => panic!("unexpected effect {name}"),
            })
        }
    }

    fn native() -> String {
        let dir =
            std::env::temp_dir().join(format!("llbc-indexed-remove-native-{}", std::process::id()));
        fs::create_dir_all(&dir).unwrap();
        let file = dir.join("main.rs");
        let exe = dir.join("native");
        let fixture = PathBuf::from(env!("CARGO_MANIFEST_DIR"))
            .join("../tools/llbc_indexed_removal_source_fixture.rs");
        let code = format!(
            "include!({fixture:?});\n{}",
            r#"
            fn main(){
                for initial in [&[][..],&[(3,false),(9,true),(9,false),(7,true)][..],&[(9,false),(9,true)][..]]{
                    let mut input=Model{tasks:initial.iter().map(|&(id,done)|Task{id,done,title:id.to_string()}).collect()};
                    for (op,id) in [(0,0),(2,9),(1,9),(2,9),(0,0),(1,3)]{
                        let result=match op{0=>clear_completed(&mut input),1=>remove(&mut input,id),_=>toggle(&mut input,id)};
                        let out:Vec<_>=input.tasks.iter().map(|r|format!("{}-{}",r.id,u8::from(r.done))).collect();
                        println!("{result}:{}",out.join(","));
                    }
                }
            }
        "#
        );
        fs::write(&file, code).unwrap();
        let rustc = std::env::var_os("RUSTC").unwrap_or_else(|| "rustc".into());
        let build = Command::new(rustc)
            .arg("--edition=2024")
            .arg(&file)
            .arg("-o")
            .arg(&exe)
            .output()
            .unwrap();
        assert!(
            build.status.success(),
            "{}",
            String::from_utf8_lossy(&build.stderr)
        );
        let output = Command::new(exe).output().unwrap();
        assert!(output.status.success());
        String::from_utf8(output.stdout).unwrap()
    }

    #[test]
    #[ignore = "requires fresh Charon extraction of the indexed removal fixture"]
    fn fresh_indexed_removal_matches_native_histories() {
        let unit = build(&read_source("LLBC_INDEXED_REMOVAL_FIXTURE"), false);
        let actual = run_js(
            r#"
            let source="";
            for await(const part of process.stdin) source+=part;
            const api=await import("data:text/javascript,"+encodeURIComponent(source));
            let result;
            globalThis.removalResult=value=>{result=value;};
            for(const initial of [[],[[3,false],[9,true],[9,false],[7,true]],[[9,false],[9,true]]]){
                const model={tasks:initial.map(([id,done])=>({id,done,title:String(id)}))};
                for(const [action,id] of [["clear",0],["toggle",9],["remove",9],["toggle",9],["clear",0],["remove",3]]){
                    result=undefined;
                    if(action==="clear")api.clear(model);
                    else api[action](model,id);
                    console.log(result+":"+model.tasks.map(row=>row.id+"-"+Number(row.done)).join(","));
                }
            }
        "#,
            &emit(&unit),
        );
        assert_eq!(actual, native());
    }
}
