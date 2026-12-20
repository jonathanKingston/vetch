//! Join the actual private load and save at an owned model. The adapter is
//! test-only. It does not authorize copying a public live record.
use super::*;
use crate::llbc_unit::revised_todo_leaves_fixture::{data_url, inst};
use c::{FunctionId, Operation as Op, Value as V, ValueId as Id};

fn lower_pair(source: &l::Source) -> Result<(c::CompilationUnit, HostTargets, FunctionId)> {
    let hosts = crate::llbc_host_capabilities::resolve(source, &read("LLBC_REVISED_TODO_HOSTS"))?;
    let profile = source.translated.pointer_width()?;
    let writer = source
        .translated
        .fun_decls
        .iter()
        .flatten()
        .find(|f| {
            f.item_meta
                .name
                .iter()
                .map(l::PathPart::ident)
                .eq([Some("todomvc"), Some("save")])
        })
        .unwrap()
        .def_id;
    let out = lower_configured(
        source,
        &["load".into()],
        profile,
        &hosts,
        true,
        None,
        PrivateDependencies {
            callees: &[writer],
            hosts: &[],
        },
    )?;
    let save = out.calls[&writer].function;
    let (mut p, capabilities, targets) = out.into_artifacts();
    let adapter = FunctionId(p.functions.len());
    p.functions.push(c::Function {
        parameters: vec![],
        result: c::Type::Unit,
        blocks: vec![c::Block {
            parameters: vec![],
            instructions: vec![
                inst(
                    0,
                    Op::Call {
                        function: FunctionId(0),
                        arguments: vec![],
                    },
                ),
                inst(
                    1,
                    Op::RecordAllocate {
                        value: Id(0),
                        access: c::RecordAccess::ReadOnly,
                    },
                ),
                inst(
                    2,
                    Op::Call {
                        function: save,
                        arguments: vec![Id(1)],
                    },
                ),
            ],
            terminator: c::Terminator::Return(Id(2)),
        }],
    });
    let unit = c::CompilationUnit::validate_with_hosts(
        p.functions,
        vec![c::Export {
            name: "cycle".into(),
            function: adapter,
        }],
        c::Boundary::CheckedRustScalars,
        profile,
        p.records,
        p.enums,
        capabilities,
    )
    .map_err(|e| format!("{e:?}"))?;
    Ok((unit, targets, adapter))
}

struct Storage<'a> {
    input: &'a str,
    output: &'a str,
    calls: usize,
}
impl c::Host for Storage<'_> {
    fn call(
        &mut self,
        host: &c::HostCapability,
        args: &[V],
    ) -> std::result::Result<V, c::HostFailure> {
        let c::Type::Result(layout) = host.result else {
            panic!("expected checked host")
        };
        let word = |value| V::UInt {
            ty: c::UInt::U32,
            value,
        };
        let key = V::Str("todos-rust-llbc".into());
        let payload = match self.calls {
            0 | 2 => {
                assert!(args.is_empty());
                word(if self.calls == 0 { 37 } else { 51 })
            }
            1 => {
                assert_eq!(args, [word(37), key]);
                V::Option {
                    payload: c::OptionPayload::String,
                    value: Some(V::String(self.input.into()).into()),
                }
            }
            3 => {
                assert_eq!(args, [word(51), key, V::Str(self.output.into())]);
                V::Unit
            }
            _ => panic!("extra storage call"),
        };
        self.calls += 1;
        Ok(V::Result {
            layout,
            arm: c::ResultArm::Ok,
            payload: payload.into(),
        })
    }
}

#[test]
#[ignore = "requires revised LLBC, checked bindings and JSON_BUILD"]
fn checked_storage_roundtrip() {
    let source = serde_json::from_slice(&read("LLBC_REVISED_TODO")).unwrap();
    let (unit, targets, adapter) = lower_pair(&source).unwrap();
    let mut cases = [
        "", "{}", "null", r#"{"version":1,"next_id":9,"tasks":[]}"#,
        r#"{"version":2,"next_id":9,"tasks":[]}"#,
        r#"{"version":1,"next_id":4294967295,"tasks":[{"id":4294967294,"completed":true,"title":"last"}]}"#,
    ].map(str::to_owned).to_vec();
    for title in [
        "  text  ",
        "💡e\u{301}",
        "\0\u{1f}",
        "   ",
        "$&$1",
        "\n\t\r\"\\foo",
        "東京",
    ] {
        cases.push(format!(
            r#"{{"version":1,"next_id":8,"tasks":[{{"id":1,"completed":false,"title":{}}},{{"id":7,"completed":true,"title":"row"}}]}}"#,
            json!(title)
        ));
    }
    let expected = codec::native(&cases, false);
    for (input, output) in cases.iter().zip(&expected) {
        let mut host = Storage {
            input,
            output: output.as_deref().unwrap(),
            calls: 0,
        };
        assert_eq!(
            unit.execute_with_host(
                adapter,
                &[],
                2_000_000,
                &mut unit.record_storage(),
                &mut host
            )
            .unwrap(),
            V::Unit
        );
        assert_eq!(host.calls, 4);
    }
    let host = data_url(
        r#"
        export const dom_local_storage = () => incoming();
        export const dom_storage_get_item = (...args) => incoming(...args);
        export const dom_storage_set_item = (...args) => incoming(...args);
    "#,
    );
    let imports = targets
        .imports
        .iter()
        .map(|t| backend_js::HostImport {
            specifier: &host,
            capability: t.capability,
            exported_name: &t.exported_name,
        })
        .collect::<Vec<_>>();
    assert_eq!(imports.len(), 3);
    let generate = || backend_js::lower_unit_with_host_imports(&unit, &imports).unwrap();
    let module = generate();
    assert_eq!(module.source(), generate().source());
    let script = format!(
        "const code={}, cases={}, expected={};\n",
        json!(module.source()),
        json!(cases),
        json!(expected)
    );
    run_node(
        &(script
            + r#"
        import assert from 'node:assert/strict';
        const {cycle}=await import('data:text/javascript,'+encodeURIComponent(code));
        const failure={}, quota={err:{name:'QuotaExceededError'}}, key='todos-rust-llbc';
        function replay(i,access,write,mode='ok'){
            const history=[];
            globalThis.incoming=(...args)=>{
                history.push(args);
                const value=[{ok:37},{ok:{value:cases[i]}},access,write][history.length-1];
                if(value===failure)throw failure;
                return value;
            };
            if(mode==='throw')assert.throws(cycle,e=>e===failure);
            else if(mode==='bad')assert.throws(cycle,TypeError);
            else assert.equal(cycle(),undefined);
            const calls=[[],[37,key],[]];
            if(access.ok===51)calls.push([51,key,expected[i]]);
            assert.deepEqual(history,calls);
        }
        for(const i of cases.keys())replay(i,{ok:51},{ok:undefined});
        replay(6,{ok:0});replay(6,quota);replay(6,{ok:51},quota);
        replay(6,failure,null,'throw');replay(6,{ok:51},failure,'throw');
        for(const bad of [{ok:1},{err:{name:1}},{ok:undefined,err:{name:'bad'}},{}])
            replay(6,{ok:51},bad,'bad');
        console.log('Checked writer', cases.length, 'native cases, 5 availability/error/throw histories, 4 malformed outputs');
    "#),
    );
}

#[test]
#[ignore = "requires revised LLBC and host bindings"]
fn reject_forged_writer() {
    let mut input: l::Source = serde_json::from_slice(&read("LLBC_REVISED_TODO")).unwrap();
    let hosts =
        crate::llbc_host_capabilities::resolve(&input, &read("LLBC_REVISED_TODO_HOSTS")).unwrap();
    let position = input
        .translated
        .fun_decls
        .iter()
        .position(|f| {
            f.as_ref().is_some_and(|d| {
                // TodoMVC's free `save`, not js-dom's `CanvasRenderingContext2d::save`.
                d.item_meta.name.last().and_then(l::PathPart::ident) == Some("save")
                    && d.item_meta.name.iter().all(|part| part.ident().is_some())
            })
        })
        .unwrap();
    let d = input.translated.fun_decls[position].as_ref().unwrap();
    let id = d.def_id;
    let original = d.body.clone();
    let check = |source: &l::Source| {
        lower_configured(
            source,
            &[],
            source.translated.pointer_width().unwrap(),
            &hosts,
            true,
            None,
            PrivateDependencies {
                callees: &[id],
                hosts: &[],
            },
        )
        .map(|_| ())
    };
    check(&input).unwrap();
    for index in 0..16 {
        let mut body = original.clone();
        let arm=body["Structured"]["body"]["statements"][3]["kind"]["Switch"]["branches"][1]["statements"].as_array_mut().unwrap();
        match index {
            0..=3 => {
                let step = [12, 23, 29, 32][index];
                arm[step]["kind"]["Call"]["on_unwind"]["statements"]
                    .as_array_mut()
                    .unwrap()
                    .remove(0);
            }
            4..=5 => {
                let step = [15, 37][index - 4];
                arm[step]["kind"]["Drop"]["on_unwind"]["statements"]
                    .as_array_mut()
                    .unwrap()
                    .remove(0);
            }
            6..=8 => {
                arm.remove([15, 37, 41][index - 6]);
            }
            9 => {
                arm[12]["kind"]["Call"]["on_unwind"]["statements"][0]["kind"]["Drop"]["fn_ptr"]["kind"]
                    ["Fun"] = json!(id)
            }
            10 => arm[32]["kind"]["Call"]["call"]["args"]
                .as_array_mut()
                .unwrap()
                .swap(1, 2),
            11 => arm[32]["kind"]["Call"]["call"]["args"][2]["Move"]["kind"]["Local"] = json!(11),
            12 => {
                arm[30]["kind"]["Assign"][1]["Ref"]["ptr_metadata"]["Read"]["kind"]["Projection"]
                    [0]["kind"]["Local"] = json!(12)
            }
            13 => arm[15]["kind"]["Drop"]["kind"] = json!("Unconditional"),
            14 => arm.insert(32, arm[42].clone()),
            15 => {
                arm[29]["kind"]["Call"]["on_unwind"]["statements"][1]["kind"]["StorageDead"] =
                    json!(4)
            }
            _ => unreachable!(),
        }
        assert_ne!(body, original);
        input.translated.fun_decls[position].as_mut().unwrap().body = body;
        let err = check(&input).unwrap_err();
        let expected = match index {
            9 | 13 => "exact generated drop instantiation",
            10 | 11 => "String view must be consumed in its local readonly scope",
            12 => "string reborrow pointer metadata base/type mismatch",
            _ => "readonly writer requires exact live owner cleanup",
        };
        assert!(
            err.contains(expected),
            "writer mutation {index} returned {err}"
        );
    }
}
