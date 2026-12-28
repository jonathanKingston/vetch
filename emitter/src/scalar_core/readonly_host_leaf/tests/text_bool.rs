//! The retained DOM wrapper shapes and their checked private host calls.
use super::*;
use std::{
    io::Write,
    process::{Command, Stdio},
};

const WORD: c::Type = c::Type::UInt(c::UInt::U32);
const BOOL: c::Type = c::Type::Bool;
const TEXT: c::Type = c::Type::Str;
const UNIT: c::Type = c::Type::Unit;
const RECORD: c::RecordId = c::RecordId(0);
const READ_ONLY: c::RecordAccess = c::RecordAccess::ReadOnly;
const CASES: [(u32, bool, [&str; 2]); 3] = [
    (0, false, ["é", "e\u{301}"]),
    (u32::MAX, true, ["\0😀<>&\n", ""]),
    (17, true, ["same\0", "same\0"]),
];
const HOST_NAMES: &[&str] = &["set_pair", "set_flag", "read_text"];

fn inputs(field: usize, count: usize) -> Vec<Input> {
    std::iter::once(Input::ReceiverField(field))
        .chain((1..count).map(Input::Argument))
        .collect()
}

#[test]
#[ignore = "requires the retained TodoMVC LLBC and its approved host table"]
fn actual_readonly_text_and_bool_effects() {
    let input = read(std::env::var_os("LLBC_READONLY_LEAF_ACTUAL").unwrap());
    let source: l::Source = serde_json::from_value(input.clone()).unwrap();
    let bindings = fs::read(std::env::var_os("LLBC_READONLY_LEAF_BINDINGS").unwrap()).unwrap();
    for (name, declaration, host, count) in [
        ("set_attribute", 62, 38, 3),
        ("set_checked", 67, 43, 2),
        ("set_text", 55, 31, 2),
        ("set_value", 69, 45, 2),
    ] {
        assert_eq!(named(&source, name).def_id, declaration);
        assert_eq!(
            witness(&input, &bindings, name).unwrap(),
            Leaf {
                receiver: 6,
                host,
                arguments: inputs(0, count),
                static_text_argument: None,
                result: Output::Unit,
            }
        );
    }
}

pub(super) fn verify_fixture(input: &Value, target: &str) {
    let source: l::Source = serde_json::from_value(input.clone()).unwrap();
    let leaves = [
        ("forward_text_pair", HOST_NAMES[0], 3),
        ("forward_flag", HOST_NAMES[1], 2),
    ]
    .map(|(name, capability, arity)| {
        let leaf = witness(input, TEST_BINDINGS, name).unwrap();
        assert_eq!(leaf.host, named(&source, capability).def_id);
        assert_eq!(leaf.arguments, inputs(1, arity));
        assert_eq!(leaf.static_text_argument, None);
        assert_eq!(leaf.result, Output::Unit);
        leaf
    });
    assert_eq!(leaves[0].receiver, leaves[1].receiver);
    let statements = "/body/Structured/body/statements";
    let region_path = format!("{statements}/8/kind/Call/call/func/Regular/generics/regions");
    let borrow = |index| format!("{statements}/{index}/kind/Assign/1/Ref");
    let copy = format!("{statements}/5/kind/Assign/1/Use");
    let ordered = "readonly leaf must forward both text inputs in formal order";
    let regions = "readonly leaf text pair requires distinct ordered regions";
    let bool_operand = "readonly leaf requires exact primitive bool Copy operand";

    refuses(
        input,
        "notify",
        "readonly leaf type is unsupported",
        |decl| {
            decl["body"]["Structured"]["locals"]["locals"]
                .as_array_mut()
                .unwrap()
                .push(json!({"index":7000,"ty":{"Untagged":{"Scalar":"Bool"}}}));
        },
    );

    refuses(input, "forward_text_pair", ordered, |decl| {
        let left = decl.pointer(&borrow(5)).unwrap().clone();
        *decl.pointer_mut(&borrow(7)).unwrap() = left;
    });
    refuses(
        input,
        "forward_text_pair",
        "string reborrow pointer metadata base/type mismatch",
        |decl| {
            let meta = format!(
                "{}/ptr_metadata/Read/kind/Projection/0/kind/Local",
                borrow(7)
            );
            *decl.pointer_mut(&meta).unwrap() = json!(2);
        },
    );
    refuses(input, "forward_text_pair", regions, |decl| {
        let instances = decl.pointer_mut(&region_path).unwrap();
        instances[1] = instances[0].clone();
    });
    refuses(input, "forward_text_pair", regions, |decl| {
        decl.pointer_mut(&region_path)
            .unwrap()
            .as_array_mut()
            .unwrap()
            .swap(0, 1);
    });
    refuses(
        input,
        "forward_text_pair",
        "host call region out of scope",
        |decl| {
            decl.pointer_mut(&region_path).unwrap()[1] = json!({"Body":7000});
        },
    );
    refuses(input, "forward_text_pair", regions, |decl| {
        // Make the right reborrow local, its preparation and its move all
        // consistently claim the already live left reborrow's region.
        let region = json!({"Body":5});
        decl["body"]["Structured"]["locals"]["locals"][7]["ty"]["Untagged"]["Ref"][0] =
            region.clone();
        *decl
            .pointer_mut(&format!("{statements}/7/kind/Assign/0/ty/Untagged/Ref/0"))
            .unwrap() = region.clone();
        *decl
            .pointer_mut(&format!(
                "{statements}/8/kind/Call/call/args/2/Move/ty/Untagged/Ref/0"
            ))
            .unwrap() = region;
    });
    refuses(input, "forward_flag", bool_operand, |decl| {
        decl.pointer_mut(&copy).unwrap()[1] = json!("No");
    });
    refuses(input, "forward_flag", bool_operand, |decl| {
        let u32_copy = decl
            .pointer(&format!("{statements}/3/kind/Assign/1/Use/0/Copy/1"))
            .unwrap()
            .clone();
        decl.pointer_mut(&copy).unwrap()[0]["Copy"][1] = u32_copy;
    });
    let mut wrong_implementation = input.clone();
    let impl_id = method(&mut wrong_implementation, "forward_flag")
        .pointer(&copy)
        .unwrap()[0]["Copy"][1]["Untagged"]["kind"]["TraitImpl"]["id"]
        .clone();
    wrong_implementation["translated"]["trait_impls"]
        .as_array_mut()
        .unwrap()
        .iter_mut()
        .filter_map(|slot| slot.get_mut("Ok"))
        .find(|entry| entry["def_id"] == impl_id)
        .unwrap()["is_negative"] = json!(true);
    assert_eq!(
        witness(&wrong_implementation, TEST_BINDINGS, "forward_flag").unwrap_err(),
        "readonly leaf requires exact primitive bool Copy provenance"
    );

    let profile = if target == "wasm32" {
        c::PointerWidth::Bits32
    } else {
        c::PointerWidth::Bits64
    };
    let unit = compilation_unit(profile, &leaves);
    verify_core(&unit);
    verify_oxc(&unit);
}

fn word(value: u32) -> c::Value {
    c::Value::UInt {
        ty: c::UInt::U32,
        value: value.into(),
    }
}

fn caller() -> c::Function {
    let parameters = vec![WORD, BOOL];
    let mut instructions = vec![];
    let mut push = |operation| {
        let result = c::ValueId(parameters.len() + instructions.len());
        instructions.push(c::Instruction { result, operation });
        result
    };
    let tag = push(c::Operation::Literal(word(43)));
    let product = push(c::Operation::Record {
        record: RECORD,
        fields: vec![tag, c::ValueId(0)],
    });
    let receiver = push(c::Operation::RecordAllocate {
        value: product,
        access: READ_ONLY,
    });
    let [name, value] = [0, 1].map(|index| {
        let index = push(c::Operation::Literal(word(index)));
        let text = push(c::Operation::HostCall {
            capability: c::HostCapabilityId(2),
            arguments: vec![index],
        });
        push(c::Operation::StringAsStr(text))
    });
    push(c::Operation::Call {
        function: c::FunctionId(1),
        arguments: vec![receiver, name, value],
    });
    let out = push(c::Operation::Call {
        function: c::FunctionId(2),
        arguments: vec![receiver, c::ValueId(1)],
    });
    c::Function {
        result: UNIT,
        blocks: vec![c::Block {
            parameters: parameters
                .iter()
                .copied()
                .enumerate()
                .map(|(id, ty)| (c::ValueId(id), ty))
                .collect(),
            instructions,
            terminator: c::Terminator::Return(out),
        }],
        parameters,
    }
}

fn compilation_unit(profile: c::PointerWidth, leaves: &[Leaf; 2]) -> c::CompilationUnit {
    let layouts = vec![c::RecordLayout {
        fields: vec![
            c::RecordField {
                name: "tag".into(),
                ty: WORD,
            },
            c::RecordField {
                name: "raw".into(),
                ty: WORD,
            },
        ],
    }];
    let hosts: Vec<_> = HOST_NAMES
        .iter()
        .zip([
            (vec![WORD, TEXT, TEXT], UNIT),
            (vec![WORD, BOOL], UNIT),
            (vec![WORD], c::Type::String),
        ])
        .map(|(name, (parameters, result))| c::HostCapability {
            name: (*name).into(),
            parameters,
            result,
        })
        .collect();
    let records = RecordContext {
        shared_profile: Some(profile),
        ids: BTreeMap::from([(leaves[0].receiver, RECORD)]),
        layouts: layouts.clone(),
        host_signatures: leaves
            .iter()
            .zip(&hosts)
            .enumerate()
            .map(|(index, (leaf, host))| {
                (
                    leaf.host,
                    host_calls::HostSignature {
                        capability: c::HostCapabilityId(index),
                        parameters: host.parameters.clone(),
                        result: host.result,
                    },
                )
            })
            .collect(),
        ..RecordContext::default()
    };
    let mut functions = vec![caller()];
    for (index, (leaf, host)) in leaves.iter().zip(&hosts).enumerate() {
        let signature = CallSignature {
            function: c::FunctionId(index + 1),
            parameters: std::iter::once(c::Type::RecordRef {
                record: RECORD,
                access: READ_ONLY,
            })
            .chain(host.parameters.iter().skip(1).copied())
            .collect(),
            result: UNIT,
        };
        let lowered = lower(leaf, &signature, &records, &BTreeMap::new()).unwrap();
        assert_eq!(lowered.blocks[0].instructions.len(), 2);
        functions.push(lowered);
    }
    c::CompilationUnit::validate_with_hosts(
        functions,
        vec![c::Export {
            name: "run".into(),
            function: c::FunctionId(0),
        }],
        c::Boundary::CheckedRustScalars,
        profile,
        layouts,
        vec![],
        hosts,
    )
    .unwrap()
}

struct Host<'a> {
    text: [&'a str; 2],
    fail: Option<&'static str>,
    calls: Vec<(String, Vec<c::Value>)>,
}
impl c::Host for Host<'_> {
    fn call(
        &mut self,
        capability: &c::HostCapability,
        arguments: &[c::Value],
    ) -> std::result::Result<c::Value, c::HostFailure> {
        self.calls
            .push((capability.name.clone(), arguments.to_vec()));
        if self.fail == Some(capability.name.as_str()) {
            return Err(c::HostFailure {
                message: "original exception".into(),
            });
        }
        if let ("read_text", [c::Value::UInt { value, .. }]) = (capability.name.as_str(), arguments)
        {
            Ok(c::Value::String(self.text[*value as usize].into()))
        } else {
            Ok(c::Value::Unit)
        }
    }
}

fn verify_core(unit: &c::CompilationUnit) {
    for (raw, flag, text) in CASES {
        let expected = [
            ("read_text".into(), vec![word(0)]),
            ("read_text".into(), vec![word(1)]),
            (
                "set_pair".into(),
                vec![
                    word(raw),
                    c::Value::Str(text[0].into()),
                    c::Value::Str(text[1].into()),
                ],
            ),
            ("set_flag".into(), vec![word(raw), c::Value::Bool(flag)]),
        ];
        for fail in [None, Some("set_pair"), Some("set_flag")] {
            let mut host = Host {
                text,
                fail,
                calls: vec![],
            };
            let result = unit.execute_with_host(
                c::FunctionId(0),
                &[word(raw), c::Value::Bool(flag)],
                100,
                &mut unit.record_storage(),
                &mut host,
            );
            if let Some(fail) = fail {
                let host_id = HOST_NAMES.iter().position(|name| *name == fail).unwrap();
                assert_eq!(
                    result,
                    Err(c::ExecutionError::HostFailure {
                        capability: c::HostCapabilityId(host_id),
                        error: c::HostFailure {
                            message: "original exception".into()
                        }
                    })
                );
                assert_eq!(host.calls, expected[..3 + host_id]);
            } else {
                assert_eq!(result, Ok(c::Value::Unit));
                assert_eq!(host.calls, expected);
            }
        }
    }
}

fn verify_oxc(unit: &c::CompilationUnit) {
    let imports = [
        "data:text/javascript,export const set_pair=(...xs)=>globalThis.textEffects('set_pair',xs)",
        "data:text/javascript,export const set_flag=(...xs)=>globalThis.textEffects('set_flag',xs)",
        "data:text/javascript,export const read_text=(...xs)=>globalThis.textEffects('read_text',xs)",
    ].iter().zip(HOST_NAMES).enumerate().map(|(id,(specifier,exported_name))| backend_js::HostImport {
        capability: c::HostCapabilityId(id), specifier, exported_name,
    }).collect::<Vec<_>>();
    let js = backend_js::lower_unit_with_host_imports(unit, &imports).unwrap();
    let source = r#"
        import assert from 'node:assert/strict';
        let input='';
        for await(const bytes of process.stdin) input+=bytes;
        const {run}=await import('data:text/javascript,'+encodeURIComponent(input));
        const original=Object.freeze({});
        for (const [raw,flag,text] of JSON.parse(process.argv[1])) {
            const expected=[
                ['read_text',[0]], ['read_text',[1]],
                ['set_pair',[raw,...text]], ['set_flag',[raw,flag]],
            ];
            for (const fail of [null,'set_pair','set_flag']) {
                const trace=[];
                globalThis.textEffects=(name,values)=>{
                    trace.push([name,values]);
                    if(name===fail) throw original;
                    return name==='read_text' ? text[values[0]] : undefined;
                };
                assert.throws(()=>run(raw,1), TypeError);
                assert.deepEqual(trace,[]);
                if(fail===null) assert.equal(run(raw,flag),undefined);
                else assert.throws(()=>run(raw,flag),error=>error===original);
                assert.deepEqual(trace,expected.slice(0,fail==='set_pair'?3:4));
            }
        }
    "#;
    let mut child = Command::new("node")
        .args(["--input-type=module", "-e", source])
        .arg(serde_json::to_string(&CASES).unwrap())
        .stdin(Stdio::piped())
        .stderr(Stdio::piped())
        .spawn()
        .unwrap();
    child
        .stdin
        .take()
        .unwrap()
        .write_all(js.source().as_bytes())
        .unwrap();
    let output = child.wait_with_output().unwrap();
    assert!(
        output.status.success(),
        "{}",
        String::from_utf8_lossy(&output.stderr)
    );
}
