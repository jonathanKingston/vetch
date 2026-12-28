use backend_js::{LoweringError, OVERFLOW_TRAP, lower_checked_u32_add};
use core_ir::*;
use std::{
    fs,
    io::Write,
    path::PathBuf,
    process::{Command, Stdio},
    sync::atomic::{AtomicUsize, Ordering},
};
fn ty() -> Type {
    Type::UInt(UInt::U32)
}
fn id(n: usize) -> ValueId {
    ValueId(n)
}
fn int(value: u32) -> Value {
    Value::UInt {
        ty: UInt::U32,
        value: value.into(),
    }
}
fn instruction(result: usize, operation: Operation) -> Instruction {
    Instruction {
        result: id(result),
        operation,
    }
}
fn add(left: usize, right: usize) -> Operation {
    Operation::Binary {
        ty: UInt::U32,
        op: Arithmetic::Add,
        overflow: Overflow::Checked,
        left: id(left),
        right: id(right),
    }
}
fn raw() -> Function {
    Function {
        parameters: vec![ty(), ty()],
        result: ty(),
        blocks: vec![Block {
            parameters: vec![(id(71), ty()), (id(4), ty())],
            instructions: vec![instruction(900, add(71, 4))],
            terminator: Terminator::Return(id(900)),
        }],
    }
}
fn validated(function: Function) -> ValidatedFunction {
    function.validate(PointerWidth::Bits64).unwrap()
}

struct ModuleFile(PathBuf);
impl ModuleFile {
    fn new(source: &str) -> Self {
        static NEXT: AtomicUsize = AtomicUsize::new(0);
        let stamp = std::time::SystemTime::now()
            .duration_since(std::time::UNIX_EPOCH)
            .unwrap()
            .as_nanos();
        let dir = std::env::temp_dir().join(format!(
            "core-add-js-{}-{stamp}-{}",
            std::process::id(),
            NEXT.fetch_add(1, Ordering::Relaxed)
        ));
        fs::create_dir(&dir).unwrap();
        let path = dir.join("generated.mjs");
        fs::write(&path, source).unwrap();
        Self(path)
    }
    fn run(&self, script: &str, input: &str) -> String {
        let mut child = Command::new("node")
            .args(["--input-type=module", "--eval", script])
            .arg(&self.0)
            .stdin(Stdio::piped())
            .stdout(Stdio::piped())
            .stderr(Stdio::piped())
            .spawn()
            .unwrap();
        child
            .stdin
            .take()
            .unwrap()
            .write_all(input.as_bytes())
            .unwrap();
        let output = child.wait_with_output().unwrap();
        assert!(
            output.status.success(),
            "{}",
            String::from_utf8_lossy(&output.stderr)
        );
        String::from_utf8(output.stdout).unwrap()
    }
}
impl Drop for ModuleFile {
    fn drop(&mut self) {
        fs::remove_dir_all(self.0.parent().unwrap()).unwrap();
    }
}
const LOAD: &str = "import {pathToFileURL} from 'node:url'; const m=await import(pathToFileURL(process.argv[1]).href);";

#[test]
fn generated_helper_matches_core_native_and_bigint_across_full_u32_domain_samples() {
    let function = validated(raw());
    let output = lower_checked_u32_add(&function, "run").unwrap();
    assert!(output.scopes().unresolved.is_empty());
    assert_eq!(
        output
            .scopes()
            .bindings
            .iter()
            .filter(|b| b.name.contains("checkedAddU32"))
            .count(),
        1
    );
    assert!(output.source().contains(OVERFLOW_TRAP));
    let file = ModuleFile::new(output.source());
    assert!(
        Command::new("node")
            .arg("--check")
            .arg(&file.0)
            .status()
            .unwrap()
            .success()
    );
    let edges = [0, 1, 2, 255, 65535, 1 << 31, u32::MAX - 1, u32::MAX];
    let mut cases = vec![];
    for a in edges {
        for b in edges {
            cases.push((a, b));
        }
    }
    // Exact overflow frontier, not just random mostly-overflowing pairs.
    let mut seed = 0x0123_4567_u32;
    for _ in 0..4096 {
        seed ^= seed << 13;
        seed ^= seed >> 17;
        seed ^= seed << 5;
        let a = seed;
        cases.push((a, u32::MAX - a));
        if a > 0 {
            cases.push((a, u32::MAX - a + 1));
        }
        seed = seed.wrapping_mul(1664525).wrapping_add(1013904223);
        cases.push((a, seed));
    }
    let input: String = cases.iter().map(|(a, b)| format!("{a},{b}\n")).collect();
    let script = format!(
        "{LOAD} if(Object.keys(m).join(',')!=='run')throw Error('helper escaped'); let input='';for await(const chunk of process.stdin)input+=chunk;for(const line of input.trim().split('\\n')){{const [a,b]=line.split(',').map(Number);const exact=BigInt(a)+BigInt(b);let got;try{{got='ok:'+m.run(a,b)}}catch(e){{if(e!=='{OVERFLOW_TRAP}')throw e;got='overflow'}}const expected=exact>4294967295n?'overflow':'ok:'+exact;if(got!==expected)throw Error(line+':'+got);console.log(got)}}"
    );
    let results = file.run(&script, &input);
    let results: Vec<_> = results.lines().collect();
    assert_eq!(results.len(), cases.len());
    for ((a, b), result) in cases.into_iter().zip(results) {
        let native = a.checked_add(b);
        let core = function.execute(&[int(a), int(b)]);
        assert_eq!(
            core,
            native.map(int).ok_or(ExecutionError::Trap(Trap::Overflow))
        );
        assert_eq!(
            result,
            native.map_or_else(|| "overflow".into(), |n| format!("ok:{n}"))
        );
    }
}

#[test]
fn ordered_chained_additions_copies_and_literals_match_core() {
    let mut f = raw();
    f.blocks[0].instructions.extend([
        instruction(8, Operation::Literal(int(1))),
        instruction(20, Operation::Copy(id(900))),
        instruction(2, add(20, 8)),
    ]);
    f.blocks[0].terminator = Terminator::Return(id(2));
    let function = validated(f);
    let source = lower_checked_u32_add(&function, "run").unwrap();
    let helper = source
        .scopes()
        .bindings
        .iter()
        .find(|b| b.name.contains("checkedAddU32"))
        .unwrap();
    assert_eq!(helper.references.len(), 2);
    let file = ModuleFile::new(source.source());
    assert_eq!(file.run(&format!("{LOAD} console.log(m.run(20,21));for(const [a,b]of [[4294967295,1],[4294967294,1]]){{try{{m.run(a,b);throw Error('missing overflow')}}catch(e){{if(e!=='{OVERFLOW_TRAP}')throw e;console.log(e)}}}}"),""),format!("42\n{OVERFLOW_TRAP}\n{OVERFLOW_TRAP}\n"));
    assert_eq!(function.execute(&[int(20), int(21)]), Ok(int(42)));
    assert_eq!(
        function.execute(&[int(u32::MAX - 1), int(1)]),
        Err(ExecutionError::Trap(Trap::Overflow))
    );
}

#[test]
fn unused_addition_still_traps_and_helper_is_private() {
    let mut f = raw();
    f.blocks[0].terminator = Terminator::Return(id(71));
    let function = validated(f);
    let source = lower_checked_u32_add(&function, "run").unwrap();
    let file = ModuleFile::new(source.source());
    assert_eq!(file.run(&format!("{LOAD} console.log(m.run(20,22));try{{m.run(4294967295,1);throw Error('dead add removed')}}catch(e){{if(e!=='{OVERFLOW_TRAP}')throw e;console.log(e)}}"),""),format!("20\n{OVERFLOW_TRAP}\n"));
    assert_eq!(
        function.execute(&[int(u32::MAX), int(1)]),
        Err(ExecutionError::Trap(Trap::Overflow))
    );
}

#[test]
fn literal_only_and_parameter_return_need_no_helper_and_are_deterministic() {
    let mut f = raw();
    f.blocks[0].instructions.clear();
    f.blocks[0].terminator = Terminator::Return(id(71));
    let function = validated(f);
    let first = lower_checked_u32_add(&function, "run").unwrap();
    let second = lower_checked_u32_add(&function, "run").unwrap();
    assert_eq!(first.source(), second.source());
    assert!(!first.source().contains("checkedAddU32"));
    let file = ModuleFile::new(first.source());
    assert_eq!(
        file.run(
            &format!(
                "{LOAD} console.log(m.run(4294967295,0));console.log(Object.is(m.run(0,0),0));"
            ),
            ""
        ),
        "4294967295\ntrue\n"
    );
    let f = Function {
        parameters: vec![],
        result: ty(),
        blocks: vec![Block {
            parameters: vec![],
            instructions: vec![instruction(5, Operation::Literal(int(42)))],
            terminator: Terminator::Return(id(5)),
        }],
    };
    let source = lower_checked_u32_add(&validated(f), "run").unwrap();
    assert!(!source.source().contains("checkedAddU32"));
    let file = ModuleFile::new(source.source());
    assert_eq!(
        file.run(&format!("{LOAD}console.log(m.run());"), ""),
        "42\n"
    );
}

#[test]
fn unsupported_operations_are_refused_even_when_unused() {
    for operation in [
        Operation::Binary {
            ty: UInt::U32,
            op: Arithmetic::Add,
            overflow: Overflow::Wrapping,
            left: id(71),
            right: id(4),
        },
        Operation::Binary {
            ty: UInt::U32,
            op: Arithmetic::Sub,
            overflow: Overflow::Checked,
            left: id(71),
            right: id(4),
        },
        Operation::Binary {
            ty: UInt::U32,
            op: Arithmetic::Mul,
            overflow: Overflow::Checked,
            left: id(71),
            right: id(4),
        },
        Operation::Cast {
            value: id(71),
            target: UInt::U32,
        },
        Operation::Compare {
            ty: ty(),
            op: Comparison::Equal,
            left: id(71),
            right: id(4),
        },
        Operation::Literal(Value::UInt {
            ty: UInt::U8,
            value: 1,
        }),
    ] {
        let mut f = raw();
        f.blocks[0].instructions[0].operation = operation;
        f.blocks[0].terminator = Terminator::Return(id(71));
        assert_eq!(
            lower_checked_u32_add(&validated(f), "run").unwrap_err(),
            LoweringError::UnsupportedOperation(id(900))
        );
    }
}

#[test]
fn unsupported_control_and_signatures_are_refused() {
    let mut f = raw();
    f.blocks[0].terminator = Terminator::Trap(Trap::Explicit);
    assert_eq!(
        lower_checked_u32_add(&validated(f), "run").unwrap_err(),
        LoweringError::UnsupportedControlFlow
    );
    let mut f = raw();
    f.blocks.push(Block {
        parameters: vec![],
        instructions: vec![],
        terminator: Terminator::Trap(Trap::Explicit),
    });
    assert_eq!(
        lower_checked_u32_add(&validated(f), "run").unwrap_err(),
        LoweringError::UnsupportedControlFlow
    );
    for ty in [Type::Bool, Type::UInt(UInt::U8), Type::UInt(UInt::Usize)] {
        let f = Function {
            parameters: vec![ty],
            result: ty,
            blocks: vec![Block {
                parameters: vec![(id(0), ty)],
                instructions: vec![],
                terminator: Terminator::Return(id(0)),
            }],
        };
        assert_eq!(
            lower_checked_u32_add(&validated(f), "run").unwrap_err(),
            LoweringError::UnsupportedSignature
        );
    }
}

#[test]
fn export_injection_is_refused_without_any_raw_source_path() {
    let function = validated(raw());
    for name in ["run;globalThis.pwned=1", "a-b", "", "x\n"] {
        assert!(matches!(
            lower_checked_u32_add(&function, name),
            Err(LoweringError::Construction(_))
        ));
    }
}

#[test]
fn scalar_dag_preserves_branch_transfer_and_native_error_contract() {
    use backend_js::lower_scalar_private;
    let f = Function {
        parameters: vec![ty(), ty(), Type::Bool],
        result: ty(),
        blocks: vec![
            Block {
                parameters: vec![(id(0), ty()), (id(1), ty()), (id(2), Type::Bool)],
                instructions: vec![],
                terminator: Terminator::Branch {
                    condition: id(2),
                    yes: Edge {
                        target: BlockId(1),
                        arguments: vec![id(1), id(0)],
                    },
                    no: Edge {
                        target: BlockId(2),
                        arguments: vec![id(0), id(1)],
                    },
                },
            },
            Block {
                parameters: vec![(id(3), ty()), (id(4), ty())],
                instructions: vec![instruction(
                    5,
                    Operation::Binary {
                        ty: UInt::U32,
                        op: Arithmetic::Sub,
                        overflow: Overflow::Checked,
                        left: id(3),
                        right: id(4),
                    },
                )],
                terminator: Terminator::Return(id(5)),
            },
            Block {
                parameters: vec![(id(6), ty()), (id(7), ty())],
                instructions: vec![instruction(8, add(6, 7))],
                terminator: Terminator::Return(id(8)),
            },
        ],
    };
    let generated = lower_scalar_private(&validated(f)).unwrap();
    let source = format!(
        "{}\nexport {{ {} as run }};",
        generated.module.source(),
        generated.entry_name
    );
    let file = ModuleFile::new(&source);
    assert_eq!(file.run(&format!("{LOAD}console.log(m.run(2,9,true));console.log(m.run(2,9,false));for(const args of [[9,2,true],[4294967295,1,false]]){{try{{m.run(...args);throw 7}}catch(e){{console.log(e instanceof Error);console.log(e.message)}}}}"),""),"7\n11\ntrue\nRust panic\ntrue\nRust panic\n");
}

#[test]
fn complete_unit_guards_aliases_multiple_signatures_and_ownership() {
    let boolean = validated(Function {
        parameters: vec![Type::Bool, ty()],
        result: Type::Bool,
        blocks: vec![Block {
            parameters: vec![(id(0), Type::Bool), (id(1), ty())],
            instructions: vec![],
            terminator: Terminator::Return(id(0)),
        }],
    });
    let constant = validated(Function {
        parameters: vec![],
        result: ty(),
        blocks: vec![Block {
            parameters: vec![],
            instructions: vec![instruction(0, Operation::Literal(int(42)))],
            terminator: Terminator::Return(id(0)),
        }],
    });
    let unit = CompilationUnit::new(
        vec![validated(raw()), boolean, constant],
        vec![
            Export {
                name: "sum".into(),
                function: FunctionId(0),
            },
            Export {
                name: "alias".into(),
                function: FunctionId(0),
            },
            Export {
                name: "flag".into(),
                function: FunctionId(1),
            },
            Export {
                name: "answer".into(),
                function: FunctionId(2),
            },
        ],
        Boundary::CheckedRustScalars,
    )
    .unwrap();
    let generated = backend_js::lower_unit(&unit).unwrap();
    assert_eq!(
        generated.source(),
        backend_js::lower_unit(&unit).unwrap().source()
    );
    assert_eq!(
        generated.scopes().unresolved,
        vec!["Error", "Number", "RangeError", "TypeError"]
    );
    let file = ModuleFile::new(generated.source());
    assert_eq!(file.run(&format!(r#"{LOAD}
      import assert from 'node:assert/strict';
      assert.equal(m.sum(2,3),5);assert.equal(m.alias(2,3),5);
      assert.equal(m.answer(),42);assert.equal(m.answer('ignored'),42);assert.equal(m.sum(2,3,'ignored'),5);assert.throws(()=>m.sum(1),RangeError);assert.throws(()=>m.flag(),TypeError);assert.equal(m.flag(true,4294967295),true);
      for(const n of [-1,2**32,NaN,Infinity,1.5,1n,'1',null,undefined,{{}}])assert.throws(()=>m.sum(n,1),RangeError);
      for(const b of [0,1,'true',null,undefined,{{}}])assert.throws(()=>m.flag(b,1),TypeError);
      let hooks=0;const hostile={{[Symbol.toPrimitive](){{hooks++;return 1}}}};
      assert.throws(()=>m.sum(hostile,1),RangeError);assert.equal(hooks,0);
      assert.throws(()=>m.sum(4294967295,1),e=>e instanceof Error&&e.message==='Rust panic');
      assert.ok(Object.is(m.sum(-0,-0),-0));
      console.log('unit pass');
    "#),""),"unit pass\n");
}
#[test]
fn unit_exports_and_target_admission_refuse_invalid_inputs() {
    assert!(CompilationUnit::new(vec![], vec![], Boundary::CheckedRustScalars).is_err());
    assert!(
        CompilationUnit::new(
            vec![validated(raw())],
            vec![Export {
                name: "x".into(),
                function: FunctionId(9)
            }],
            Boundary::CheckedRustScalars
        )
        .is_err()
    );
    assert!(
        CompilationUnit::new(
            vec![validated(raw())],
            vec![
                Export {
                    name: "x".into(),
                    function: FunctionId(0)
                },
                Export {
                    name: "x".into(),
                    function: FunctionId(0)
                }
            ],
            Boundary::CheckedRustScalars
        )
        .is_err()
    );
    let unit = CompilationUnit::new(
        vec![validated(raw())],
        vec![Export {
            name: "x;bad()".into(),
            function: FunctionId(0),
        }],
        Boundary::CheckedRustScalars,
    )
    .unwrap();
    assert!(backend_js::lower_unit(&unit).is_err());
}

#[test]
fn unit_result_keeps_public_checks_for_unused_arguments() {
    let f = validated(Function {
        parameters: vec![ty()],
        result: Type::Unit,
        blocks: vec![Block {
            parameters: vec![(id(0), ty())],
            instructions: vec![instruction(1, Operation::Literal(Value::Unit))],
            terminator: Terminator::Return(id(1)),
        }],
    });
    let mut boolean = f.ir().clone();
    boolean.parameters[0] = Type::Bool;
    boolean.blocks[0].parameters[0].1 = Type::Bool;
    let unit = CompilationUnit::new(
        vec![f, validated(boolean)],
        vec![
            Export {
                name: "ignore".into(),
                function: FunctionId(0),
            },
            Export {
                name: "flag".into(),
                function: FunctionId(1),
            },
        ],
        Boundary::CheckedRustScalars,
    )
    .unwrap();
    let module = backend_js::lower_unit(&unit).unwrap();
    let file = ModuleFile::new(module.source());
    let script = "import{pathToFileURL}from'node:url';import assert from'node:assert/strict';const m=await import(pathToFileURL(process.argv[1]));for(const n of [0,-0,1,4294967295])assert.equal(m.ignore(n),undefined);let touched=0;const hostile={valueOf(){touched++;return 1}};for(const v of [undefined,null,true,'1',1n,NaN,Infinity,-1,4294967296,hostile])assert.throws(()=>m.ignore(v),RangeError);assert.equal(touched,0);assert.equal(m.ignore(1,hostile),undefined);for(const b of [false,true])assert.equal(m.flag(b),undefined);for(const v of [0,'true',undefined,null,hostile])assert.throws(()=>m.flag(v),TypeError);assert.equal(touched,0);console.log('unit guards pass');";
    assert_eq!(file.run(script, ""), "unit guards pass\n");
}

#[path = "../../core-ir/tests/support/calls.rs"]
mod call_fixtures;
fn call_unit(functions: Vec<Function>, exports: &[(&str, usize)]) -> CompilationUnit {
    CompilationUnit::validate(
        functions,
        exports
            .iter()
            .map(|(name, id)| Export {
                name: (*name).into(),
                function: FunctionId(*id),
            })
            .collect(),
        Boundary::CheckedRustScalars,
        PointerWidth::Bits64,
    )
    .unwrap()
}
#[test]
fn recursive_paths_use_forward_continuations_without_extra_js_frames() {
    for (functions, exports) in [
        (call_fixtures::triangular(), vec![("tri", 0)]),
        (call_fixtures::parity(), vec![("even", 0), ("odd", 1)]),
    ] {
        let unit = call_unit(functions, &exports);
        let generated = backend_js::lower_unit(&unit).unwrap();
        let inlined = backend_js::lower_closed_calls(&unit).unwrap();
        assert_eq!(generated.source(), inlined.source());
        assert!(!generated.source().contains("_block("));
    }
}

#[test]
fn closed_calls_match_native_rust_and_preserve_error_order_and_frames() {
    let fixtures = [
        (call_fixtures::chain(), vec![("run", 0)]),
        (call_fixtures::triangular(), vec![("tri", 0)]),
        (call_fixtures::parity(), vec![("even", 0), ("odd", 1)]),
    ];
    let mut cases = vec![];
    for a in [0u32, 1, 7, 0x80000000, u32::MAX] {
        for b in [0u32, 1, 9, 0x80000000, u32::MAX] {
            cases.push(format!("run {a} {b}"));
        }
    }
    for n in [0u32, 1, 2, 7, 31, 100] {
        cases.push(format!("tri {n}"));
    }
    for n in 0..32 {
        cases.push(format!("even {n}"));
        cases.push(format!("odd {n}"));
    }
    let fixture = std::path::Path::new(env!("CARGO_MANIFEST_DIR"))
        .join("../../tools/call_frontend_fixture.rs")
        .canonicalize()
        .unwrap();
    let source = format!("#[path={fixture:?}] mod fixture;\n")
        + r#"use std::io::{self,BufRead};fn main(){std::panic::set_hook(Box::new(|_|{}));for line in io::stdin().lock().lines(){let line=line.unwrap();let p:Vec<_>=line.split_whitespace().collect();let n=p[1].parse().unwrap();let value=std::panic::catch_unwind(||match p[0]{"run"=>fixture::calculate(n,p[2].parse().unwrap()).to_string(),"tri"=>fixture::triangular(n).to_string(),"even"=>fixture::even(n).to_string(),_=>fixture::odd(n).to_string()}).unwrap_or_else(|_|"panic".into());println!("{value}");}}"#;

    let temporary = ModuleFile::new("");
    let folder = temporary.0.parent().unwrap();
    let rust = folder.join("native.rs");
    let binary = folder.join("native");
    fs::write(&rust, source).unwrap();
    let result = Command::new("rustc")
        .args(["--edition=2024", "-C", "overflow-checks=on"])
        .arg(&rust)
        .arg("-o")
        .arg(&binary)
        .output()
        .unwrap();
    assert!(
        result.status.success(),
        "{}",
        String::from_utf8_lossy(&result.stderr)
    );
    let mut native = Command::new(binary)
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .spawn()
        .unwrap();
    native
        .stdin
        .take()
        .unwrap()
        .write_all(cases.join("\n").as_bytes())
        .unwrap();
    let output = native.wait_with_output().unwrap();
    assert!(output.status.success());
    let expected = String::from_utf8(output.stdout).unwrap();
    let rows: Vec<_> = expected.lines().collect();
    assert_eq!(rows.len(), cases.len());
    for (functions, exports) in fixtures {
        let unit = call_unit(functions, &exports);
        let generated = backend_js::lower_unit(&unit).unwrap();
        let file = ModuleFile::new(generated.source());
        let mut input = String::new();
        for (case, expected) in cases.iter().zip(&rows) {
            let parts: Vec<_> = case.split_whitespace().collect();
            let Some((_, index)) = exports.iter().find(|(name, _)| *name == parts[0]) else {
                continue;
            };
            let args: Vec<_> = parts[1..]
                .iter()
                .map(|s| Value::UInt {
                    ty: UInt::U32,
                    value: s.parse().unwrap(),
                })
                .collect();
            let interpreted = unit.execute(FunctionId(*index), &args, 10000);
            let observed = match interpreted {
                Ok(Value::UInt { value, .. }) => value.to_string(),
                Ok(Value::Bool(b)) => b.to_string(),
                Err(ExecutionError::Trap(_)) => "panic".into(),
                other => panic!("unexpected result {other:?}"),
            };
            assert_eq!(&observed, expected, "{case}");
            input.push_str(&format!("{case}|{expected}\n"));
        }
        let script = "import{pathToFileURL}from'node:url';import assert from'node:assert/strict';const m=await import(pathToFileURL(process.argv[1]));let input='';for await(const chunk of process.stdin)input+=chunk;for(const row of input.trim().split('\\n')){const[call,expected]=row.split('|');const[name,...args]=call.split(' ');if(expected==='panic'){assert.throws(()=>m[name](...args.map(Number)),e=>e.constructor===Error&&e.message==='Rust panic',row)}else{const v=m[name](...args.map(Number));assert.equal(typeof v,expected==='true'||expected==='false'?'boolean':'number',row);assert.equal(String(v),expected,row)}}console.log('calls pass');";
        assert_eq!(file.run(script, &input), "calls pass\n");
        assert!(backend_js::lower_scalar_private(&unit.functions()[0]).is_err());
        assert!(lower_checked_u32_add(&unit.functions()[0], "run").is_err());
    }
}
#[test]
fn call_admission_and_copy_boundaries_stay_conservative() {
    let wide = call_unit(call_fixtures::usize_call(), &[("run", 0)]);
    let module = backend_js::lower_unit(&wide).unwrap();
    let file = ModuleFile::new(module.source());
    assert_eq!(
        file.run(
            &format!("{LOAD}console.log(m.run(18446744073709551615n));console.log(m.run(1n));"),
            ""
        ),
        "18446744073709551615n\n1\n"
    );
    let infinite = call_unit(call_fixtures::endless(), &[("run", 0)]);
    let source = backend_js::lower_unit(&infinite).unwrap();
    assert!(!source.source().contains("StepLimit"));
    let mut identity = call_fixtures::usize_call();
    for f in &mut identity {
        f.parameters[0] = ty();
        f.result = ty();
        f.blocks[0].parameters[0].1 = ty();
    }
    let unit = call_unit(identity, &[("run", 0)]);
    let file = ModuleFile::new(backend_js::lower_unit(&unit).unwrap().source());
    let script = "import{pathToFileURL}from'node:url';import assert from'node:assert/strict';const m=await import(pathToFileURL(process.argv[1]));assert.ok(Object.is(m.run(-0),-0));assert.equal(m.run(4294967295),4294967295);let touched=0;const object={valueOf(){touched++;return 1}};assert.throws(()=>m.run(object),RangeError);assert.equal(touched,0);assert.throws(()=>m.run(1n),RangeError);assert.equal(m.run(2,object),2);assert.equal(touched,0);console.log('boundaries pass');";
    assert_eq!(file.run(script, ""), "boundaries pass\n");
}

#[path = "../../core-ir/tests/support/records.rs"]
mod record_fixtures;
#[test]
fn record_values_copy_on_public_return_and_never_mutate_saved_snapshots() {
    let unit = record_fixtures::unit();
    let generated = backend_js::lower_unit(&unit).unwrap();
    let file = ModuleFile::new(generated.source());
    let script = r#"import assert from'node:assert/strict';import{pathToFileURL}from'node:url';const m=await import(pathToFileURL(process.argv[1]));
for(const n of [0,1,7,0x80000000,0xfffffffe])for(const enabled of [false,true]){
 const r=m.snapshot(n,enabled);assert.deepEqual(r,{before:{count:n,enabled},after:{count:n+1,enabled},alias:{count:n,enabled},observed:n+1});
 assert.notEqual(r.before,r.alias);r.before.count=99;assert.equal(r.alias.count,n);assert.equal(r.after.count,n+1);assert.equal(m.snapshot(n,enabled).before.count,n);
}
assert.deepEqual(m.empty(),{});assert.notEqual(m.empty(),m.empty());
const z=m.snapshot(-0,true);assert(Object.is(z.before.count,-0));assert(Object.is(z.alias.count,-0));assert.equal(z.after.count,1);
assert.throws(()=>m.snapshot(4294967295,false),e=>e.constructor===Error&&e.message==='Rust panic');
let touched=0;const hostile={valueOf(){touched++;return 1}};assert.throws(()=>m.snapshot(hostile,true),RangeError);assert.throws(()=>m.snapshot(1,hostile),TypeError);assert.equal(touched,0);assert.deepEqual(Object.keys(m).sort(),['empty','snapshot']);console.log('record snapshots pass');"#;
    assert_eq!(file.run(script, ""), "record snapshots pass\n");
    assert!(backend_js::lower_scalar_private(&unit.functions()[0]).is_err());
    let mut functions = record_fixtures::functions();
    functions[2].parameters = vec![Type::Record(RecordId(2))];
    functions[2].blocks[0].parameters = vec![(id(1), Type::Record(RecordId(2)))];
    let unit = CompilationUnit::validate_with_records(
        functions,
        vec![Export {
            name: "run".into(),
            function: FunctionId(2),
        }],
        Boundary::CheckedRustScalars,
        PointerWidth::Bits64,
        record_fixtures::layouts(),
    )
    .unwrap();
    assert!(matches!(
        backend_js::lower_unit(&unit),
        Err(LoweringError::UnsupportedSignature)
    ));
}

#[test]
fn record_only_units_convert_without_calls_and_accept_unsigned_layouts() {
    let empty = record_fixtures::functions().remove(2);
    let unit = CompilationUnit::validate_with_records(
        vec![empty.clone()],
        vec![Export {
            name: "empty".into(),
            function: FunctionId(0),
        }],
        Boundary::CheckedRustScalars,
        PointerWidth::Bits64,
        record_fixtures::layouts(),
    )
    .unwrap();
    let module = backend_js::lower_unit(&unit).unwrap();
    let file = ModuleFile::new(module.source());
    assert_eq!(file.run("import{pathToFileURL}from'node:url';const m=await import(pathToFileURL(process.argv[1]));if(JSON.stringify(m.empty())!=='{}')throw Error('empty');console.log('empty pass');",""),"empty pass\n");
    let mut layouts = record_fixtures::layouts();
    layouts.push(RecordLayout {
        fields: vec![RecordField {
            name: "wide".into(),
            ty: Type::UInt(UInt::Usize),
        }],
    });
    let unit = CompilationUnit::validate_with_records(
        vec![empty],
        vec![Export {
            name: "empty".into(),
            function: FunctionId(0),
        }],
        Boundary::CheckedRustScalars,
        PointerWidth::Bits64,
        layouts,
    )
    .unwrap();
    assert!(backend_js::lower_unit(&unit).is_ok());
}

#[test]
fn private_kernel_export_aliases_accept_keywords() {
    let function = validated(raw());
    for name in ["return", "default", "class", "await", "eval", "arguments"] {
        let module = lower_checked_u32_add(&function, name).unwrap();
        let file = ModuleFile::new(module.source());
        let script = format!(
            "{LOAD} if (m[{name:?}](1, 2) !== 3) throw Error('alias result'); if (Object.keys(m).length !== 1) throw Error('private helper leaked');"
        );
        file.run(&script, "");
    }
}

#[path = "../../core-ir/tests/support/cycles.rs"]
mod cycle_fixtures;
#[test]
fn cyclic_dispatch_is_stack_safe_and_preserves_carried_values_and_boundaries() {
    let unit = cycle_fixtures::unit();
    let module = backend_js::lower_unit(&unit).unwrap();
    assert!(module.source().contains("while (true)"));
    assert!(!module.source().contains("StepLimit"));
    let file = ModuleFile::new(module.source());
    let checks =
        include_str!("../../../tools/core_cycle_checks.mjs").replace("export function", "function");
    let script = format!("{LOAD}\n{checks}\ncheckCycles(m); console.log('cycles pass');");
    assert_eq!(file.run(&script, ""), "cycles pass\n");
    // Standalone lowering shares exactly the same cyclic construction path.
    let function = validated(cycle_fixtures::functions().remove(0));
    let private = backend_js::lower_scalar_private(&function).unwrap();
    assert!(private.module.source().contains("while (true)"));
}

#[test]
fn dispatch_preserves_cycles_fanout_and_leading_payloads() {
    let params = |ids: &[usize]| ids.iter().map(|&i| (id(i), ty())).collect();
    let edge = |target, args: &[usize]| Edge {
        target: BlockId(target),
        arguments: args.iter().copied().map(id).collect(),
    };
    // [a,b,c] -> [b,c,a,a] -> [c,b,c,a,a]. The payload write to slot 0
    // must not clobber b, and ValueIds do not coincide with slot numbers.
    let project = |output: usize| Function {
        parameters: vec![ty(); 3],
        result: ty(),
        blocks: vec![
            Block {
                parameters: params(&[8, 5, 3]),
                instructions: vec![],
                terminator: Terminator::Jump(edge(2, &[5, 3, 8, 8])),
            },
            Block {
                parameters: params(&[10, 11, 12, 13, 14]),
                instructions: vec![],
                terminator: Terminator::Return(id(10 + output)),
            },
            Block {
                parameters: params(&[20, 21, 22, 23]),
                instructions: vec![instruction(24, Operation::OptionSome(id(21)))],
                terminator: Terminator::MatchOptionalRecord {
                    option: id(24),
                    some: edge(1, &[20, 21, 22, 23]),
                    none: edge(1, &[20, 21, 22, 23, 20]),
                },
            },
        ],
    };
    let unit = call_unit(
        (0..5).map(project).collect(),
        &[("a", 0), ("b", 1), ("c", 2), ("d", 3), ("e", 4)],
    );
    let output = backend_js::lower_unit(&unit).unwrap();
    assert_eq!(
        output.source(),
        backend_js::lower_unit(&unit).unwrap().source()
    );
    assert_eq!(
        output.source().contains("_incoming"),
        !cfg!(feature = "compact-dispatch")
    );
    let file = ModuleFile::new(output.source());
    file.run(
        &format!(
            r#"{LOAD}
        import assert from 'node:assert/strict';
        const result = [m.a,m.b,m.c,m.d,m.e].map(f => f(-0, 7, 4294967295));
        assert.deepEqual(result, [4294967295, 7, 4294967295, -0, -0]);
    "#
        ),
        "",
    );
}

#[test]
fn dispatch_falls_back_for_wide_blocks() {
    for width in [32, 33] {
        let function = validated(Function {
            parameters: vec![ty(); width],
            result: ty(),
            blocks: vec![Block {
                parameters: (0..width).map(|n| (id(n), ty())).collect(),
                instructions: vec![],
                terminator: Terminator::Jump(Edge {
                    target: BlockId(0),
                    arguments: (0..width).map(id).collect(),
                }),
            }],
        });
        let output = backend_js::lower_scalar_private(&function).unwrap();
        // Compact control structures the loop: one slot per carried value
        // and no width cap. Compact dispatch caps its shared slots.
        let slots = cfg!(feature = "compact-control")
            || (cfg!(feature = "compact-dispatch") && width == 32);
        assert_eq!(output.module.source().contains("_incoming"), !slots);
        assert_eq!(output.module.source().contains("_slot"), slots);
        if slots {
            // All transfers are identities. Only the initial binding remains.
            assert_eq!(output.module.source().matches("_slot =").count(), width);
        }
    }
}

#[test]
fn forward_edges_alias_values_but_keep_shared_joins_and_unused_traps() {
    let jump = |target, args: &[usize]| Edge {
        target: BlockId(target),
        arguments: args.iter().copied().map(id).collect(),
    };
    let f = Function {
        parameters: vec![ty(), ty(), Type::Bool],
        result: ty(),
        blocks: vec![
            Block {
                parameters: vec![(id(0), ty()), (id(1), ty()), (id(2), Type::Bool)],
                instructions: vec![],
                terminator: Terminator::Branch {
                    condition: id(2),
                    yes: jump(1, &[1, 0, 1]),
                    no: jump(2, &[0]),
                },
            },
            Block {
                parameters: vec![(id(3), ty()), (id(4), ty()), (id(5), ty())],
                instructions: vec![instruction(6, add(3, 4))],
                terminator: Terminator::Jump(jump(2, &[5])),
            },
            Block {
                parameters: vec![(id(7), ty())],
                instructions: vec![],
                terminator: Terminator::Return(id(7)),
            },
        ],
    };
    let generated = backend_js::lower_scalar_private(&validated(f)).unwrap();
    let source = format!(
        "{}\nexport {{ {} as run }};",
        generated.module.source(),
        generated.entry_name
    );
    let count = source
        .lines()
        .filter(|line| line.starts_with("function ") && line.contains("_block("))
        .count();
    // Compact control writes the join as a labelled block in one function.
    assert_eq!(
        count,
        if cfg!(feature = "compact-control") {
            0
        } else {
            3
        }
    );
    ModuleFile::new(&source).run(
        &format!(
            r#"{LOAD}
        import assert from "node:assert/strict";
        assert.equal(m.run(1, -0, true), -0);
        assert.equal(m.run(4294967295, 1, false), 4294967295);
        assert.throws(() => m.run(4294967295, 1, true), /Rust panic/);
    "#
        ),
        "",
    );
}

#[test]
fn bounded_loop_snapshots_swaps_and_rejects_a_second_cycle() {
    // Add a straight-line preheader to the existing rotate function.
    let mut f = cycle_fixtures::functions().remove(0);
    for block in &mut f.blocks {
        match &mut block.terminator {
            Terminator::Branch { yes, no, .. } => {
                yes.target.0 += 1;
                no.target.0 += 1;
            }
            Terminator::Jump(e) => e.target.0 += 1,
            _ => {}
        }
    }
    f.blocks.insert(
        0,
        Block {
            parameters: vec![(id(90), ty()), (id(91), ty()), (id(92), ty())],
            instructions: vec![],
            terminator: Terminator::Jump(Edge {
                target: BlockId(1),
                arguments: vec![id(90), id(91), id(92)],
            }),
        },
    );
    let generated = backend_js::lower_scalar_private(&validated(f.clone())).unwrap();
    let source = format!(
        "{}\nexport {{ {} as run }};",
        generated.module.source(),
        generated.entry_name
    );
    assert_eq!(
        source.contains("_state"),
        !cfg!(feature = "compact-control")
    );
    assert_eq!(source.contains("_saved"), cfg!(feature = "compact-control"));
    ModuleFile::new(&source).run(
        &format!(
            r#"{LOAD}
        import assert from "node:assert/strict";
        assert.equal(m.run(0, -0, 42), -0);
        assert.equal(m.run(1, -0, 42), 42);
        assert.equal(m.run(100000, -0, 42), -0);
        assert.equal(m.run(100001, 42, -0), -0);
    "#
        ),
        "",
    );
    let step = &mut f.blocks[3];
    step.instructions
        .push(instruction(80, Operation::Literal(Value::Bool(true))));
    let Terminator::Jump(repeat) = &step.terminator else {
        panic!("expected back edge")
    };
    step.terminator = Terminator::Branch {
        condition: id(80),
        yes: repeat.clone(),
        no: Edge {
            target: BlockId(3),
            arguments: repeat.arguments.clone(),
        },
    };
    // A second cycle leaves the single-header lowering. Compact control
    // then nests both loops instead of falling back to state dispatch.
    let fallback = backend_js::lower_scalar_private(&validated(f)).unwrap();
    assert_eq!(
        fallback.module.source().contains("_state"),
        !cfg!(feature = "compact-control")
    );
}

/// sum over i < n of (sum over j < i, j != skip, of j), with the outer pair
/// (x, y) swapped on every outer iteration and returned as x * 0 + total.
/// Two loops nest, two back edges leave one branch, and a join follows the
/// inner loop's exit test.
fn nested_loops() -> Function {
    let cmp = |result, op, left, right| {
        instruction(
            result,
            Operation::Compare {
                ty: ty(),
                op,
                left: id(left),
                right: id(right),
            },
        )
    };
    let jump = |target, args: &[usize]| Edge {
        target: BlockId(target),
        arguments: args.iter().copied().map(id).collect(),
    };
    let params = |ids: &[usize]| ids.iter().map(|&i| (id(i), ty())).collect::<Vec<_>>();
    Function {
        parameters: vec![ty(), ty(), ty(), ty()],
        result: ty(),
        blocks: vec![
            // entry(n, skip, x, y)
            Block {
                parameters: params(&[0, 1, 2, 3]),
                instructions: vec![instruction(4, Operation::Literal(int(0)))],
                terminator: Terminator::Jump(jump(1, &[4, 4, 0, 1, 2, 3])),
            },
            // outer(i, total, n, skip, x, y)
            Block {
                parameters: params(&[10, 11, 12, 13, 14, 15]),
                instructions: vec![
                    cmp(16, Comparison::Less, 10, 12),
                    instruction(17, Operation::Literal(int(0))),
                ],
                terminator: Terminator::Branch {
                    condition: id(16),
                    yes: jump(2, &[10, 11, 12, 13, 14, 15, 17]),
                    no: jump(5, &[11, 14]),
                },
            },
            // inner(i, total, n, skip, x, y, j)
            Block {
                parameters: params(&[20, 21, 22, 23, 24, 25, 26]),
                instructions: vec![cmp(27, Comparison::Less, 26, 20)],
                terminator: Terminator::Branch {
                    condition: id(27),
                    yes: jump(3, &[20, 21, 22, 23, 24, 25, 26]),
                    no: jump(4, &[20, 21, 22, 23, 24, 25]),
                },
            },
            // body: skip j or add it, then repeat the inner loop
            Block {
                parameters: params(&[30, 31, 32, 33, 34, 35, 36]),
                instructions: vec![
                    instruction(37, add(31, 36)),
                    instruction(38, Operation::Literal(int(1))),
                    instruction(39, add(36, 38)),
                    cmp(40, Comparison::Equal, 36, 33),
                ],
                terminator: Terminator::Branch {
                    condition: id(40),
                    yes: jump(2, &[30, 31, 32, 33, 34, 35, 39]),
                    no: jump(2, &[30, 37, 32, 33, 34, 35, 39]),
                },
            },
            // latch: i + 1 and swap x, y
            Block {
                parameters: params(&[50, 51, 52, 53, 54, 55]),
                instructions: vec![
                    instruction(56, Operation::Literal(int(1))),
                    instruction(57, add(50, 56)),
                ],
                terminator: Terminator::Jump(jump(1, &[57, 51, 52, 53, 55, 54])),
            },
            // exit(total, x): join of the outer exit
            Block {
                parameters: params(&[60, 61]),
                instructions: vec![
                    instruction(62, Operation::Literal(int(0))),
                    cmp(63, Comparison::Equal, 61, 62),
                ],
                terminator: Terminator::Branch {
                    condition: id(63),
                    yes: jump(6, &[60]),
                    no: jump(6, &[60]),
                },
            },
            Block {
                parameters: params(&[70]),
                instructions: vec![],
                terminator: Terminator::Return(id(70)),
            },
        ],
    }
}

fn breaks_loop(source: &str) -> bool {
    source
        .lines()
        .any(|line| line.trim_start().starts_with("break $") && line.ends_with("_loop;"))
}

#[test]
fn nested_loops_preserve_carried_values_and_traps() {
    let generated = backend_js::lower_scalar_private(&validated(nested_loops())).unwrap();
    let source = format!(
        "{}\nexport {{ {} as run }};",
        generated.module.source(),
        generated.entry_name
    );
    let control = cfg!(feature = "compact-control");
    assert_eq!(source.contains("_state"), !control);
    assert!(!source.contains("_block("));
    if control {
        // Two labelled loops and one join; no state machine or block calls.
        assert_eq!(source.matches(": while (true)").count(), 2);
        assert!(source.contains("continue $"));
        // A loop exit, distinct from the labelled join at the end. The
        // outer latch runs after the inner loop and retains its slot swap.
        assert!(breaks_loop(&source));
        assert!(source.contains("_join;"));
    }
    ModuleFile::new(&source).run(
        &format!(
            r#"{LOAD}
        import assert from "node:assert/strict";
        const expect = (n, skip) => {{
            let total = 0;
            for (let i = 0; i < n; i++) for (let j = 0; j < i; j++) if (j !== skip) total += j;
            return total;
        }};
        for (const n of [0, 1, 2, 5, 17]) for (const skip of [0, 3, 99])
            assert.equal(m.run(n, skip, 1, 2), expect(n, skip));
        assert.throws(() => m.run(4294967295, 99, 1, 2), /Rust panic|overflow/i);
    "#
        ),
        "",
    );
}

#[test]
fn nested_latch_using_an_iteration_local_stays_inside_the_loop() {
    let mut ir = nested_loops();
    // The latch now uses the same i via an inner body const. Moving it
    // past the inner loop would put that const out of lexical scope.
    let inner = &mut ir.blocks[2];
    inner
        .instructions
        .push(instruction(28, Operation::Copy(id(20))));
    let Terminator::Branch { no, .. } = &mut inner.terminator else {
        unreachable!()
    };
    no.arguments[0] = id(28);
    let generated = backend_js::lower_scalar_private(&validated(ir)).unwrap();
    let source = format!(
        "{}\nexport {{ {} as run }};",
        generated.module.source(),
        generated.entry_name
    );
    assert!(!breaks_loop(&source));
    ModuleFile::new(&source).run(
        &format!(
            r#"{LOAD}
        import assert from "node:assert/strict";
        assert.equal(m.run(5, 99, 1, 2), 10);
        assert.equal(m.run(5, 1, 1, 2), 7);
    "#
        ),
        "",
    );
}

#[test]
fn loop_guard_observes_each_length_and_coercion_once_even_if_result_is_forwarded() {
    let make = |capture: bool| Function {
        parameters: vec![Type::ByteSlice],
        result: Type::Bool,
        blocks: vec![
            Block {
                parameters: vec![(id(0), Type::ByteSlice)],
                instructions: vec![],
                terminator: Terminator::Jump(Edge {
                    target: BlockId(1),
                    arguments: vec![id(0)],
                }),
            },
            Block {
                parameters: vec![(id(1), Type::ByteSlice)],
                instructions: vec![
                    instruction(
                        2,
                        Operation::Literal(Value::UInt {
                            ty: UInt::Usize,
                            value: 0,
                        }),
                    ),
                    instruction(3, Operation::Literal(Value::Bool(false))),
                    instruction(4, Operation::ByteSliceLength(id(1))),
                    instruction(
                        5,
                        Operation::Compare {
                            ty: Type::UInt(UInt::Usize),
                            op: Comparison::Less,
                            left: id(2),
                            right: id(4),
                        },
                    ),
                ],
                terminator: Terminator::Branch {
                    condition: id(5),
                    yes: Edge {
                        target: BlockId(1),
                        arguments: vec![id(1)],
                    },
                    no: Edge {
                        target: BlockId(2),
                        arguments: vec![id(if capture { 5 } else { 3 })],
                    },
                },
            },
            Block {
                parameters: vec![(id(6), Type::Bool)],
                instructions: vec![],
                terminator: Terminator::Return(id(6)),
            },
        ],
    };
    let unit = call_unit(
        vec![make(false), make(true)],
        &[("direct", 0), ("captured", 1)],
    );
    let js = backend_js::lower_unit(&unit).unwrap();
    assert_eq!(js.source().matches(".length").count(), 4);
    ModuleFile::new(js.source()).run(
        &format!(
            r#"{LOAD}
        import assert from "node:assert/strict";
        for (const run of [m.direct, m.captured]) {{
            for (const fail of [false, true]) {{
                const error = Error("length");
                const view = new Uint8Array(1);
                let reads = 0, coerces = 0;
                Object.defineProperty(view, "length", {{ get() {{
                    const n = ++reads;
                    if (n === 1) return 1;
                    return {{ [Symbol.toPrimitive]() {{
                        coerces++;
                        if (n === 3 && fail) throw error;
                        return n === 2 ? 1 : 0;
                    }} }};
                }} }});
                if (fail) assert.throws(() => run(view), e => e === error);
                else assert.equal(run(view), false);
                assert.deepEqual([reads, coerces], [3, 2]);
            }}
        }}
    "#
        ),
        "",
    );
}

#[test]
fn compact_unit_shares_checked_code_but_repeats_checks() {
    let mut subtract = raw();
    let Operation::Binary { op, .. } = &mut subtract.blocks[0].instructions[0].operation else {
        unreachable!()
    };
    *op = Arithmetic::Sub;
    let unit = call_unit(
        vec![raw(), raw(), subtract],
        &[("first", 0), ("second", 1), ("minus", 2)],
    );
    let generated = backend_js::lower_unit(&unit).unwrap();
    let source = generated.source();
    assert_eq!(source, backend_js::lower_unit(&unit).unwrap().source());
    let declarations = |name: &str| {
        source
            .lines()
            .filter(|s| s.trim_start().starts_with("function ") && s.contains(name))
            .count()
    };
    assert_eq!(
        declarations("_checkedAddU32("),
        if cfg!(feature = "compact-control") {
            1
        } else {
            2
        }
    );
    assert_eq!(declarations("_checkedSubU32("), 1);
    ModuleFile::new(source).run(
        &format!(
            r#"{LOAD}
        import assert from 'node:assert/strict';
        assert.equal(m.first(2, 1), 3);
        assert.throws(() => m.second(4294967295, 1), /Rust panic|overflow/);
        assert.equal(m.second(2, 3), 5);
        assert.throws(() => m.first(4294967295, 1), /Rust panic|overflow/);
        assert.equal(m.minus(2, 1), 1);
        assert.throws(() => m.minus(0, 1), /Rust panic|overflow/);
    "#
        ),
        "",
    );
}
