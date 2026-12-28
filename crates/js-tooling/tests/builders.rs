use js_tooling::{Binary, BuildError, Expr, ModuleBuilder, Stmt};
use std::{
    io::Write,
    process::{Command, Stdio},
};

fn num(n: u64) -> Expr {
    Expr::number(n).unwrap()
}
fn reference(symbol: &js_tooling::Symbol) -> Expr {
    Expr::local(symbol)
}
fn run_module(source: &str, checks: &str) -> String {
    let script = format!(
        "let source=''; for await (const chunk of process.stdin) source+=chunk; const m=await import('data:text/javascript,'+encodeURIComponent(source)); {checks}"
    );
    let mut child = Command::new("node")
        .args(["--input-type=module", "--eval", &script])
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .stderr(Stdio::piped())
        .spawn()
        .unwrap();
    child
        .stdin
        .take()
        .unwrap()
        .write_all(source.as_bytes())
        .unwrap();
    let result = child.wait_with_output().unwrap();
    assert!(
        result.status.success(),
        "{}",
        String::from_utf8_lossy(&result.stderr)
    );
    String::from_utf8(result.stdout).unwrap()
}

#[test]
fn equal_hints_do_not_capture_outer_values_or_other_parameters() {
    let mut module = ModuleBuilder::new();
    let outer = module.symbol("value").unwrap();
    let run = module.symbol("run").unwrap();
    let parameter = module.symbol("value").unwrap();
    let inner = module.symbol("run").unwrap();
    let inner_parameter = module.symbol("value").unwrap();
    assert_ne!(outer.generated_name(), parameter.generated_name());
    assert_ne!(parameter.generated_name(), inner_parameter.generated_name());
    let body = vec![
        Stmt::constant(&outer, num(10)),
        Stmt::function(
            &run,
            vec![parameter.clone()],
            vec![
                Stmt::function(
                    &inner,
                    vec![inner_parameter.clone()],
                    vec![Stmt::return_(Expr::binary(
                        Binary::Add,
                        reference(&outer),
                        reference(&inner_parameter),
                    ))],
                ),
                Stmt::return_(Expr::call(reference(&inner), vec![reference(&parameter)])),
            ],
        ),
    ];
    let result = module.finish(body, vec![("run".into(), run)]).unwrap();
    assert!(result.scopes().unresolved.is_empty());
    assert_eq!(
        run_module(result.source(), "console.log(m.run(32));"),
        "42\n"
    );
    let binding = result
        .scopes()
        .bindings
        .iter()
        .find(|b| b.name == outer.generated_name())
        .unwrap();
    assert_eq!(binding.references.len(), 1);
}

#[test]
fn literals_are_data_and_generation_is_deterministic() {
    fn build() -> String {
        let mut module = ModuleBuilder::new();
        let text = module.symbol("text").unwrap();
        module
            .finish(
                vec![Stmt::function(
                    &text,
                    vec![],
                    vec![Stmt::return_(Expr::string("\";throw 'injected';//\n\0🌍"))],
                )],
                vec![("text".into(), text)],
            )
            .unwrap()
            .source()
            .to_owned()
    }
    let source = build();
    assert_eq!(source, build());
    assert_eq!(
        run_module(
            &source,
            "console.log(m.text() === '\";throw \\'injected\\';//\\n\\0🌍');"
        ),
        "true\n"
    );
}

#[test]
fn branches_blocks_calls_returns_and_throws_execute_in_order() {
    let mut module = ModuleBuilder::new();
    let run = module.symbol("run").unwrap();
    let value = module.symbol("value").unwrap();
    let helper = module.symbol("helper").unwrap();
    let x = module.symbol("x").unwrap();
    let temp = module.symbol("temp").unwrap();
    let result = module
        .finish(
            vec![
                Stmt::function(
                    &helper,
                    vec![x.clone()],
                    vec![Stmt::return_(Expr::binary(
                        Binary::Mul,
                        Expr::binary(Binary::Add, reference(&x), num(1)),
                        num(2),
                    ))],
                ),
                Stmt::function(
                    &run,
                    vec![value.clone()],
                    vec![Stmt::if_else(
                        Expr::binary(Binary::Less, reference(&value), num(10)),
                        vec![Stmt::block(vec![
                            Stmt::constant(
                                &temp,
                                Expr::call(reference(&helper), vec![reference(&value)]),
                            ),
                            Stmt::return_(reference(&temp)),
                        ])],
                        vec![Stmt::throw(Expr::string("too large"))],
                    )],
                ),
            ],
            vec![("run".into(), run)],
        )
        .unwrap();
    assert_eq!(
        run_module(
            result.source(),
            "console.log(m.run(3)); try {m.run(10);} catch(e) {console.log(e);}"
        ),
        "8\ntoo large\n"
    );
}

#[test]
fn all_binary_operators_lower_without_changing_operand_order() {
    let mut module = ModuleBuilder::new();
    let mut body = vec![];
    let mut exports = vec![];
    for (name, op) in [
        ("add", Binary::Add),
        ("sub", Binary::Sub),
        ("mul", Binary::Mul),
        ("div", Binary::Div),
        ("rem", Binary::Rem),
        ("eq", Binary::Equal),
        ("ne", Binary::NotEqual),
        ("lt", Binary::Less),
        ("le", Binary::LessEqual),
        ("gt", Binary::Greater),
        ("ge", Binary::GreaterEqual),
    ] {
        let symbol = module.symbol(name).unwrap();
        body.push(Stmt::function(
            &symbol,
            vec![],
            vec![Stmt::return_(Expr::binary(op, num(8), num(2)))],
        ));
        exports.push((name.into(), symbol));
    }
    let generated = module.finish(body, exports).unwrap();
    assert_eq!(
        run_module(
            generated.source(),
            "console.log(JSON.stringify(['add','sub','mul','div','rem','eq','ne','lt','le','gt','ge'].map(k=>m[k]())));"
        ),
        "[10,6,16,4,0,false,true,false,false,true,true]\n"
    );
}

#[test]
fn foreign_symbols_are_rejected_even_when_their_printed_names_match() {
    let mut first = ModuleBuilder::new();
    let local = first.symbol("x").unwrap();
    let mut second = ModuleBuilder::new();
    let foreign = second.symbol("x").unwrap();
    assert_eq!(local.generated_name(), foreign.generated_name());
    assert_eq!(
        first
            .finish(vec![Stmt::constant(&foreign, num(1))], vec![])
            .unwrap_err(),
        BuildError::ForeignSymbol
    );
    assert_eq!(
        second
            .finish(
                vec![
                    Stmt::constant(&foreign, num(1)),
                    Stmt::expression(reference(&local))
                ],
                vec![]
            )
            .unwrap_err(),
        BuildError::ForeignSymbol
    );
}

#[test]
fn duplicate_bindings_and_parameters_are_rejected() {
    let mut module = ModuleBuilder::new();
    let x = module.symbol("x").unwrap();
    assert!(matches!(
        module.finish(
            vec![
                Stmt::constant(&x, num(1)),
                Stmt::block(vec![Stmt::constant(&x, num(2))])
            ],
            vec![]
        ),
        Err(BuildError::DuplicateBinding(_))
    ));
    let mut module = ModuleBuilder::new();
    let f = module.symbol("f").unwrap();
    let p = module.symbol("p").unwrap();
    assert!(matches!(
        module.finish(vec![Stmt::function(&f, vec![p.clone(), p], vec![])], vec![]),
        Err(BuildError::DuplicateBinding(_))
    ));
}

#[test]
fn lexical_escape_forward_reference_and_self_initialization_are_rejected() {
    for mode in 0..4 {
        let mut module = ModuleBuilder::new();
        let x = module.symbol("x").unwrap();
        let body = match mode {
            0 => vec![
                Stmt::block(vec![Stmt::constant(&x, num(1))]),
                Stmt::expression(reference(&x)),
            ],
            1 => vec![Stmt::expression(reference(&x)), Stmt::constant(&x, num(1))],
            2 => vec![Stmt::constant(&x, reference(&x))],
            _ => vec![
                Stmt::if_else(
                    Expr::boolean(true),
                    vec![Stmt::constant(&x, num(1))],
                    vec![],
                ),
                Stmt::expression(reference(&x)),
            ],
        };
        assert!(matches!(
            module.finish(body, vec![]),
            Err(BuildError::OutOfScope(_))
        ));
    }
}

#[test]
fn exports_require_top_level_bindings_and_unique_valid_names() {
    let mut module = ModuleBuilder::new();
    let f = module.symbol("f").unwrap();
    let x = module.symbol("x").unwrap();
    assert!(matches!(
        module.finish(
            vec![Stmt::function(&f, vec![x.clone()], vec![])],
            vec![("x".into(), x)]
        ),
        Err(BuildError::OutOfScope(_))
    ));
    let mut module = ModuleBuilder::new();
    let x = module.symbol("x").unwrap();
    assert!(matches!(
        module.finish(
            vec![Stmt::constant(&x, num(1))],
            vec![("x".into(), x.clone()), ("x".into(), x)]
        ),
        Err(BuildError::DuplicateExport(_))
    ));
    let mut module = ModuleBuilder::new();
    let x = module.symbol("x").unwrap();
    assert!(matches!(
        module.finish(
            vec![Stmt::constant(&x, num(1))],
            vec![("x;evil()".into(), x)]
        ),
        Err(BuildError::InvalidName(_))
    ));
}

#[test]
fn invalid_names_inexact_numbers_and_top_level_returns_are_rejected() {
    let mut module = ModuleBuilder::new();
    for name in [
        "",
        "return",
        "class",
        "await",
        "eval",
        "arguments",
        "a-b",
        "1x",
        "x);evil(",
        "x\n",
    ] {
        assert!(matches!(
            module.symbol(name),
            Err(BuildError::InvalidName(_))
        ));
    }
    assert!(Expr::number(9_007_199_254_740_991).is_ok());
    assert_eq!(
        Expr::number(9_007_199_254_740_992).unwrap_err(),
        BuildError::InexactNumber
    );
    assert_eq!(
        module
            .finish(vec![Stmt::return_(num(1))], vec![])
            .unwrap_err(),
        BuildError::ReturnOutsideFunction
    );
}

#[test]
fn recursion_and_multiple_export_aliases_keep_the_same_binding() {
    let mut module = ModuleBuilder::new();
    let f = module.symbol("f").unwrap();
    let n = module.symbol("n").unwrap();
    let generated = module
        .finish(
            vec![Stmt::function(
                &f,
                vec![n.clone()],
                vec![Stmt::if_else(
                    Expr::binary(Binary::Equal, reference(&n), num(0)),
                    vec![Stmt::return_(num(42))],
                    vec![Stmt::return_(Expr::call(
                        reference(&f),
                        vec![Expr::binary(Binary::Sub, reference(&n), num(1))],
                    ))],
                )],
            )],
            vec![("run".into(), f.clone()), ("alias".into(), f)],
        )
        .unwrap();
    assert_eq!(
        run_module(
            generated.source(),
            "console.log(m.run(3)); console.log(m.run === m.alias);"
        ),
        "42\ntrue\n"
    );
}

#[test]
fn call_operands_run_once_left_to_right_and_first_error_stops_evaluation() {
    let mut module = ModuleBuilder::new();
    let run = module.symbol("run").unwrap();
    let left = module.symbol("callback").unwrap();
    let right = module.symbol("callback").unwrap();
    let generated = module
        .finish(
            vec![Stmt::function(
                &run,
                vec![left.clone(), right.clone()],
                vec![Stmt::return_(Expr::binary(
                    Binary::Sub,
                    Expr::call(reference(&left), vec![]),
                    Expr::call(reference(&right), vec![]),
                ))],
            )],
            vec![("run".into(), run)],
        )
        .unwrap();
    assert_eq!(
        run_module(
            generated.source(),
            "let events=[]; console.log(m.run(()=>{events.push('left');return 8},()=>{events.push('right');return 2})); console.log(events.join(',')); events=[]; try {m.run(()=>{events.push('failed');throw 7},()=>{events.push('wrong');return 2})} catch(e) {console.log(e)} console.log(events.join(','));"
        ),
        "6\nleft,right\n7\nfailed\n"
    );
}

#[test]
fn statement_calls_and_boolean_literals_are_supported() {
    let mut module = ModuleBuilder::new();
    let run = module.symbol("run").unwrap();
    let callback = module.symbol("callback").unwrap();
    let generated = module
        .finish(
            vec![
                Stmt::expression(Expr::string("top-level string")),
                Stmt::function(
                    &run,
                    vec![callback.clone()],
                    vec![
                        Stmt::expression(Expr::string("use strict")),
                        Stmt::expression(Expr::call(reference(&callback), vec![])),
                        Stmt::return_(Expr::boolean(true)),
                    ],
                ),
            ],
            vec![("run".into(), run)],
        )
        .unwrap();
    assert_eq!(
        run_module(
            generated.source(),
            "let calls=0; console.log(m.run(()=>calls++)); console.log(calls);"
        ),
        "true\n1\n"
    );
}

#[test]
fn rust_panic_is_a_fixed_intrinsic_and_cannot_be_shadowed_by_a_hint() {
    let mut m = ModuleBuilder::new();
    let error = m.symbol("Error").unwrap();
    let run = m.symbol("run").unwrap();
    let module = m
        .finish(
            vec![
                Stmt::constant(&error, num(1)),
                Stmt::function(&run, vec![], vec![Stmt::rust_panic()]),
            ],
            vec![("run".into(), run)],
        )
        .unwrap();
    assert_eq!(module.scopes().unresolved, ["Error"]);
    assert_eq!(
        run_module(
            module.source(),
            "try{m.run()}catch(e){console.log(e instanceof Error);console.log(e.message)}"
        ),
        "true\nRust panic\n"
    );
}

#[test]
fn admission_intrinsics_require_visible_owned_values() {
    let mut m = ModuleBuilder::new();
    let p = m.symbol("p").unwrap();
    assert!(m.finish(vec![Stmt::check_u32(&p)], vec![]).is_err());
    let mut foreign = ModuleBuilder::new();
    let p = foreign.symbol("value").unwrap();
    let m = ModuleBuilder::new();
    assert!(m.finish(vec![Stmt::check_bool(&p)], vec![]).is_err());
}

#[test]
fn unit_literal_is_a_closed_ast_value_with_no_global_lookup() {
    let mut m = ModuleBuilder::new();
    let f = m.symbol("unit").unwrap();
    let generated = m
        .finish(
            vec![Stmt::function(
                &f,
                vec![],
                vec![Stmt::return_(Expr::unit())],
            )],
            vec![("unit".into(), f)],
        )
        .unwrap();
    assert!(generated.scopes().unresolved.is_empty());
    assert_eq!(
        run_module(
            generated.source(),
            "if(m.unit() !== undefined) throw Error('unit'); console.log(typeof m.unit());"
        ),
        "undefined\n"
    );
}

#[test]
fn pure_function_groups_allow_mutual_calls_and_prior_captures() {
    let mut m = ModuleBuilder::new();
    let x = m.symbol("captured").unwrap();
    let f = m.symbol("f").unwrap();
    let g = m.symbol("f").unwrap();
    let p = m.symbol("n").unwrap();
    let q = m.symbol("n").unwrap();
    let member =
        |name: &js_tooling::Symbol, param: &js_tooling::Symbol, other: &js_tooling::Symbol| {
            Stmt::function(
                name,
                vec![param.clone()],
                vec![Stmt::if_else(
                    Expr::binary(Binary::Equal, reference(param), num(0)),
                    vec![Stmt::return_(reference(&x))],
                    vec![Stmt::return_(Expr::call(
                        reference(other),
                        vec![Expr::binary(Binary::Sub, reference(param), num(1))],
                    ))],
                )],
            )
        };
    let functions = vec![member(&f, &p, &g), member(&g, &q, &f)];
    let generated = m
        .finish(
            vec![Stmt::constant(&x, num(42)), Stmt::function_group(functions)],
            vec![("run".into(), f)],
        )
        .unwrap();
    assert!(generated.scopes().unresolved.is_empty());
    assert_eq!(
        run_module(generated.source(), "console.log(m.run(9));"),
        "42\n"
    );
}
#[test]
fn function_groups_preserve_initialization_scope_and_declaration_restrictions() {
    for mode in 0..5 {
        let mut m = ModuleBuilder::new();
        let x = m.symbol("x").unwrap();
        let f = m.symbol("f").unwrap();
        let function = Stmt::function(&f, vec![], vec![Stmt::return_(reference(&x))]);
        let body = match mode {
            0 => vec![
                Stmt::constant(&x, Expr::call(reference(&f), vec![])),
                Stmt::function_group(vec![function]),
            ],
            1 => vec![
                Stmt::function_group(vec![function]),
                Stmt::constant(&x, num(1)),
            ],
            2 => vec![Stmt::function_group(vec![Stmt::constant(&x, num(1))])],
            3 => vec![
                Stmt::constant(&x, num(1)),
                Stmt::function_group(vec![function.clone(), function]),
            ],
            _ => vec![
                Stmt::constant(&x, num(1)),
                Stmt::block(vec![Stmt::function_group(vec![function])]),
                Stmt::expression(reference(&f)),
            ],
        };
        assert!(m.finish(body, vec![]).is_err(), "mode {mode}");
    }
}

#[test]
fn dense_records_computed_data_keys_and_scope_validation() {
    let mut module = ModuleBuilder::new();
    let run = module.symbol("run").unwrap();
    let input = module.symbol("input").unwrap();
    let values = module.symbol("record").unwrap();
    let keys = ["__proto__", "constructor", "a\"\nline", "normal"];
    let object = Expr::object(
        keys.iter()
            .map(|key| {
                (
                    key.to_string(),
                    Expr::record_field(reference(&values), 0).unwrap(),
                )
            })
            .collect(),
    )
    .unwrap();
    let generated = module
        .finish(
            vec![Stmt::function(
                &run,
                vec![input.clone()],
                vec![
                    Stmt::constant(&values, Expr::record(vec![reference(&input)])),
                    Stmt::return_(object),
                ],
            )],
            vec![("run".into(), run)],
        )
        .unwrap();
    let result = run_module(
        generated.source(),
        "const o=m.run(7);if(Object.getPrototypeOf(o)!==Object.prototype||o.__proto__!==7||o.constructor!==7||o['a\"\\nline']!==7||Object.keys(o).length!==4)throw Error('data key semantics');console.log('records pass');",
    );
    assert_eq!(result, "records pass\n");
    assert!(matches!(
        Expr::object(vec![("x".into(), num(1)), ("x".into(), num(2))]),
        Err(BuildError::DuplicateProperty(_))
    ));
    let mut module = ModuleBuilder::new();
    let hidden = module.symbol("hidden").unwrap();
    assert!(matches!(
        module.finish(
            vec![Stmt::expression(Expr::record(vec![reference(&hidden)]))],
            vec![]
        ),
        Err(BuildError::OutOfScope(_))
    ));
    let mut module = ModuleBuilder::new();
    let hidden = module.symbol("hidden").unwrap();
    assert!(matches!(
        module.finish(
            vec![Stmt::expression(
                Expr::object(vec![("safe".into(), reference(&hidden))]).unwrap()
            )],
            vec![]
        ),
        Err(BuildError::OutOfScope(_))
    ));
    assert!(matches!(
        Expr::record_field(num(0), usize::MAX),
        Err(BuildError::InexactNumber)
    ));
}

#[test]
fn module_export_keywords_do_not_relax_local_bindings() {
    let mut module = ModuleBuilder::new();
    let value = module.symbol("value").unwrap();
    let keywords = [
        "default",
        "class",
        "await",
        "yield",
        "eval",
        "arguments",
        "null",
        "true",
        "false",
        "let",
        "static",
        "implements",
        "interface",
        "private",
    ];
    for keyword in keywords {
        assert!(module.symbol(keyword).is_err());
    }
    let output = module
        .finish(
            vec![Stmt::constant(&value, num(7))],
            keywords
                .into_iter()
                .map(|name| (name.into(), value.clone()))
                .collect(),
        )
        .unwrap();
    assert!(output.scopes().unresolved.is_empty());
    assert_eq!(output.scopes().bindings.len(), 1);
    assert_eq!(output.scopes().bindings[0].references.len(), keywords.len());
    assert!(output.source().contains("as default"));
    for name in [
        "",
        "a-b",
        "1x",
        "x;evil()",
        "x\\u0061",
        "x\n",
        "\"default\"",
        "λ",
    ] {
        assert!(js_tooling::validate_export_name(name).is_err(), "{name:?}");
    }
}

#[test]
fn checked_arithmetic_builders_track_mutation_and_floor_operands() {
    let mut m = ModuleBuilder::new();
    let entry = m.symbol("run").unwrap();
    let a = m.symbol("a").unwrap();
    let b = m.symbol("b").unwrap();
    let sum = m.symbol("sum").unwrap();
    let module = m
        .finish(
            vec![Stmt::function(
                &entry,
                vec![a.clone(), b.clone()],
                vec![
                    Stmt::mutable(&sum, reference(&a)),
                    Stmt::add_assign(&sum, reference(&b)),
                    Stmt::return_(Expr::floor_div(&sum, &b)),
                ],
            )],
            vec![("run".into(), entry)],
        )
        .unwrap();
    assert_eq!(module.scopes().unresolved, ["Math"]);
    assert_eq!(
        run_module(module.source(), "console.log(m.run(5,2));"),
        "3\n"
    );

    let mut m = ModuleBuilder::new();
    let frozen = m.symbol("frozen").unwrap();
    let body = vec![
        Stmt::constant(&frozen, num(1)),
        Stmt::add_assign(&frozen, num(1)),
    ];
    assert!(matches!(
        m.finish(body, vec![]),
        Err(BuildError::ImmutableAssignment(_))
    ));

    let mut m = ModuleBuilder::new();
    let local = m.symbol("local").unwrap();
    let result = m.symbol("result").unwrap();
    let body = vec![
        Stmt::constant(&local, num(1)),
        Stmt::constant(&result, Expr::floor_div(&local, &frozen)),
    ];
    assert_eq!(
        m.finish(body, vec![]).unwrap_err(),
        BuildError::ForeignSymbol
    );
}

#[test]
fn repeated_arrays_are_fresh_and_hygienic_after_the_oxc_round_trip() {
    let mut m = ModuleBuilder::new();
    let entry = m.symbol("run").unwrap();
    let count = m.symbol("count").unwrap();
    let item = m.symbol("item").unwrap();
    let array = m.symbol("array").unwrap();
    let popped = m.symbol("item").unwrap();
    let repeat = Expr::array_repeat(&mut m, reference(&item), reference(&count)).unwrap();
    let module = m
        .finish(
            vec![Stmt::function(
                &entry,
                vec![item, count],
                vec![
                    Stmt::constant(&array, repeat),
                    Stmt::constant(&popped, Expr::array_pop(&array)),
                    Stmt::return_(Expr::record(vec![reference(&array), reference(&popped)])),
                ],
            )],
            vec![("run".into(), entry)],
        )
        .unwrap();
    assert_eq!(module.scopes().unresolved, ["Array"]);
    assert_eq!(
        run_module(
            module.source(),
            "let a=m.run(2,3); a[0][0]=0; console.log(JSON.stringify([a,m.run(2,3),m.run(7,0)]));",
        ),
        "[[[0,2],2],[[2,2],2],[[],null]]\n",
    );
}

#[test]
fn mutable_loop_builders_are_hygienic_and_scope_checked() {
    let mut m = ModuleBuilder::new();
    let entry = m.symbol("run").unwrap();
    let n = m.symbol("n").unwrap();
    let state = m.symbol("state").unwrap();
    let snapshot = m.symbol("state").unwrap();
    let module = m
        .finish(
            vec![Stmt::function(
                &entry,
                vec![n.clone()],
                vec![
                    Stmt::mutable(&state, reference(&n)),
                    Stmt::while_(
                        Expr::binary(Binary::Greater, reference(&state), num(0)),
                        vec![
                            Stmt::constant(&snapshot, reference(&state)),
                            Stmt::assign(
                                &state,
                                Expr::binary(Binary::Sub, reference(&snapshot), num(1)),
                            ),
                            Stmt::continue_(),
                        ],
                    ),
                    Stmt::return_(reference(&state)),
                ],
            )],
            vec![("run".into(), entry)],
        )
        .unwrap();
    assert!(module.scopes().unresolved.is_empty());
    assert_eq!(
        run_module(module.source(), "console.log(m.run(100000));"),
        "0\n"
    );
}

#[test]
fn mutable_loop_builders_refuse_invalid_control_and_writes() {
    for case in 0..7 {
        let mut m = ModuleBuilder::new();
        let symbol = m.symbol("value").unwrap();
        let f = m.symbol("f").unwrap();
        let mut other = ModuleBuilder::new();
        let foreign = other.symbol("foreign").unwrap();
        let body = match case {
            0 => vec![
                Stmt::constant(&symbol, num(0)),
                Stmt::assign(&symbol, num(1)),
            ],
            1 => vec![Stmt::assign(&symbol, num(1))],
            2 => vec![
                Stmt::mutable(&symbol, num(0)),
                Stmt::assign(&foreign, num(1)),
            ],
            3 => vec![
                Stmt::block(vec![Stmt::mutable(&symbol, num(0))]),
                Stmt::assign(&symbol, num(1)),
            ],
            4 => vec![Stmt::continue_()],
            5 => vec![Stmt::while_(
                Expr::boolean(true),
                vec![Stmt::function(&f, vec![], vec![Stmt::continue_()])],
            )],
            _ => vec![Stmt::while_(
                Expr::boolean(true),
                vec![Stmt::function_group(vec![Stmt::function(
                    &f,
                    vec![],
                    vec![Stmt::continue_()],
                )])],
            )],
        };
        let error = m.finish(body, vec![]).unwrap_err();
        match case {
            0 => assert!(matches!(error, BuildError::ImmutableAssignment(_))),
            1 | 3 => assert!(matches!(error, BuildError::OutOfScope(_))),
            2 => assert_eq!(error, BuildError::ForeignSymbol),
            _ => assert_eq!(error, BuildError::ContinueOutsideLoop),
        }
    }
}

#[test]
fn unsigned_bigint_literals_preserve_all_bits_without_globals() {
    fn build() -> js_tooling::GeneratedModule {
        let mut module = ModuleBuilder::new();
        let values = module.symbol("values").unwrap();
        let literals = [
            0,
            1,
            255,
            u128::from(u32::MAX),
            (1_u128 << 53) - 1,
            1_u128 << 53,
            u128::from(u64::MAX),
            1_u128 << 64,
            u128::MAX,
        ];
        module
            .finish(
                vec![Stmt::function(
                    &values,
                    vec![],
                    vec![Stmt::return_(Expr::record(
                        literals.into_iter().map(Expr::bigint).collect(),
                    ))],
                )],
                vec![("values".into(), values)],
            )
            .unwrap()
    }
    let generated = build();
    assert_eq!(generated.source(), build().source());
    assert!(generated.scopes().unresolved.is_empty());
    assert!(generated.source().contains("18446744073709551616n"));
    assert!(
        generated
            .source()
            .contains("340282366920938463463374607431768211455n")
    );
    assert_eq!(
        run_module(
            generated.source(),
            "const got=m.values(); const expected=[0n,1n,2n**8n-1n,2n**32n-1n,2n**53n-1n,2n**53n,2n**64n-1n,2n**64n,2n**128n-1n]; console.log(got.length===expected.length && got.every((v,i)=>typeof v==='bigint' && v===expected[i]));",
        ),
        "true\n",
    );
    // Exact Number admission retains its previous boundary rather than silently
    // changing either the representation or an out-of-range literal's value.
    assert_eq!(
        Expr::number(1_u64 << 53).unwrap_err(),
        BuildError::InexactNumber
    );
}

#[test]
fn bigint_operators_use_native_exact_integer_semantics_and_owned_symbols() {
    let mut module = ModuleBuilder::new();
    let calculate = module.symbol("calculate").unwrap();
    let argument = module.symbol("argument").unwrap();
    let generated = module
        .finish(
            vec![Stmt::function(
                &calculate,
                vec![argument.clone()],
                vec![Stmt::return_(Expr::binary(
                    Binary::Rem,
                    Expr::binary(
                        Binary::Add,
                        Expr::binary(
                            Binary::Mul,
                            reference(&argument),
                            Expr::bigint(u128::from(u64::MAX)),
                        ),
                        Expr::bigint(1),
                    ),
                    Expr::bigint(1_u128 << 64),
                ))],
            )],
            vec![("calculate".into(), calculate)],
        )
        .unwrap();
    assert!(generated.scopes().unresolved.is_empty());
    assert_eq!(
        run_module(
            generated.source(),
            "console.log(m.calculate(2n)===2n**64n-1n); let mixed=false; try{m.calculate(2)}catch(e){mixed=e.constructor===TypeError} console.log(mixed);"
        ),
        "true\ntrue\n"
    );
    let mut module = ModuleBuilder::new();
    let mut other = ModuleBuilder::new();
    let foreign = other.symbol("argument").unwrap();
    let local = module.symbol("value").unwrap();
    assert_eq!(
        module
            .finish(
                vec![Stmt::constant(
                    &local,
                    Expr::binary(Binary::Add, Expr::bigint(1), reference(&foreign))
                )],
                vec![]
            )
            .unwrap_err(),
        BuildError::ForeignSymbol
    );
}

#[test]
fn closed_unsigned_guards_and_bigint_conversion_keep_symbol_ownership() {
    let mut module = ModuleBuilder::new();
    let byte = module.symbol("byte").unwrap();
    let arg = module.symbol("value").unwrap();
    let size = module.symbol("size").unwrap();
    let wide = module.symbol("value").unwrap();
    let generated = module
        .finish(
            vec![
                Stmt::function(
                    &byte,
                    vec![arg.clone()],
                    vec![Stmt::check_u8(&arg), Stmt::return_(Expr::local(&arg))],
                ),
                Stmt::function(
                    &size,
                    vec![wide.clone()],
                    vec![
                        Stmt::check_usize_bigint64(&wide),
                        Stmt::return_(Expr::is_bigint(&wide)),
                    ],
                ),
            ],
            vec![("byte".into(), byte), ("size".into(), size)],
        )
        .unwrap();
    assert_eq!(generated.scopes().unresolved, vec!["Number", "RangeError"]);
    assert_eq!(
        run_module(
            generated.source(),
            r#"
      let hooks=0;const hostile={valueOf(){hooks++;return 0}};
      const rejects=(f,value)=>{try{f(value);throw Error('accepted')}catch(e){if(e.constructor!==RangeError)throw e}};
      for(const n of [0,255])if(m.byte(n)!==n)throw Error('byte');
      for(const n of [-1,256,1n,'1',hostile])rejects(m.byte,n);
      for(const n of [0n,2n**64n-1n])if(m.size(n)!==true)throw Error('size');
      for(const n of [-1n,2n**64n,1,'1',hostile])rejects(m.size,n);
      if(hooks!==0)throw Error('coercion');console.log('guards pass');
    "#
        ),
        "guards pass\n"
    );
    let mut local = ModuleBuilder::new();
    let mut foreign = ModuleBuilder::new();
    let f = foreign.symbol("value").unwrap();
    let target = local.symbol("result").unwrap();
    for expression in [Expr::is_bigint(&f), Expr::number_from_bigint(&f)] {
        let mut m = ModuleBuilder::new();
        let value = m.symbol("result").unwrap();
        assert_eq!(
            m.finish(vec![Stmt::constant(&value, expression)], vec![])
                .unwrap_err(),
            BuildError::ForeignSymbol
        );
    }
    assert_eq!(
        local
            .finish(
                vec![
                    Stmt::check_usize_bigint64(&f),
                    Stmt::constant(&target, Expr::boolean(true))
                ],
                vec![]
            )
            .unwrap_err(),
        BuildError::ForeignSymbol
    );
}

#[test]
fn ordinal_record_write_keeps_alias_identity_and_const_binding() {
    let mut m = ModuleBuilder::new();
    let run = m.symbol("run").unwrap();
    let record = m.symbol("record").unwrap();
    let alias = m.symbol("record").unwrap();
    let module = m
        .finish(
            vec![Stmt::function(
                &run,
                vec![],
                vec![
                    Stmt::constant(&record, Expr::record(vec![num(1), num(2)])),
                    Stmt::constant(&alias, reference(&record)),
                    Stmt::record_write(&record, 0, num(7)).unwrap(),
                    Stmt::return_(Expr::record(vec![reference(&record), reference(&alias)])),
                ],
            )],
            vec![("run".into(), run)],
        )
        .unwrap();
    assert!(module.scopes().unresolved.is_empty());
    assert_eq!(
        run_module(
            module.source(),
            "const [a,b]=m.run(); console.log(a===b,a[0],b[0],a[1]);"
        ),
        "true 7 7 2\n"
    );
    let mut m = ModuleBuilder::new();
    let record = m.symbol("record").unwrap();
    let rebound = m.finish(
        vec![
            Stmt::constant(&record, num(1)),
            Stmt::assign(&record, num(2)),
        ],
        vec![],
    );
    assert!(matches!(rebound, Err(BuildError::ImmutableAssignment(_))));
}

#[test]
fn ordinal_write_checks_target_and_value_hygiene_and_exact_index() {
    for case in 0..3 {
        let mut m = ModuleBuilder::new();
        let record = m.symbol("record").unwrap();
        let mut foreign = ModuleBuilder::new();
        let other = foreign.symbol("record").unwrap();
        let body = match case {
            0 => vec![Stmt::record_write(&other, 0, num(1)).unwrap()],
            1 => vec![Stmt::record_write(&record, 0, num(1)).unwrap()],
            _ => vec![
                Stmt::constant(&record, Expr::record(vec![num(0)])),
                Stmt::record_write(&record, 0, reference(&other)).unwrap(),
            ],
        };
        let result = m.finish(body, vec![]);
        if case == 1 {
            assert!(matches!(result, Err(BuildError::OutOfScope(_))));
        } else {
            assert!(matches!(result, Err(BuildError::ForeignSymbol)));
        }
    }
    let mut m = ModuleBuilder::new();
    let record = m.symbol("record").unwrap();
    if let Ok(index) = usize::try_from(js_tooling::MAX_SAFE_INTEGER + 1) {
        assert!(matches!(
            Stmt::record_write(&record, index, num(0)),
            Err(BuildError::InexactNumber)
        ));
    }
}

#[test]
fn ordinal_write_evaluates_rhs_once_and_retains_prior_write_on_throw() {
    let mut m = ModuleBuilder::new();
    let run = m.symbol("run").unwrap();
    let record = m.symbol("record").unwrap();
    let rhs = m.symbol("rhs").unwrap();
    let module = m
        .finish(
            vec![Stmt::function(
                &run,
                vec![record.clone(), rhs.clone()],
                vec![
                    Stmt::record_write(&record, 0, num(7)).unwrap(),
                    Stmt::record_write(&record, 1, Expr::call(reference(&rhs), vec![])).unwrap(),
                    Stmt::return_(reference(&record)),
                ],
            )],
            vec![("run".into(), run)],
        )
        .unwrap();
    assert_eq!(
        run_module(
            module.source(),
            "let count=0; const a=[1,2]; m.run(a,()=>{count++;return 9}); console.log(count,a[0],a[1]); const b=[1,2]; try{m.run(b,()=>{throw Error('stop')})}catch(e){console.log(e.message,b[0],b[1])}"
        ),
        "1 7 9\nstop 7 2\n"
    );
    let mut m = ModuleBuilder::new();
    let run = m.symbol("run").unwrap();
    let record = m.symbol("record").unwrap();
    let captured = m.symbol("captured").unwrap();
    let rhs = m.symbol("rhs").unwrap();
    let module = m
        .finish(
            vec![Stmt::function(
                &run,
                vec![],
                vec![
                    Stmt::mutable(&record, Expr::record(vec![num(1)])),
                    Stmt::constant(&captured, reference(&record)),
                    Stmt::function(
                        &rhs,
                        vec![],
                        vec![
                            Stmt::assign(&record, Expr::record(vec![num(2)])),
                            Stmt::return_(num(9)),
                        ],
                    ),
                    Stmt::record_write(&record, 0, Expr::call(reference(&rhs), vec![])).unwrap(),
                    Stmt::return_(Expr::record(vec![reference(&captured), reference(&record)])),
                ],
            )],
            vec![("run".into(), run)],
        )
        .unwrap();
    assert_eq!(
        run_module(
            module.source(),
            "const [old,current]=m.run(); console.log(old[0],current[0],old!==current);"
        ),
        "9 2 true\n"
    );
}

#[test]
fn signed_number_guard_round_trips_and_preserves_scope() {
    let mut m = ModuleBuilder::new();
    let value = m.symbol("value").unwrap();
    let check = m.symbol("check").unwrap();
    let body = vec![
        Stmt::check_i32(&value),
        Stmt::return_(Expr::binary(
            Binary::ShiftRight,
            Expr::local(&value),
            Expr::i32(31),
        )),
    ];
    let module = m
        .finish(
            vec![Stmt::function(&check, vec![value.clone()], body)],
            vec![("check".into(), check)],
        )
        .unwrap();
    assert_eq!(
        module.scopes().unresolved,
        ["Number", "Object", "RangeError"]
    );
    assert_eq!(
        run_module(
            module.source(),
            "console.log(m.check(-2147483648), m.check(2147483647))"
        ),
        "-1 0\n"
    );
    let other = ModuleBuilder::new();
    assert!(other.finish(vec![Stmt::check_i32(&value)], vec![]).is_err());
}

#[test]
fn binary64_literals_round_trip_without_nonfinite_globals() {
    let mut m = ModuleBuilder::new();
    let constants = m.symbol("constants").unwrap();
    let x = m.symbol("x").unwrap();
    let values = [
        0.0,
        -0.0,
        f64::from_bits(1),
        -f64::MAX,
        0.1,
        1.0000000000000002,
        f64::INFINITY,
        f64::NEG_INFINITY,
        f64::from_bits(0x7ff8000000000001),
    ];
    let array = Expr::record(values.map(|v| Expr::f64_bits(v.to_bits())).to_vec());
    let module = m
        .finish(
            vec![Stmt::function(
                &constants,
                vec![x.clone()],
                vec![Stmt::check_f64(&x), Stmt::return_(array)],
            )],
            vec![("constants".into(), constants)],
        )
        .unwrap();
    assert_eq!(module.scopes().unresolved, ["TypeError"]);
    assert_eq!(
        run_module(
            module.source(),
            r#"
        const expected = [0,-0,Number.MIN_VALUE,-Number.MAX_VALUE,0.1,1+Number.EPSILON,Infinity,-Infinity,NaN];
        const got = m.constants(NaN);
        console.log(expected.every((v,i) => Object.is(v,got[i])));
    "#
        ),
        "true\n"
    );
}

#[test]
fn negative_zero_observes_once_without_coercion() {
    let mut m = ModuleBuilder::new();
    let function = m.symbol("check").unwrap();
    let object = m.symbol("Object").unwrap();
    let field = m.admit_schema_field("value");
    let expr = Expr::is_negative_zero(Expr::schema_field_read(&object, &field));
    let output = m
        .finish(
            vec![Stmt::function(
                &function,
                vec![object],
                vec![Stmt::return_(expr)],
            )],
            vec![("check".into(), function)],
        )
        .unwrap();
    assert_eq!(output.scopes().unresolved, ["Object"]);
    assert_eq!(
        run_module(
            output.source(),
            r#"
        let n=0;
        for(const x of [-0,0,0n,NaN,{valueOf(){throw 1}}]){
            if(m.check({get value(){n++; return x}})!==Object.is(x,-0)) throw 2;
        }
        console.log(n);
    "#
        ),
        "5\n"
    );
}

#[test]
fn named_callback_captures_outer_values_and_keeps_its_name_private() {
    let build = |leak: bool| {
        let mut m = ModuleBuilder::new();
        let outer = m.symbol("captured")?;
        let callback = m.symbol("callback")?;
        let parameter = m.symbol("input")?;
        let result = m.symbol("result")?;
        let expr = Expr::named_function(
            &callback,
            vec![parameter.clone()],
            vec![Stmt::return_(Expr::record(vec![
                reference(&outer),
                reference(&parameter),
                reference(&callback),
            ]))],
        );
        let mut body = vec![
            Stmt::constant(&outer, num(7)),
            Stmt::constant(&result, expr),
        ];
        if leak {
            body.push(Stmt::expression(reference(&callback)));
        }
        m.finish(body, vec![("result".into(), result)])
    };
    assert!(matches!(build(true), Err(BuildError::OutOfScope(_))));
    run_module(
        build(false).unwrap().source(),
        r#"
        const f=m.result;
        if (!f.name.endsWith("_callback") || f.length!==1 || f.prototype.constructor!==f)
            throw Error("lost callback metadata");
        const [a,b,c]=new f(13);
        if (a!==7 || b!==13 || c!==f) throw Error("wrong callback scope");
    "#,
    );
}
