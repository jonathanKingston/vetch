use js_tooling::{BuildError, Expr, ModuleBuilder, Stmt};

#[test]
fn labelled_loops_and_blocks_print_and_validate_their_targets() {
    let mut m = ModuleBuilder::new();
    let run = m.symbol("run").unwrap();
    let outer = m.label("loop").unwrap();
    let join = m.label("join").unwrap();
    let body = vec![Stmt::labeled_loop(
        &outer,
        vec![
            Stmt::labeled_block(
                &join,
                vec![
                    Stmt::if_then(Expr::boolean(true), vec![Stmt::break_to(&join)]),
                    Stmt::continue_to(&outer),
                ],
            ),
            Stmt::return_(Expr::number(1).unwrap()),
        ],
    )];
    let module = m
        .finish(
            vec![Stmt::function(&run, vec![], body)],
            vec![("run".into(), run)],
        )
        .unwrap();
    let source = module.source();
    assert!(source.contains(": while (true)"), "{source}");
    assert!(source.contains("break $s2_join;"), "{source}");
    assert!(source.contains("continue $s1_loop;"), "{source}");
}

#[test]
fn labels_refuse_outside_targets_and_continue_to_a_block() {
    let check = |make: &dyn Fn(&mut ModuleBuilder) -> Vec<Stmt>| {
        let mut m = ModuleBuilder::new();
        let run = m.symbol("run").unwrap();
        let body = make(&mut m);
        m.finish(vec![Stmt::function(&run, vec![], body)], vec![])
            .map(|_| ())
    };
    // continue may only target a loop.
    assert!(matches!(
        check(&|m| {
            let l = m.label("join").unwrap();
            vec![Stmt::labeled_block(&l, vec![Stmt::continue_to(&l)])]
        }),
        Err(BuildError::UnknownLabel(_))
    ));
    // A label is visible only inside its statement.
    assert!(matches!(
        check(&|m| {
            let l = m.label("join").unwrap();
            vec![Stmt::labeled_block(&l, vec![]), Stmt::break_to(&l)]
        }),
        Err(BuildError::UnknownLabel(_))
    ));
    // A nested function cannot leave through an outer label.
    assert!(matches!(
        check(&|m| {
            let l = m.label("loop").unwrap();
            let inner = m.symbol("inner").unwrap();
            vec![Stmt::labeled_loop(
                &l,
                vec![Stmt::function(&inner, vec![], vec![Stmt::break_to(&l)])],
            )]
        }),
        Err(BuildError::UnknownLabel(_))
    ));
}
