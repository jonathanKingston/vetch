use core_ir::procedures::*;
use std::collections::BTreeMap;

const WORD: Type = Type::Number(Scalar::U32);
const BOOL: Type = Type::Number(Scalar::Bool);

fn check(locals: Vec<Type>, args: usize, body: Vec<Step>) -> Result<Checked, String> {
    let f = Function { args, locals, body };
    Checked::new(
        BTreeMap::from([(7, f)]),
        Layouts::new(),
        vec![(7, "run".into())],
        false,
    )
}

fn copy(to: Id, from: Id) -> Step {
    Step::Set(
        Place::Local(to),
        Expression::Use(Operand::Load(Place::Local(from))),
    )
}

fn choose(yes: Vec<Step>, no: Vec<Step>) -> Step {
    Step::Switch {
        test: Operand::Load(Place::Local(1)),
        discriminant: false,
        cases: vec![(Literal::Bool(true), 0)],
        fallback: Some(1),
        arms: vec![yes, no],
    }
}

#[test]
fn branches_intersect_only_fallthrough_paths() {
    let join = |no| {
        check(
            vec![WORD, BOOL, WORD, WORD],
            2,
            vec![choose(vec![copy(3, 2)], no), copy(0, 3), Step::Return],
        )
    };
    join(vec![copy(0, 2), Step::Return]).unwrap();
    assert!(join(vec![]).unwrap_err().contains("uninitialised local 3"));
    assert!(
        check(vec![WORD, WORD], 1, vec![copy(0, 1)])
            .unwrap_err()
            .contains("falls through")
    );
}

#[test]
fn labelled_breaks_and_back_edges_keep_storage_lifetimes() {
    let cycle = |again| {
        check(
            vec![WORD, BOOL, WORD],
            2,
            vec![
                Step::Loop(vec![Step::Loop(vec![
                    copy(0, 2),
                    choose(vec![Step::Break(1)], again),
                ])]),
                Step::Return,
            ],
        )
    };
    cycle(vec![Step::Continue(1)]).unwrap();
    assert!(
        cycle(vec![Step::Clear(2), Step::Continue(1)])
            .unwrap_err()
            .contains("uninitialised local 2")
    );
    assert!(
        cycle(vec![Step::Clear(0), Step::Break(1)])
            .unwrap_err()
            .contains("uninitialised local 0")
    );
    assert!(
        cycle(vec![Step::Continue(2)])
            .unwrap_err()
            .contains("invalid loop jump")
    );
}

#[test]
fn reject_unknown_calls_bad_literals_and_mixed_widths() {
    let run = |e| {
        check(
            vec![WORD, WORD],
            1,
            vec![Step::Set(Place::Local(0), e), Step::Return],
        )
    };
    let arg = Operand::Load(Place::Local(1));
    assert!(
        run(Expression::Call(8, vec![arg.clone()]))
            .unwrap_err()
            .contains("missing procedure")
    );
    assert!(
        run(Expression::Call(7, vec![]))
            .unwrap_err()
            .contains("invalid arguments")
    );
    for n in [-1, 1_i128 << 32] {
        assert!(
            run(Expression::Use(Operand::Literal(Literal::Integer(
                Scalar::U32,
                n
            ))))
            .unwrap_err()
            .contains("out of range")
        );
    }
    for (op, mode, b) in [
        (Binary::Add, Overflow::Panic, Scalar::U8),
        (Binary::Rem, Overflow::Wrap, Scalar::U32),
        (Binary::Or, Overflow::Option, Scalar::U32),
    ] {
        assert!(
            run(Expression::Binary(
                Scalar::U32,
                op,
                mode,
                arg.clone(),
                Operand::Literal(Literal::Integer(b, 2))
            ))
            .unwrap_err()
            .contains("invalid binary")
        );
    }
}

#[test]
fn shared_references_cannot_be_written_or_exported_as_scalars() {
    let shared = Type::Ref {
        mutable: false,
        to: Box::new(WORD),
    };
    assert!(
        check(vec![WORD, shared.clone()], 1, vec![])
            .unwrap_err()
            .contains("export needs scalars")
    );
    let body = vec![
        Step::Set(
            Place::Local(2),
            Expression::Borrow {
                source: Place::Local(1),
                mutable: false,
            },
        ),
        Step::Set(
            Place::Deref(Box::new(Place::Local(2))),
            Expression::Use(Operand::Load(Place::Local(1))),
        ),
        copy(0, 1),
        Step::Return,
    ];
    assert!(
        check(vec![WORD, WORD, shared], 1, body)
            .unwrap_err()
            .contains("invalid reference")
    );
}

#[test]
fn nominal_layouts_and_exhaustiveness_are_required() {
    let sum = Type::Product(Layout::Enum(9), vec![]);
    assert!(
        check(vec![WORD, sum], 0, vec![])
            .unwrap_err()
            .contains("layout arity")
    );
    let invalid = Type::Product(Layout::Option, vec![]);
    assert!(
        check(vec![WORD, invalid], 0, vec![])
            .unwrap_err()
            .contains("layout arity")
    );
    let mut sw = choose(vec![Step::Return], vec![Step::Return]);
    if let Step::Switch { fallback, .. } = &mut sw {
        *fallback = None;
    }
    assert!(
        check(vec![BOOL, BOOL], 1, vec![copy(0, 1), sw])
            .unwrap_err()
            .contains("invalid fallback")
    );
}
