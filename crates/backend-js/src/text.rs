//! AST-built Rust text operations on an admitted primitive string.
use core_ir::RUST_WHITE_SPACE_RANGES;
use js_tooling::{Binary, BuildError, Expr, ModuleBuilder, Stmt, Symbol};

/// One primitive-string predicate for a module of scalar text operations.
/// Byte-view boundaries independently check their UTF-8 byte length.
pub(crate) fn argument_guard(
    module: &mut ModuleBuilder,
    declarations: &mut Vec<Stmt>,
) -> Result<Symbol, BuildError> {
    let guard = module.symbol("isRustText")?;
    let value = module.symbol("text")?;
    declarations.push(Stmt::function(
        &guard,
        vec![value.clone()],
        vec![Stmt::return_(Expr::well_formed_text(&value))],
    ));
    Ok(guard)
}

pub(crate) fn trim_helper(
    module: &mut ModuleBuilder,
    declarations: &mut Vec<Stmt>,
) -> Result<Symbol, BuildError> {
    let whitespace = module.symbol("rustWhitespace")?;
    let character = module.symbol("character")?;
    let mut tests = Vec::new();
    for (first, last) in RUST_WHITE_SPACE_RANGES {
        let accepted = vec![Stmt::return_(Expr::boolean(true))];
        if first == last {
            tests.push(Stmt::if_else(
                Expr::binary(Binary::Equal, Expr::local(&character), Expr::string(first)),
                accepted,
                vec![],
            ));
        } else {
            tests.push(Stmt::if_else(
                Expr::binary(
                    Binary::GreaterEqual,
                    Expr::local(&character),
                    Expr::string(first),
                ),
                vec![Stmt::if_else(
                    Expr::binary(
                        Binary::LessEqual,
                        Expr::local(&character),
                        Expr::string(last),
                    ),
                    accepted,
                    vec![],
                )],
                vec![],
            ));
        }
    }
    tests.push(Stmt::return_(Expr::boolean(false)));
    declarations.push(Stmt::function(&whitespace, vec![character], tests));

    let function = module.symbol("trimRustStr")?;
    let input = module.symbol("input")?;
    let index = module.numeric_index("index")?;
    let unit = module.symbol("unit")?;
    let kept = module.symbol("kept")?;
    let pending = module.symbol("pendingWhitespace")?;
    let plus = |left: &Symbol, right: &Symbol| {
        Expr::binary(Binary::Add, Expr::local(left), Expr::local(right))
    };
    let mut body = Vec::new();
    if cfg!(feature = "compact-control") {
        // A nonempty primitive whose two edge units are not Rust whitespace
        // is already trimmed. Neither half of a surrogate pair is whitespace.
        // Never probe an empty string or introduce reads on a host object.
        let clear = |unit| Expr::logical_not(Expr::call(Expr::local(&whitespace), vec![unit]));
        let unchanged = Expr::logical_or(
            Expr::binary(Binary::Equal, Expr::local(&input), Expr::string("")),
            Expr::logical_and(
                clear(Expr::record_field(Expr::local(&input), 0)?),
                clear(Expr::text_last_unit(&input)),
            ),
        );
        body.push(Stmt::if_else(
            Expr::logical_and(
                Expr::typeof_is(Expr::local(&input), js_tooling::Typeof::String),
                unchanged,
            ),
            vec![Stmt::return_(Expr::local(&input))],
            vec![],
        ));
    }
    // Keep whitespace only once a later character proves it was interior.
    // Every whitespace scalar is a single UTF-16 unit; neither half of a
    // surrogate pair matches the predicate, so pairs survive intact.
    body.extend([
        Stmt::mutable(&kept, Expr::string("")),
        Stmt::mutable(&pending, Expr::string("")),
        Stmt::for_each_index(
            &input,
            &index,
            vec![
                Stmt::constant(&unit, Expr::indexed_read(&input, &index)),
                Stmt::if_else(
                    Expr::call(Expr::local(&whitespace), vec![Expr::local(&unit)]),
                    vec![
                        Stmt::if_else(
                            Expr::binary(Binary::NotEqual, Expr::local(&kept), Expr::string("")),
                            vec![Stmt::assign(&pending, plus(&pending, &unit))],
                            vec![],
                        ),
                        Stmt::continue_(),
                    ],
                    vec![],
                ),
                Stmt::assign(
                    &kept,
                    Expr::binary(Binary::Add, plus(&kept, &pending), Expr::local(&unit)),
                ),
                Stmt::assign(&pending, Expr::string("")),
            ],
        ),
        Stmt::return_(Expr::local(&kept)),
    ]);
    declarations.push(Stmt::function(&function, vec![input], body));
    Ok(function)
}

pub(crate) fn replace_helper(
    m: &mut ModuleBuilder,
    declarations: &mut Vec<Stmt>,
) -> Result<Symbol, BuildError> {
    let function = m.symbol("replaceRustStr")?;
    let text = m.symbol("input")?;
    let pattern = m.symbol("pattern")?;
    let replacement = m.symbol("replacement")?;
    let output = m.symbol("output")?;
    let index = m.numeric_index("index")?;
    let code = m.symbol("unit")?;
    let rest = m.symbol("remaining")?;
    let found = m.symbol("found")?;
    let plus = |right| Expr::binary(Binary::Add, Expr::local(&output), right);
    // For an empty pattern, emit before each scalar and once at the end.
    // A low surrogate is the only noninitial code unit in well-formed text.
    let empty = vec![
        Stmt::for_each_index(
            &text,
            &index,
            vec![
                Stmt::constant(&code, Expr::text_code_unit(&text, &index)),
                Stmt::if_else(
                    Expr::logical_or(
                        Expr::binary(Binary::Less, Expr::local(&code), Expr::number(0xdc00)?),
                        Expr::binary(Binary::Greater, Expr::local(&code), Expr::number(0xdfff)?),
                    ),
                    vec![Stmt::assign(&output, plus(Expr::local(&replacement)))],
                    vec![],
                ),
                Stmt::assign(&output, plus(Expr::indexed_read(&text, &index))),
            ],
        ),
        Stmt::return_(plus(Expr::local(&replacement))),
    ];
    // A nonempty well-formed pattern always advances. Do not rescan inserted
    // text or interpret dollar substitutions in a replacement string.
    let body = vec![
        Stmt::mutable(&output, Expr::string("")),
        Stmt::if_else(
            Expr::binary(Binary::Equal, Expr::local(&pattern), Expr::string("")),
            empty,
            vec![],
        ),
        Stmt::mutable(&rest, Expr::local(&text)),
        Stmt::while_(
            Expr::boolean(true),
            vec![
                Stmt::constant(&found, Expr::text_index_of(&rest, &pattern)),
                Stmt::if_else(
                    Expr::binary(Binary::Less, Expr::local(&found), Expr::number(0)?),
                    vec![Stmt::return_(plus(Expr::local(&rest)))],
                    vec![],
                ),
                Stmt::assign(
                    &output,
                    Expr::binary(
                        Binary::Add,
                        plus(Expr::text_before_match(&rest, &found)),
                        Expr::local(&replacement),
                    ),
                ),
                Stmt::assign(&rest, Expr::text_after_match(&rest, &found, &pattern)),
            ],
        ),
    ];
    declarations.push(Stmt::function(
        &function,
        vec![text, pattern, replacement],
        body,
    ));
    Ok(function)
}

mod scalar_pushes;
mod vector_literals;

#[derive(Debug, PartialEq)]
enum Item {
    Argument(usize),
    Row(Vec<(String, usize)>),
}

/// Ordered formal indices, recovered from Core's checked SSA values.
/// Each append must consume the preceding result. Neither that result nor
/// any intermediate receiver may be used in another operation.
pub(super) struct Fresh {
    arity: usize,
    appends: Vec<Item>,
    formal_name: &'static str,
}

fn plan(ir: &core_ir::Function) -> Option<Fresh> {
    use core_ir::{Operation, Terminator, Type, VectorElement};
    let [block] = ir.blocks.as_slice() else {
        return None;
    };
    let (empty, rest) = block.instructions.split_first()?;
    if ir.result != Type::Vector(VectorElement::String)
        || !matches!(
            empty.operation,
            Operation::VectorEmpty(VectorElement::String)
        )
        || ir
            .parameters
            .iter()
            .copied()
            .ne(block.parameters.iter().map(|(_, ty)| *ty))
    {
        return None;
    }
    let mut receiver = empty.result;
    let mut appends = Vec::new();
    match (block.parameters.as_slice(), rest) {
        ([], []) => {}
        ([(arg, Type::String)], [push]) if matches!(push.operation,Operation::VectorAppend{vector,value} if vector==receiver && value==*arg) =>
        {
            appends.push(Item::Argument(0));
            receiver = push.result;
        }
        (args, steps)
            if !args.is_empty()
                && !steps.is_empty()
                && steps.len().is_multiple_of(2)
                && args.iter().all(|(_, ty)| *ty == Type::Str) =>
        {
            for pair in steps.as_chunks::<2>().0 {
                let Operation::StringFromStr(x) = pair[0].operation else {
                    return None;
                };
                let index = args.iter().position(|(id, _)| *id == x)?;
                if !matches!(pair[1].operation,Operation::VectorAppend{vector,value} if vector==receiver && value==pair[0].result)
                {
                    return None;
                }
                appends.push(Item::Argument(index));
                receiver = pair[1].result;
            }
        }
        _ => return None,
    }
    matches!(block.terminator,Terminator::Return(x) if x==receiver).then_some(Fresh {
        arity: ir.parameters.len(),
        formal_name: "text",
        appends,
    })
}

pub(super) enum VectorReturn {
    Literal(vector_literals::Constructor),
    Fresh(Fresh),
    Transfer,
}

fn direct_move(ir: &core_ir::Function) -> bool {
    use core_ir::{Terminator, Type, VectorElement};
    let ty = Type::Vector(VectorElement::String);
    let [block] = ir.blocks.as_slice() else {
        return false;
    };
    ir.parameters == [ty]
        && ir.result == ty
        && block.instructions.is_empty()
        && matches!((block.parameters.as_slice(),&block.terminator), ([(arg,t)],Terminator::Return(value)) if t==&ty && arg==value)
}

/// The declaration writer must admit exactly the same vector inputs as
/// the checked JS boundary. The positions refer to this validated unit.
pub fn text_vector_transfers(unit: &core_ir::CompilationUnit) -> std::collections::BTreeSet<usize> {
    vector_exports(unit)
        .into_iter()
        .filter_map(|(id, plan)| matches!(plan, VectorReturn::Transfer).then_some(id))
        .collect()
}

// Only a closed public producer can give its native receiver to JS. No
// private caller may ever see a value changed by a user-supplied push.
pub(super) fn vector_exports(
    unit: &core_ir::CompilationUnit,
) -> std::collections::BTreeMap<usize, VectorReturn> {
    use core_ir::{Boundary, Operation};
    let mut fresh = std::collections::BTreeMap::new();
    let primitive =
        unit.boundary() == Boundary::CheckedRustScalars && unit.external_abi().is_none();
    if (!primitive && unit.boundary() != Boundary::CheckedRustStrings)
        || !unit.host_capabilities().is_empty()
    {
        return fresh;
    }
    for export in unit.exports() {
        let id = export.function.0;
        let ir = unit.functions()[id].ir();
        if primitive {
            if let Some(constructor) = vector_literals::Constructor::check(ir) {
                fresh.insert(id, VectorReturn::Literal(constructor));
            } else if let Some(producer) = scalar_pushes::plan(ir, unit.records()) {
                fresh.insert(id, VectorReturn::Fresh(producer));
            }
        } else if let Some(producer) = plan(ir) {
            fresh.insert(id, VectorReturn::Fresh(producer));
        } else if unit.external_abi().is_none() && direct_move(ir) {
            fresh.insert(id, VectorReturn::Transfer);
        }
    }
    if !fresh.is_empty() {
        for f in unit.functions() {
            for b in &f.ir().blocks {
                for step in &b.instructions {
                    if let Operation::Call { function, .. } = step.operation {
                        fresh.remove(&function.0);
                    }
                }
            }
        }
    }
    fresh
}

/// All scalar guards have already run. Conversion from a validated
/// borrowed string is identity here. Preserve method lookup, receiver,
/// ignored return value, throws and any mutations the call made.
pub(super) fn vector_return(
    module: &mut ModuleBuilder,
    entry: &Symbol,
    plan: &VectorReturn,
) -> Result<Option<Stmt>, BuildError> {
    // A literal uses the checked scalar arguments directly in its public entry.
    if matches!(plan, VectorReturn::Literal(_)) {
        return Ok(None);
    }
    vector_kernel(module, entry, plan).map(Some)
}

fn vector_kernel(
    module: &mut ModuleBuilder,
    entry: &Symbol,
    plan: &VectorReturn,
) -> Result<Stmt, BuildError> {
    let VectorReturn::Fresh(producer) = plan else {
        let input = module.symbol("array")?;
        return Ok(Stmt::function(
            entry,
            vec![input.clone()],
            vec![Stmt::return_(Expr::local(&input))],
        ));
    };
    if producer.appends.is_empty() {
        return Ok(Stmt::function(
            entry,
            vec![],
            vec![Stmt::return_(Expr::record(vec![]))],
        ));
    }
    let inputs = (0..producer.arity)
        .map(|_| module.symbol(producer.formal_name))
        .collect::<Result<Vec<_>, _>>()?;
    let array = module.symbol("array")?;
    let mut body = vec![Stmt::constant(&array, Expr::record(vec![]))];
    // A getter or an earlier push may have changed the next method.
    for item in &producer.appends {
        let value = match item {
            Item::Argument(index) => Expr::local(&inputs[*index]),
            Item::Row(fields) => {
                // Construct the public object before its observable method lookup.
                let row = module.symbol("row")?;
                let fields = fields
                    .iter()
                    .map(|(name, index)| (name.clone(), Expr::local(&inputs[*index])))
                    .collect();
                body.push(Stmt::constant(&row, Expr::object(fields)?));
                Expr::local(&row)
            }
        };
        body.push(Stmt::expression(Expr::array_push_one(&array, value)));
    }
    body.push(Stmt::return_(Expr::local(&array)));
    Ok(Stmt::function(entry, inputs, body))
}

pub(super) fn vector_guard(
    m: &mut ModuleBuilder,
    decls: &mut Vec<Stmt>,
    width: core_ir::PointerWidth,
) -> Result<js_tooling::SchemaType, BuildError> {
    use js_tooling::{ArrayLength, SchemaType};
    let (lengths, guard) = match width {
        core_ir::PointerWidth::Bits32 => ArrayLength::checked32(m)?,
        core_ir::PointerWidth::Bits64 => ArrayLength::checked(m)?,
    };
    let (text, check) = SchemaType::text(m)?;
    let (list, validate) = SchemaType::vector_with_length(m, &text, &lengths)?;
    decls.extend([guard, check, validate]);
    Ok(list)
}

#[cfg(test)]
mod fresh_tests {
    use super::vector_exports;
    use core_ir::{
        Block, Boundary, CompilationUnit, Export, Function, FunctionId, Instruction, Operation,
        PointerWidth, Terminator, Type, ValueId, VectorElement,
    };

    fn producer() -> Function {
        let v = ValueId;
        Function {
            parameters: vec![Type::Str],
            result: Type::Vector(VectorElement::String),
            blocks: vec![Block {
                parameters: vec![(v(5), Type::Str)],
                instructions: vec![
                    Instruction {
                        result: v(9),
                        operation: Operation::VectorEmpty(VectorElement::String),
                    },
                    Instruction {
                        result: v(12),
                        operation: Operation::StringFromStr(v(5)),
                    },
                    Instruction {
                        result: v(13),
                        operation: Operation::VectorAppend {
                            vector: v(9),
                            value: v(12),
                        },
                    },
                ],
                terminator: Terminator::Return(v(13)),
            }],
        }
    }

    #[test]
    fn transfer_requires_a_closed_identity() {
        let ty = Type::Vector(VectorElement::String);
        let mut f = Function {
            parameters: vec![ty],
            result: ty,
            blocks: vec![Block {
                parameters: vec![(ValueId(6), ty)],
                instructions: vec![],
                terminator: Terminator::Return(ValueId(6)),
            }],
        };
        let checked = |fs, boundary| {
            let unit = CompilationUnit::validate(
                fs,
                vec![Export {
                    name: "send".into(),
                    function: FunctionId(0),
                }],
                boundary,
                PointerWidth::Bits64,
            )
            .unwrap();
            super::text_vector_transfers(&unit)
        };
        let mode = Boundary::CheckedRustStrings;
        assert!(checked(vec![f.clone()], mode).contains(&0));
        assert!(checked(vec![f.clone()], Boundary::CheckedRustScalars).is_empty());
        let mut caller = f.clone();
        caller.blocks[0].instructions.push(Instruction {
            result: ValueId(9),
            operation: Operation::Call {
                function: FunctionId(0),
                arguments: vec![ValueId(6)],
            },
        });
        caller.blocks[0].terminator = Terminator::Return(ValueId(9));
        assert!(checked(vec![f.clone(), caller], mode).is_empty());
        f.blocks[0].instructions.push(Instruction {
            result: ValueId(8),
            operation: Operation::VectorEmpty(VectorElement::String),
        });
        assert!(checked(vec![f], mode).is_empty());
    }

    #[test]
    fn sequence_uses_each_immediate_predecessor() {
        let mut f = producer();
        f.parameters.push(Type::Str);
        let b = &mut f.blocks[0];
        b.parameters.push((ValueId(15), Type::Str));
        b.instructions.extend([
            Instruction {
                result: ValueId(17),
                operation: Operation::StringFromStr(ValueId(15)),
            },
            Instruction {
                result: ValueId(19),
                operation: Operation::VectorAppend {
                    vector: ValueId(13),
                    value: ValueId(17),
                },
            },
        ]);
        b.terminator = Terminator::Return(ValueId(19));
        assert_eq!(
            super::plan(&f).unwrap().appends,
            [super::Item::Argument(0), super::Item::Argument(1)]
        );
        for (receiver, value) in [(9, 17), (13, 12)] {
            f.blocks[0].instructions[4].operation = Operation::VectorAppend {
                vector: ValueId(receiver),
                value: ValueId(value),
            };
            assert!(super::plan(&f).is_none());
        }
    }

    #[test]
    fn requires_the_only_append_and_no_internal_caller() {
        let export = Export {
            name: "singleton".into(),
            function: FunctionId(0),
        };
        let classify = |functions| {
            let unit = CompilationUnit::validate(
                functions,
                vec![export.clone()],
                Boundary::CheckedRustStrings,
                PointerWidth::Bits64,
            )
            .unwrap();
            vector_exports(&unit)
        };
        assert_eq!(
            classify(vec![producer()]).into_keys().collect::<Vec<_>>(),
            [0]
        );
        let mut direct = producer();
        direct.parameters = vec![Type::String];
        direct.blocks[0].parameters[0].1 = Type::String;
        direct.blocks[0].instructions.remove(1);
        direct.blocks[0].instructions[1].operation = Operation::VectorAppend {
            vector: ValueId(9),
            value: ValueId(5),
        };
        assert!(classify(vec![direct.clone()]).contains_key(&0));
        direct.blocks[0].terminator = Terminator::Return(ValueId(9));
        assert!(classify(vec![direct.clone()]).is_empty());
        direct.blocks[0].instructions.truncate(1);
        assert!(classify(vec![direct.clone()]).is_empty());
        direct.parameters.clear();
        direct.blocks[0].parameters.clear();
        assert!(classify(vec![direct]).contains_key(&0));

        let mut empty = producer();
        empty.blocks[0].terminator = Terminator::Return(ValueId(9));
        assert!(classify(vec![empty]).is_empty());
        let mut extra = producer();
        extra.blocks[0].instructions.push(Instruction {
            result: ValueId(14),
            operation: Operation::StringFromStr(ValueId(5)),
        });
        assert!(classify(vec![extra]).is_empty());
        let mut caller = producer();
        caller.blocks[0].instructions = vec![Instruction {
            result: ValueId(13),
            operation: Operation::Call {
                function: FunctionId(0),
                arguments: vec![ValueId(5)],
            },
        }];
        assert!(classify(vec![producer(), caller]).is_empty());
    }
}
