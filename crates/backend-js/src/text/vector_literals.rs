//! Public, fresh vectors of copied integers. All inputs are checked before
//! allocation. No input array, private caller or intermediate alias can
//! observe the result, so it needs no second public array conversion.
use core_ir::{Function, Operation, Terminator, Type, UInt, Value, VectorElement};
use js_tooling::{BuildError, Expr, ModuleBuilder, Stmt};
use std::collections::BTreeMap;

#[derive(Clone, Copy)]
pub(crate) enum Item {
    Argument(usize),
    Literal(u64),
}

pub(crate) enum Constructor {
    List(Vec<Item>),
    Repeat(Item, Item),
}

impl Constructor {
    pub(crate) fn check(ir: &Function) -> Option<Self> {
        let Type::Vector(VectorElement::UInt(UInt::U8 | UInt::U32)) = ir.result else {
            return None;
        };
        let [block] = ir.blocks.as_slice() else {
            return None;
        };
        let (last, prefix) = block.instructions.split_last()?;
        if !matches!(block.terminator, Terminator::Return(id) if id == last.result)
            || !ir
                .parameters
                .iter()
                .all(|ty| matches!(ty, Type::UInt(UInt::U8 | UInt::U32)))
        {
            return None;
        }
        let mut origins: BTreeMap<_, _> = block
            .parameters
            .iter()
            .enumerate()
            .map(|(i, (id, _))| (*id, Item::Argument(i)))
            .collect();
        for step in prefix {
            let Operation::Literal(Value::UInt {
                ty: UInt::U8 | UInt::U32,
                value,
            }) = step.operation
            else {
                return None;
            };
            origins.insert(step.result, Item::Literal(value));
        }
        match &last.operation {
            Operation::VectorEmpty(_) => Some(Self::List(vec![])),
            Operation::VectorLiteral { values, .. } => Some(Self::List(
                values
                    .iter()
                    .map(|v| origins.get(v).copied())
                    .collect::<Option<_>>()?,
            )),
            Operation::VectorRepeat { value, count, .. } => {
                Some(Self::Repeat(*origins.get(value)?, *origins.get(count)?))
            }
            _ => None,
        }
    }

    pub(crate) fn emit(
        &self,
        module: &mut ModuleBuilder,
        args: &[Expr],
    ) -> Result<Vec<Stmt>, BuildError> {
        let read = |item: &Item| match *item {
            Item::Argument(index) => Ok(args[index].clone()),
            Item::Literal(value) => Expr::number(value),
        };
        Ok(match self {
            Self::List(items) => vec![Stmt::return_(Expr::record(
                items.iter().map(read).collect::<Result<_, _>>()?,
            ))],
            Self::Repeat(value, count) => {
                let output = module.symbol("array")?;
                vec![
                    Stmt::mutable(&output, Expr::record(vec![])),
                    Stmt::assign(
                        &output,
                        Expr::array_repeat(module, read(value)?, read(count)?)?,
                    ),
                    Stmt::return_(Expr::local(&output)),
                ]
            }
        })
    }
}
