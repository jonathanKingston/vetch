//! Checked u64 operations on BigInt operands. The guard must precede the
//! shift, including when the count would be too large to allocate a result.
use core_ir::ShiftDirection;
use js_tooling::{Binary, BuildError, Expr, ModuleBuilder, Stmt, Symbol};
use std::collections::BTreeMap;

#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
pub(super) enum Op {
    Add,
    Sub,
    Mul,
    Shift(ShiftDirection),
}

impl Op {
    fn helper(self, m: &mut ModuleBuilder, name: &Symbol) -> Result<Stmt, BuildError> {
        let a = m.symbol("left")?;
        let b = m.symbol("right")?;
        let binary = |op| Expr::binary(op, Expr::local(&a), Expr::local(&b));
        let check = |condition| Stmt::if_else(condition, vec![Stmt::rust_panic()], vec![]);
        let body = match self {
            Self::Shift(direction) => {
                let value = match direction {
                    ShiftDirection::Left => Expr::binary(
                        Binary::Rem,
                        binary(Binary::ShiftLeft),
                        Expr::bigint(1u128 << 64),
                    ),
                    ShiftDirection::Right => binary(Binary::ShiftRight),
                };
                vec![
                    check(Expr::binary(
                        Binary::LessEqual,
                        Expr::bigint(64),
                        Expr::local(&b),
                    )),
                    Stmt::return_(value),
                ]
            }
            Self::Add | Self::Sub | Self::Mul => {
                let result = m.symbol("result")?;
                let (op, test, bound) = match self {
                    Self::Add => (Binary::Add, Binary::Greater, u64::MAX),
                    Self::Sub => (Binary::Sub, Binary::Less, 0),
                    Self::Mul => (Binary::Mul, Binary::Greater, u64::MAX),
                    Self::Shift(_) => unreachable!(),
                };
                vec![
                    Stmt::constant(&result, binary(op)),
                    check(Expr::binary(
                        test,
                        Expr::local(&result),
                        Expr::bigint(u128::from(bound)),
                    )),
                    Stmt::return_(Expr::local(&result)),
                ]
            }
        };
        Ok(Stmt::function(name, vec![a, b], body))
    }

    pub(super) fn call(
        self,
        m: &mut ModuleBuilder,
        decls: &mut Vec<Stmt>,
        helpers: &mut BTreeMap<Self, Symbol>,
        a: &Symbol,
        b: &Symbol,
    ) -> Result<Expr, BuildError> {
        if let std::collections::btree_map::Entry::Vacant(entry) = helpers.entry(self) {
            let name = m.symbol(match self {
                Self::Add => "checkedAddU64",
                Self::Sub => "checkedSubU64",
                Self::Mul => "checkedMulU64",
                Self::Shift(ShiftDirection::Left) => "checkedShlU64",
                Self::Shift(ShiftDirection::Right) => "checkedShrU64",
            })?;
            decls.push(self.helper(m, &name)?);
            entry.insert(name);
        }
        Ok(Expr::call(
            Expr::local(&helpers[&self]),
            vec![Expr::local(a), Expr::local(b)],
        ))
    }
}
