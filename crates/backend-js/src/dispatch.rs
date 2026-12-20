//! Incoming block parameters for the local dispatch loop.
use crate::host_imports::{Target, Targets};
use core_ir::{Block, Edge, Function, Operation, Terminator};
use js_tooling::{BuildError, Expr, ModuleBuilder, Stmt, Symbol};

pub(super) enum Incoming {
    Array(Symbol),
    Slots(Vec<Symbol>),
}

// Bound the extra function-local bindings and the per-edge dependency scan.
const MAX_SLOTS: usize = 32;

impl Incoming {
    pub(super) fn new(m: &mut ModuleBuilder, ir: &Function) -> Result<Self, BuildError> {
        if cfg!(feature = "compact-dispatch") {
            let width = ir
                .blocks
                .iter()
                .map(|b| b.parameters.len())
                .max()
                .unwrap_or(0);
            if width <= MAX_SLOTS {
                return Ok(Self::Slots(
                    (0..width)
                        .map(|_| m.symbol("slot"))
                        .collect::<Result<_, _>>()?,
                ));
            }
        }
        Ok(Self::Array(m.symbol("incoming")?))
    }

    pub(super) fn initialize(&self, params: &[Symbol], body: &mut Vec<Stmt>) {
        match self {
            Self::Array(name) => body.push(Stmt::mutable(
                name,
                Expr::record(params.iter().map(Expr::local).collect()),
            )),
            Self::Slots(slots) => {
                // A target can only read its own validated parameter prefix.
                for (i, slot) in slots.iter().enumerate() {
                    body.push(Stmt::mutable(
                        slot,
                        params.get(i).map_or_else(Expr::unit, Expr::local),
                    ));
                }
            }
        }
    }

    pub(super) fn parameter(
        &self,
        m: &mut ModuleBuilder,
        block: &Block,
        i: usize,
        hosts: &Targets,
        body: &mut Vec<Stmt>,
    ) -> Result<Symbol, BuildError> {
        let value = match self {
            Self::Array(name) => Expr::record_field(Expr::local(name), i)?,
            Self::Slots(slots) => {
                if !needs_snapshot(block, i, hosts) {
                    return Ok(slots[i].clone());
                }
                Expr::local(&slots[i])
            }
        };
        let name = m.symbol("argument")?;
        body.push(Stmt::constant(&name, value));
        Ok(name)
    }

    pub(super) fn transfer(&self, block: &Block, edge: &Edge, arguments: Vec<Expr>) -> Vec<Stmt> {
        let slots = match self {
            Self::Slots(slots) => slots,
            Self::Array(name) => return vec![Stmt::assign(name, Expr::record(arguments))],
        };
        // Only an explicit SSA operand can be an identity move. A leading
        // payload projection may observe a getter or throw, even if unused.
        let offset = arguments.len() - edge.arguments.len();
        let mut body = vec![];
        for (i, value) in arguments.into_iter().enumerate() {
            if i >= offset
                && block
                    .parameters
                    .get(i)
                    .is_some_and(|p| p.0 == edge.arguments[i - offset])
            {
                continue;
            }
            body.push(Stmt::assign(&slots[i], value));
        }
        body
    }
}

/// Checked wire operations require immutable operands throughout the
/// length check and the subsequent read or removal.
pub(super) fn checked_operand(block: &Block, i: usize, hosts: &Targets) -> bool {
    let id = block.parameters[i].0;
    block
        .instructions
        .iter()
        .any(|instr| match &instr.operation {
            Operation::VectorIndex { vector, index }
            | Operation::WireVectorIndex { vector, index } => id == *vector || id == *index,
            Operation::HostCall {
                capability,
                arguments,
            } => {
                matches!(
                    hosts.entries.get(&capability.0),
                    Some(Target::ExternalIndexRecord | Target::ExternalRemove { .. })
                ) && arguments.contains(&id)
            }
            _ => false,
        })
}

fn needs_snapshot(block: &Block, i: usize, hosts: &Targets) -> bool {
    let id = block.parameters[i].0;
    if checked_operand(block, i, hosts) {
        return true;
    }
    // Writes proceed left to right. Save slot i before any write if a
    // later destination needs its old value, including on a back edge.
    let later = |edge: &Edge, payload: bool| {
        edge.arguments
            .iter()
            .skip(i + 1 - usize::from(payload))
            .any(|&arg| arg == id)
    };
    match &block.terminator {
        Terminator::Jump(edge) => later(edge, false),
        Terminator::Branch { yes, no, .. } => later(yes, false) || later(no, false),
        Terminator::MatchOptionalRecord { some, none, .. } => {
            later(some, true) || later(none, false)
        }
        Terminator::MatchResult { ok, err, .. } => later(ok, true) || later(err, true),
        Terminator::Return(_) | Terminator::Trap(_) => false,
    }
}
