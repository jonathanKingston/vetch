//! Single-use continuations in forward-only graphs. Bind SSA symbols in
//! topological order, then splice bodies in reverse order. No expression
//! (including an unused effectful instruction) is substituted or duplicated.
use core_ir::{Edge, Function, Terminator, ValueId};
use js_tooling::{BuildError, ModuleBuilder, Stmt, Symbol};
use std::collections::BTreeMap;

#[derive(Default)]
pub(super) struct Plan {
    names: Vec<BTreeMap<ValueId, Symbol>>,
    pub bodies: BTreeMap<usize, Vec<Stmt>>,
    inline: Vec<bool>,
}

impl Plan {
    pub fn new<'a>(
        m: &mut ModuleBuilder,
        ir: &'a Function,
        cyclic: bool,
        inline_forward: bool,
    ) -> Result<Self, BuildError> {
        // Bound both nested JS branches and repeated moves of a long chain.
        if !(inline_forward || cfg!(feature = "compact-control")) || cyclic || ir.blocks.len() > 64
        {
            return Ok(Self::default());
        }
        let mut incoming = vec![vec![]; ir.blocks.len()];
        for (from, block) in ir.blocks.iter().enumerate() {
            let mut visit = |edge: &'a Edge, payload| {
                incoming[edge.target.0].push((from, payload, &edge.arguments));
            };
            match &block.terminator {
                Terminator::Jump(e) => visit(e, false),
                Terminator::Branch { yes, no, .. } => {
                    visit(yes, false);
                    visit(no, false);
                }
                Terminator::MatchOptionalRecord { some, none, .. } => {
                    visit(some, true);
                    visit(none, false);
                }
                Terminator::MatchResult { ok, err, .. } => {
                    visit(ok, true);
                    visit(err, true);
                }
                _ => {}
            }
        }
        // Leave projections as actual call arguments: even a discarded payload
        // can observe a getter. Two arms of one branch count as two uses.
        let single = |edges: &Vec<_>| matches!(edges.as_slice(), [(_, false, _)]);
        if !incoming.iter().any(single) {
            return Ok(Self::default());
        }
        let mut plan = Self::default();
        for (block, edges) in ir.blocks.iter().zip(incoming) {
            let mut vars = BTreeMap::new();
            let inline = single(&edges);
            for (i, &(v, _)) in block.parameters.iter().enumerate() {
                let name = if inline {
                    let (source, _, args) = &edges[0];
                    plan.names[*source][&args[i]].clone()
                } else {
                    m.symbol("argument")?
                };
                vars.insert(v, name);
            }
            for instruction in &block.instructions {
                vars.insert(instruction.result, m.symbol("value")?);
            }
            plan.names.push(vars);
            plan.inline.push(inline);
        }
        Ok(plan)
    }

    pub fn inline(&self, index: usize) -> bool {
        self.inline.get(index).copied().unwrap_or(false)
    }

    pub fn symbol(
        &self,
        m: &mut ModuleBuilder,
        block: usize,
        id: ValueId,
        hint: &str,
    ) -> Result<Symbol, BuildError> {
        match self.names.get(block) {
            Some(vars) => Ok(vars[&id].clone()),
            None => m.symbol(hint),
        }
    }
}
