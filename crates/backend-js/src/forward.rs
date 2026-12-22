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

/// Mark functions that can reach a recursive call. Repeatedly remove
/// functions with no remaining outgoing calls. This also marks callers
/// leading into a cycle, but never unrelated callees. Count parallel call
/// sites separately on both sides. No recursion in the compiler itself.
pub(super) fn recursive_paths(unit: &core_ir::CompilationUnit) -> Vec<bool> {
    let functions = unit.functions();
    let count = functions.len();
    if unit.boundary() != core_ir::Boundary::CheckedRustScalars
        || !unit.host_capabilities().is_empty()
        || unit.external_abi().is_some()
        || !unit.records().is_empty()
        || !unit.enums().is_empty()
    {
        return vec![false; count];
    }
    let mut incoming = vec![Vec::new(); count];
    let mut remaining = vec![0usize; count];
    for (caller, function) in functions.iter().enumerate() {
        for block in &function.ir().blocks {
            for instruction in &block.instructions {
                if let core_ir::Operation::Call { function, .. } = instruction.operation {
                    incoming[function.0].push(caller);
                    remaining[caller] += 1;
                }
            }
        }
    }
    let mut leaves: Vec<_> = (0..count).filter(|&i| remaining[i] == 0).collect();
    while let Some(leaf) = leaves.pop() {
        for &caller in &incoming[leaf] {
            remaining[caller] -= 1;
            if remaining[caller] == 0 {
                leaves.push(caller);
            }
        }
    }
    remaining.into_iter().map(|n| n != 0).collect()
}
