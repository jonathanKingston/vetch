//! Structured control flow for reducible multi-block functions (compact control).
//!
//! This follows Ramsey's "Beyond Relooper" (ICFP 2022): walk the dominator
//! tree, nest each merge child of a node in a labelled block that the node's
//! code leaves with `break`, and wrap every loop header in a labelled
//! `while (true)` that back edges re-enter with `continue`. A block with one
//! forward predecessor is emitted in place, once, at that edge. Each block
//! body is lowered exactly once, so no instruction is duplicated and every
//! instruction keeps its order on each path.
//!
//! Core blocks only read their own parameters and instructions. Parameters of
//! loop headers and merge points become `let` slots, declared before the
//! labelled statement that every incoming edge is nested in. A transfer writes
//! the slots left to right after capturing any old slot value that a later
//! destination still reads, then jumps. Other blocks alias their
//! predecessor's evaluated arguments. Every emitted path ends in a return,
//! throw, `break` or `continue`, so no labelled body falls through.
use core_ir::{Block, Edge, Function, Operation, Terminator};
use js_tooling::{BuildError, Expr, Label, ModuleBuilder, Stmt, Symbol};
use std::collections::{BTreeMap, BTreeSet};

/// Bound the nesting depth of emitted labelled statements and recursion.
const MAX_BLOCKS: usize = 1024;

pub(super) fn successors(terminator: &Terminator) -> Vec<&Edge> {
    match terminator {
        Terminator::Jump(e) => vec![e],
        Terminator::Branch { yes, no, .. } => vec![yes, no],
        Terminator::MatchOptionalRecord { some, none, .. } => vec![some, none],
        Terminator::MatchResult { ok, err, .. } => vec![ok, err],
        Terminator::Return(_) | Terminator::Trap(_) => vec![],
    }
}

/// Whether a forward-only graph has a join or a payload edge, which forward
/// continuations would still lower as separate block functions. Without
/// one (and within their 64-block limit), forward continuations already
/// yield a single function, so keep their exact bytes (the certified Aeneas
/// compact scanner wrapper is one such function).
pub(super) fn needs_structure(ir: &Function) -> bool {
    // Forward continuations only plan functions of at most 64 blocks.
    if ir.blocks.len() > 64 {
        return true;
    }
    let mut incoming = vec![(0usize, false); ir.blocks.len()];
    for block in &ir.blocks {
        let mut visit = |e: &Edge, payload: bool| {
            let entry = &mut incoming[e.target.0];
            entry.0 += 1;
            entry.1 |= payload;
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
            Terminator::Return(_) | Terminator::Trap(_) => {}
        }
    }
    incoming
        .iter()
        .skip(1)
        .any(|&(count, payload)| count != 1 || payload)
}

pub(super) struct Shape {
    /// Reachable blocks in reverse postorder; dominators come first.
    pub order: Vec<usize>,
    rank: Vec<usize>,
    header: Vec<bool>,
    merge: Vec<bool>,
    /// The forward predecessor of a block emitted in place.
    pub single: Vec<Option<usize>>,
    children: Vec<Vec<usize>>,
    /// Nearest strictly dominating loop header, i.e. the enclosing JS loop.
    enclosing: Vec<Option<usize>>,
}

impl Shape {
    /// `None` for an irreducible or oversized graph; the caller keeps the
    /// dispatch loop for it.
    pub fn new(ir: &Function) -> Option<Self> {
        let n = ir.blocks.len();
        if !cfg!(feature = "compact-control") || n == 0 || n > MAX_BLOCKS {
            return None;
        }
        let succ: Vec<Vec<usize>> = ir
            .blocks
            .iter()
            .map(|b| {
                successors(&b.terminator)
                    .iter()
                    .map(|e| e.target.0)
                    .collect()
            })
            .collect();
        // Iterative depth-first postorder from the entry block.
        let mut seen = vec![false; n];
        let mut post = Vec::with_capacity(n);
        let mut stack = vec![(0usize, 0usize)];
        seen[0] = true;
        while let Some((b, i)) = stack.pop() {
            if let Some(&s) = succ[b].get(i) {
                stack.push((b, i + 1));
                if !seen[s] {
                    seen[s] = true;
                    stack.push((s, 0));
                }
            } else {
                post.push(b);
            }
        }
        // Keep the dispatch loop, which lowers every block, for dead code.
        if post.len() != n {
            return None;
        }
        let order: Vec<usize> = post.into_iter().rev().collect();
        let mut rank = vec![usize::MAX; n];
        for (r, &b) in order.iter().enumerate() {
            rank[b] = r;
        }
        let mut preds = vec![vec![]; n];
        for &b in &order {
            for &s in &succ[b] {
                preds[s].push(b);
            }
        }
        // Cooper, Harvey and Kennedy's iterative dominators over ranks.
        let mut idom = vec![usize::MAX; n];
        idom[0] = 0;
        let intersect = |idom: &[usize], mut a: usize, mut b: usize| {
            while a != b {
                while rank[a] > rank[b] {
                    a = idom[a];
                }
                while rank[b] > rank[a] {
                    b = idom[b];
                }
            }
            a
        };
        let mut changed = true;
        while changed {
            changed = false;
            for &b in order.iter().skip(1) {
                let mut new = usize::MAX;
                for &p in &preds[b] {
                    if idom[p] != usize::MAX {
                        new = if new == usize::MAX {
                            p
                        } else {
                            intersect(&idom, p, new)
                        };
                    }
                }
                if idom[b] != new {
                    idom[b] = new;
                    changed = true;
                }
            }
        }
        let dominates = |a: usize, mut b: usize| loop {
            if a == b {
                return true;
            }
            if b == 0 {
                return false;
            }
            b = idom[b];
        };
        let mut header = vec![false; n];
        let mut forward = vec![0usize; n];
        let mut single = vec![None; n];
        for &b in &order {
            for &s in &succ[b] {
                if rank[s] <= rank[b] {
                    // A retreating edge must be a back edge to a dominator.
                    if !dominates(s, b) {
                        return None;
                    }
                    header[s] = true;
                } else {
                    // Two arms to one target are two incoming edges.
                    forward[s] += 1;
                    single[s] = Some(b);
                }
            }
        }
        let merge: Vec<bool> = forward.iter().map(|&c| c >= 2).collect();
        for b in 0..n {
            if merge[b] || header[b] || b == 0 {
                single[b] = None;
            }
        }
        let mut children = vec![vec![]; n];
        let mut enclosing = vec![None; n];
        for &b in order.iter().skip(1) {
            let parent = idom[b];
            children[parent].push(b);
            enclosing[b] = if header[parent] {
                Some(parent)
            } else {
                enclosing[parent]
            };
        }
        Some(Self {
            order,
            rank,
            header,
            merge,
            single,
            children,
            enclosing,
        })
    }

    /// Parameters live in mutable slots rather than aliases.
    pub fn slotted(&self, block: usize) -> bool {
        self.header[block] || self.merge[block]
    }
}

pub(super) enum Arg {
    /// An evaluated SSA value, passed by its binding.
    Local(Symbol),
    /// A payload projection, evaluated on the edge before any slot write.
    Eval(Expr),
}

pub(super) struct Out {
    pub target: usize,
    pub args: Vec<Arg>,
}

pub(super) enum Exit {
    Done(Stmt),
    Jump(Out),
    Branch(Expr, Out, Out),
}

pub(super) struct Emitter<'a> {
    pub shape: &'a Shape,
    ir: &'a Function,
    /// Inner loop header -> unique in-place step emitted after that loop.
    steps: BTreeMap<usize, usize>,
    pub bodies: Vec<Option<Vec<Stmt>>>,
    pub exits: Vec<Option<Exit>>,
    pub slots: Vec<Vec<Symbol>>,
    pub loops: BTreeMap<usize, Label>,
    pub joins: BTreeMap<usize, Label>,
}

impl Emitter<'_> {
    pub fn new<'a>(
        m: &mut ModuleBuilder,
        shape: &'a Shape,
        ir: &'a Function,
    ) -> Result<Emitter<'a>, BuildError> {
        let n = ir.blocks.len();
        let mut slots = vec![vec![]; n];
        let mut loops = BTreeMap::new();
        let mut joins = BTreeMap::new();
        for &b in &shape.order {
            if shape.slotted(b) {
                slots[b] = ir.blocks[b]
                    .parameters
                    .iter()
                    .map(|_| m.symbol("slot"))
                    .collect::<Result<_, _>>()?;
            }
            if shape.header[b] {
                loops.insert(b, m.label("loop")?);
            }
            if shape.merge[b] {
                joins.insert(b, m.label("join")?);
            }
        }
        Ok(Emitter {
            shape,
            ir,
            steps: BTreeMap::new(),
            bodies: (0..n).map(|_| None).collect(),
            exits: (0..n).map(|_| None).collect(),
            slots,
            loops,
            joins,
        })
    }

    pub fn is_mutable(&self, symbol: &Symbol) -> bool {
        self.slots
            .iter()
            .flatten()
            .any(|s| s.generated_name() == symbol.generated_name())
    }

    /// The arguments of the unique forward edge into an in-place block.
    pub fn take_arguments(&mut self, block: usize) -> Vec<Arg> {
        let pred = self.shape.single[block].expect("in-place block");
        let out = match self.exits[pred].as_mut().expect("predecessor precedes") {
            Exit::Jump(out) => out,
            Exit::Branch(_, yes, no) => {
                if yes.target == block {
                    yes
                } else {
                    no
                }
            }
            Exit::Done(_) => unreachable!("an edge leaves the predecessor"),
        };
        debug_assert_eq!(out.target, block);
        let args = std::mem::take(&mut out.args);
        // A single-predecessor latch that jumps straight to the outer
        // header can follow the inner loop. Only its original incoming
        // edge may break that loop. All other paths still transfer away.
        let step = &self.ir.blocks[block];
        if let Some(inner) = self.shape.enclosing[block]
            && let Terminator::Jump(next) = &step.terminator
            && self.shape.enclosing[inner] == Some(next.target.0)
            && visible_after_loop(step, next, &args, &self.slots[inner])
        {
            self.steps.entry(inner).or_insert(block);
        }
        args
    }

    /// The whole function body, starting at the entry block.
    pub fn function_body(
        &mut self,
        m: &mut ModuleBuilder,
        parameters: &[Symbol],
    ) -> Result<Vec<Stmt>, BuildError> {
        let mut body = vec![];
        if self.shape.slotted(0) {
            for (slot, p) in self.slots[0].iter().zip(parameters) {
                body.push(Stmt::mutable(slot, Expr::local(p)));
            }
        }
        body.extend(self.tree(m, 0)?);
        Ok(body)
    }

    fn tree(&mut self, m: &mut ModuleBuilder, x: usize) -> Result<Vec<Stmt>, BuildError> {
        let mut joins: Vec<usize> = self.shape.children[x]
            .iter()
            .copied()
            .filter(|&c| self.shape.merge[c])
            .collect();
        // The latest join is outermost, so its code comes last.
        joins.sort_by_key(|&c| std::cmp::Reverse(self.shape.rank[c]));
        let inner = self.within(m, x, &joins)?;
        let Some(label) = self.loops.get(&x) else {
            return Ok(inner);
        };
        let mut body = vec![Stmt::labeled_loop(label, inner)];
        if let Some(&step) = self.steps.get(&x) {
            body.extend(self.tree(m, step)?);
        }
        Ok(body)
    }

    fn within(
        &mut self,
        m: &mut ModuleBuilder,
        x: usize,
        joins: &[usize],
    ) -> Result<Vec<Stmt>, BuildError> {
        let Some((&y, rest)) = joins.split_first() else {
            return self.node(m, x);
        };
        let mut body: Vec<Stmt> = self.slots[y]
            .iter()
            .map(|slot| Stmt::mutable(slot, Expr::unit()))
            .collect();
        let inner = self.within(m, x, rest)?;
        body.push(Stmt::labeled_block(&self.joins[&y], inner));
        body.extend(self.tree(m, y)?);
        Ok(body)
    }

    fn node(&mut self, m: &mut ModuleBuilder, x: usize) -> Result<Vec<Stmt>, BuildError> {
        let mut body = self.bodies[x].take().expect("each block is emitted once");
        match self.exits[x].take().expect("lowered block") {
            Exit::Done(stmt) => body.push(stmt),
            Exit::Jump(out) => body.extend(self.edge(m, x, out)?),
            Exit::Branch(test, yes, no) => {
                let yes = self.edge(m, x, yes)?;
                let no = self.edge(m, x, no)?;
                // Both arms end in a transfer: the longer one needs no else.
                if yes.len() <= no.len() {
                    body.push(Stmt::if_then(test, yes));
                    body.extend(no);
                } else {
                    body.push(Stmt::if_then(Expr::logical_not(test), no));
                    body.extend(yes);
                }
            }
        }
        Ok(body)
    }

    fn edge(
        &mut self,
        m: &mut ModuleBuilder,
        from: usize,
        out: Out,
    ) -> Result<Vec<Stmt>, BuildError> {
        let t = out.target;
        if !self.shape.slotted(t) {
            if let Some(inner) = self.shape.enclosing[t]
                && self.steps.get(&inner) == Some(&t)
            {
                return Ok(vec![Stmt::break_to(&self.loops[&inner])]);
            }
            // The target's parameters were bound from these arguments.
            return self.tree(m, t);
        }
        let back = self.shape.rank[t] <= self.shape.rank[from];
        let slots = self.slots[t].clone();
        let mut body = vec![];
        if !back && !self.shape.merge[t] {
            // The only entry into a loop header declares its slots.
            for (slot, arg) in slots.iter().zip(out.args) {
                body.push(Stmt::mutable(slot, read(arg)));
            }
            body.extend(self.tree(m, t)?);
            return Ok(body);
        }
        body.extend(parallel_move(m, &slots, out.args)?);
        body.push(if back {
            Stmt::continue_to(&self.loops[&t])
        } else {
            Stmt::break_to(&self.joins[&t])
        });
        Ok(body)
    }
}

/// The inner header slots are declared outside its loop. The condition
/// and other iteration-local bindings go out of scope on break. LLBC can
/// forward dead parameters for those bindings, so inspect actual uses.
/// A payload projection is observable even if its parameter is unused.
fn visible_after_loop(block: &Block, next: &Edge, args: &[Arg], slots: &[Symbol]) -> bool {
    let mut hidden = BTreeSet::new();
    for ((id, _), arg) in block.parameters.iter().zip(args) {
        let Arg::Local(local) = arg else { return false };
        if !slots
            .iter()
            .any(|slot| slot.generated_name() == local.generated_name())
        {
            hidden.insert(*id);
        }
    }
    next.arguments.iter().all(|id| !hidden.contains(id))
        && block.instructions.iter().all(|i| match &i.operation {
            Operation::Literal(_) => true,
            Operation::Copy(value) | Operation::Not(value) => !hidden.contains(value),
            Operation::Binary { left, right, .. } | Operation::Compare { left, right, .. } => {
                !hidden.contains(left) && !hidden.contains(right)
            }
            _ => false,
        })
}

fn read(arg: Arg) -> Expr {
    match arg {
        Arg::Local(s) => Expr::local(&s),
        Arg::Eval(e) => e,
    }
}

/// Write `args` to `slots` in order with the semantics of a simultaneous
/// assignment. Identity moves are omitted. A slot read by a later argument
/// is captured before the first write.
fn parallel_move(
    m: &mut ModuleBuilder,
    slots: &[Symbol],
    args: Vec<Arg>,
) -> Result<Vec<Stmt>, BuildError> {
    let position: BTreeMap<&str, usize> = slots
        .iter()
        .enumerate()
        .map(|(i, s)| (s.generated_name(), i))
        .collect();
    let identity = |dst: usize, arg: &Arg| matches!(arg, Arg::Local(s) if position.get(s.generated_name()) == Some(&dst));
    // Slots written before a later argument reads them.
    let mut captured = BTreeSet::new();
    for (dst, arg) in args.iter().enumerate() {
        if let Arg::Local(s) = arg
            && let Some(&src) = position.get(s.generated_name())
            && src < dst
            && !identity(src, &args[src])
        {
            captured.insert(src);
        }
    }
    let mut body = vec![];
    let mut saved = BTreeMap::new();
    for src in captured {
        let old = m.symbol("saved")?;
        body.push(Stmt::constant(&old, Expr::local(&slots[src])));
        saved.insert(src, old);
    }
    for (dst, arg) in args.into_iter().enumerate() {
        if identity(dst, &arg) {
            continue;
        }
        let value = match arg {
            Arg::Local(s) => match position.get(s.generated_name()) {
                Some(src) if *src < dst && saved.contains_key(src) => Expr::local(&saved[src]),
                _ => Expr::local(&s),
            },
            Arg::Eval(e) => e,
        };
        body.push(Stmt::assign(&slots[dst], value));
    }
    Ok(body)
}
