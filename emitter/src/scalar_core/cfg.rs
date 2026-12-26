//! Structured LLBC loops and scalar joins → local-state CFG → block-argument SSA.
//! Source locals remain names until a definite-initialization fixed point has
//! selected each block's parameters. No uninitialized Core value is invented.
use super::*;
use std::{
    collections::{BTreeSet, VecDeque},
    ptr,
};

enum End<'a> {
    Missing,
    Return,
    ExplicitPanic(&'a l::Panic),
    Assert(&'a l::AssertStatement, usize),
    Jump(usize),
    Switch(&'a l::Switch, Vec<usize>),
    MatchOptional {
        option: &'a l::Place,
        some: usize,
        none: usize,
        transfer: EdgeTransfer,
    },
}

#[derive(Clone, Copy, Default)]
struct EdgeTransfer {
    payload: Option<l::Id>,
    retired: Option<l::Id>,
}

impl EdgeTransfer {
    fn carries(self, local: l::Id, outgoing: &BTreeSet<l::Id>) -> bool {
        self.payload == Some(local) || (self.retired != Some(local) && outgoing.contains(&local))
    }
}

struct Node<'a> {
    actions: Vec<&'a l::Statement>,
    end: End<'a>,
    implicit_payload: Option<l::Id>,
}
#[derive(Default)]
struct Graph<'a> {
    nodes: Vec<Node<'a>>,
}
impl<'a> Graph<'a> {
    fn add(&mut self, actions: Vec<&'a l::Statement>, end: End<'a>) -> Result<usize> {
        if self.nodes.len() >= BLOCK_LIMIT {
            return Err("scalar Core block budget exceeded".into());
        }
        let id = self.nodes.len();
        self.nodes.push(Node {
            actions,
            end,
            implicit_payload: None,
        });
        Ok(id)
    }
    fn sequence(
        &mut self,
        statements: &'a [l::Statement],
        after: usize,
        loops: &[(usize, usize)],
        lower: &Lower<'_>,
    ) -> Result<usize> {
        let control = statements.iter().position(|s| {
            matches!(
                s.kind,
                l::StatementKind::Switch(_)
                    | l::StatementKind::Loop(_)
                    | l::StatementKind::Break(_)
                    | l::StatementKind::Continue(_)
                    | l::StatementKind::Return
                    | l::StatementKind::Assert(_)
                    | l::StatementKind::Panic(_)
            )
        });
        let Some(position) = control else {
            return self.add(statements.iter().collect(), End::Jump(after));
        };
        let actions = statements[..position].iter().collect();
        // Charge this block before descending into a long chain of joins.
        // Core block IDs are assigned later in reachable traversal order.
        let id = self.add(actions, End::Missing)?;
        let end = match &statements[position].kind {
            l::StatementKind::Return => End::Return,
            l::StatementKind::Assert(site) => {
                let next = self.sequence(&statements[position + 1..], after, loops, lower)?;
                End::Assert(site, next)
            }
            l::StatementKind::Panic(site) => End::ExplicitPanic(site),
            l::StatementKind::Break(level) | l::StatementKind::Continue(level) => {
                let &(header, exit) = loops
                    .iter()
                    .rev()
                    .nth(*level)
                    .ok_or("loop jump has no target")?;
                End::Jump(
                    if matches!(statements[position].kind, l::StatementKind::Break(_)) {
                        exit
                    } else {
                        header
                    },
                )
            }
            l::StatementKind::Switch(switch) => {
                let next = self.sequence(&statements[position + 1..], after, loops, lower)?;
                if matches!(switch.data.scrutinee, l::Scrutinee::Discriminant(_))
                    && lower.enum_dispatch_plan(switch)?.is_none()
                {
                    let plan = lower.optional_match(switch)?;
                    let payload = plan.payload.local.ok_or(
                        "ignored optional record payload requires the straight-line observer",
                    )?;
                    let payload_type = plan.payload.ty;
                    let retired = match payload_type {
                        c::Type::UInt(c::UInt::U32) => None,
                        c::Type::Record(_) => Some(plan.option_local),
                        c::Type::String if lower.option_drops.strings.takes_string(switch) => {
                            Some(plan.option_local)
                        }
                        c::Type::Str
                            if lower.option_drops.patterns.payload(plan.option_local)
                                == Some(payload) =>
                        {
                            Some(plan.option_local)
                        }
                        _ => return Err("scalar Core refuses discriminant switch".into()),
                    };
                    let none = self.sequence(&plan.none.statements, next, loops, lower)?;
                    let some = self.sequence(plan.some, next, loops, lower)?;
                    self.nodes[some].implicit_payload = Some(payload);
                    End::MatchOptional {
                        option: plan.option,
                        some,
                        none,
                        transfer: EdgeTransfer {
                            payload: Some(payload),
                            retired,
                        },
                    }
                } else {
                    let targets = switch
                        .branches
                        .iter()
                        .map(|b| self.sequence(&b.statements, next, loops, lower))
                        .collect::<Result<Vec<_>>>()?;
                    End::Switch(switch, targets)
                }
            }
            l::StatementKind::Loop(body) => {
                let exit = self.sequence(&statements[position + 1..], after, loops, lower)?;
                let header = self.add(vec![], End::Missing)?;
                let mut inner = loops.to_vec();
                inner.push((header, exit));
                let body = self.sequence(&body.statements, header, &inner, lower)?;
                self.nodes[header].end = End::Jump(body);
                End::Jump(header)
            }
            _ => unreachable!("control split"),
        };
        self.nodes[id].end = end;
        Ok(id)
    }
}
// Only Some initializes the immediate binding and, for a nominal record,
// retires the moved option. Other successors keep their ordinary state.
fn targets(end: &End<'_>) -> Vec<(usize, EdgeTransfer)> {
    match end {
        // The failure edge terminates immediately and carries no local state.
        End::Assert(_, target) | End::Jump(target) => vec![(*target, EdgeTransfer::default())],
        End::Switch(_, targets) => targets
            .iter()
            .map(|target| (*target, EdgeTransfer::default()))
            .collect(),
        End::MatchOptional {
            some,
            none,
            transfer,
            ..
        } => vec![(*none, EdgeTransfer::default()), (*some, *transfer)],
        End::Missing | End::Return | End::ExplicitPanic(_) => vec![],
    }
}
pub(super) fn contains_loop(block: &l::Block) -> bool {
    block.statements.iter().any(|s| match &s.kind {
        l::StatementKind::Loop(_) => true,
        l::StatementKind::Switch(s) => s.branches.iter().any(contains_loop),
        _ => false,
    })
}

/// Count blocks before expanding the remainder of a straight-line function
/// into each arm. Choose the joined CFG up front if the path tree would
/// exceed the same limit. Both lowerings still enforce their own budgets.
/// The canonical route counts only duplicated switch continuations, a
/// lower bound that leaves previously admitted output byte-identical.
pub(super) fn needs_joins(block: &l::Block, policy: JoinPolicy) -> bool {
    fn blocks(b: &l::Block, mut suffix: usize, policy: JoinPolicy) -> usize {
        for stmt in b.statements.iter().rev() {
            match &stmt.kind {
                l::StatementKind::Return | l::StatementKind::Panic(_) => suffix = 1,
                l::StatementKind::Assert(_) if policy == JoinPolicy::Compiler => {
                    suffix = suffix.saturating_add(2)
                }
                l::StatementKind::Switch(s) => {
                    suffix = s.branches.iter().fold(1usize, |n, arm| {
                        n.saturating_add(blocks(arm, suffix, policy))
                    });
                }
                _ => {}
            }
        }
        suffix
    }
    blocks(block, 1, policy) > BLOCK_LIMIT
}
type LocalMoves = BTreeMap<*const l::Statement, optional_records::OwnershipMove>;

fn initialized_effect(
    statement: &l::Statement,
    moves: &LocalMoves,
    initialized: &mut BTreeSet<l::Id>,
) {
    if let Some(transfer) = moves.get(&ptr::from_ref(statement)) {
        for source in &transfer.sources {
            initialized.remove(source);
        }
    }
    match &statement.kind {
        l::StatementKind::StorageLive(id) | l::StatementKind::StorageDead(id) => {
            initialized.remove(id);
        }
        l::StatementKind::Assign(place, _) => {
            if let l::PlaceKind::Local(id) = place.kind {
                initialized.insert(id);
            }
        }
        l::StatementKind::Call(call) => {
            if let l::PlaceKind::Local(id) = call.dest.kind {
                initialized.insert(id);
            }
        }
        _ => {}
    }
}

fn initialized_after(
    node: &Node<'_>,
    input: &BTreeSet<l::Id>,
    moves: &LocalMoves,
) -> BTreeSet<l::Id> {
    let mut output = input.clone();
    for statement in &node.actions {
        initialized_effect(statement, moves, &mut output);
    }
    output
}

// Reads require definite initialization, whereas introduction of an owned
// value requires vacancy on every incoming path. Both analyses use the same
// transfer; vacancy joins possible initialized states by union.
fn possibly_initialized(
    graph: &Graph<'_>,
    order: &[usize],
    predecessors: &[Vec<(usize, EdgeTransfer)>],
    entry: &Env,
    moves: &LocalMoves,
) -> Option<Vec<BTreeSet<l::Id>>> {
    let tracked: BTreeSet<_> = order
        .iter()
        .filter_map(|&node| match &graph.nodes[node].end {
            End::MatchOptional { transfer, .. } if transfer.retired.is_some() => transfer.payload,
            _ => None,
        })
        .chain(moves.values().filter_map(|transfer| transfer.destination))
        .collect();
    if tracked.is_empty() {
        return None;
    }
    let mut incoming = vec![BTreeSet::new(); order.len()];
    incoming[0].extend(
        tracked
            .iter()
            .copied()
            .filter(|local| entry.contains_key(local)),
    );
    loop {
        let outgoing: Vec<_> = order
            .iter()
            .zip(&incoming)
            .map(|(&node, locals)| initialized_after(&graph.nodes[node], locals, moves))
            .collect();
        let mut changed = false;
        for (index, candidates) in incoming.iter_mut().enumerate().skip(1) {
            for &local in &tracked {
                if predecessors[index]
                    .iter()
                    .any(|(pred, transfer)| transfer.carries(local, &outgoing[*pred]))
                {
                    changed |= candidates.insert(local);
                }
            }
        }
        if !changed {
            return Some(incoming);
        }
    }
}

pub(super) fn lower(
    lower: &mut Lower<'_>,
    body: &l::Block,
    entry_env: Env,
    entry_parameters: Vec<(c::ValueId, c::Type)>,
) -> Result<()> {
    let mut graph = Graph::default();
    let missing = graph.add(vec![], End::Missing)?;
    let root = graph.sequence(&body.statements, missing, &[], lower)?;
    // A separate entry preserves the function ABI even when the first source
    // statement is itself a loop with fewer live/initialized header locals.
    let entry = graph.add(vec![], End::Jump(root))?;
    let mut order = vec![];
    let mut ids = BTreeMap::new();
    let mut queue = VecDeque::from([entry]);
    while let Some(id) = queue.pop_front() {
        if ids.contains_key(&id) {
            continue;
        }
        ids.insert(id, order.len());
        order.push(id);
        queue.extend(
            targets(&graph.nodes[id].end)
                .into_iter()
                .map(|(target, _)| target),
        );
    }
    let mut predecessors = vec![vec![]; order.len()];
    for (id, &node) in order.iter().enumerate() {
        for (target, transfer) in targets(&graph.nodes[node].end) {
            predecessors[ids[&target]].push((id, transfer));
        }
    }
    let mut moves = LocalMoves::new();
    for &id in &order {
        for &statement in &graph.nodes[id].actions {
            if let Some(transfer) = lower.option_drops.strings.transfer(statement) {
                moves.insert(ptr::from_ref(statement), transfer.clone());
            } else if let l::StatementKind::StorageLive(id) | l::StatementKind::StorageDead(id) =
                statement.kind
                && let Some(payload) = lower.option_drops.patterns.payload(id)
            {
                moves.insert(
                    ptr::from_ref(statement),
                    optional_records::OwnershipMove {
                        sources: BTreeSet::from([payload]),
                        destination: None,
                    },
                );
            } else if let l::StatementKind::Assign(destination, value) = &statement.kind
                && let Some(transfer) = lower.optional_local_move(destination, value)?
            {
                moves.insert(
                    ptr::from_ref(statement),
                    optional_records::OwnershipMove {
                        sources: BTreeSet::from([transfer.source]),
                        destination: Some(transfer.destination),
                    },
                );
            } else if let l::StatementKind::Call(call) = &statement.kind
                && let Some(transfer) = lower.option_call_moves.get(&ptr::from_ref(call))
            {
                moves.insert(ptr::from_ref(statement), transfer.clone());
            }
        }
    }
    let top: BTreeSet<_> = lower.locals.keys().copied().collect();
    let mut incoming = vec![top; order.len()];
    incoming[0] = entry_env.keys().copied().collect();
    // Kill/gen transfer is monotone; intersections descend from all locals.
    // Every retained node is reachable from the synthetic fixed entry.
    loop {
        let outgoing: Vec<_> = order
            .iter()
            .enumerate()
            .map(|(i, &id)| initialized_after(&graph.nodes[id], &incoming[i], &moves))
            .collect();
        let mut changed = false;
        for i in 1..order.len() {
            let mut next = incoming[i].clone();
            for &(pred, transfer) in &predecessors[i] {
                next.retain(|local| transfer.carries(*local, &outgoing[pred]));
            }
            if next != incoming[i] {
                incoming[i] = next;
                changed = true;
            }
        }
        if !changed {
            break;
        }
    }
    let possibly_live = possibly_initialized(&graph, &order, &predecessors, &entry_env, &moves);
    lower.blocks = (0..order.len()).map(|_| None).collect();
    let mut environments = vec![entry_env];
    let mut parameters = vec![entry_parameters];
    for (&node, initialized) in order.iter().zip(&incoming).skip(1) {
        let mut env = Env::new();
        let mut params = vec![];
        let implicit = graph.nodes[node].implicit_payload;
        if implicit.is_some_and(|local| !initialized.contains(&local)) {
            return Err("optional loop payload is not initialized at its Some entry".into());
        }
        // The Core match binds argument zero. Explicit arguments retain the
        // usual local order with exactly that source local omitted.
        let locals = implicit
            .iter()
            .chain(initialized.iter().filter(|&&local| Some(local) != implicit));
        for &local in locals {
            // Core edges carry the allocated handle for a planned owner.
            // Source annotations still describe its Rust product type.
            let ty = lower.local_value_type(local);
            let value = lower.fresh();
            env.insert(local, (value, ty));
            params.push((value, ty));
        }
        environments.push(env);
        parameters.push(params);
    }
    for (index, &id) in order.iter().enumerate() {
        let node = &graph.nodes[id];
        let mut env = environments[index].clone();
        let mut instructions = vec![];
        let mut possible = possibly_live
            .as_ref()
            .map(|incoming| incoming[index].clone());
        for &statement in &node.actions {
            if let Some(possible) = &mut possible {
                if moves
                    .get(&ptr::from_ref(statement))
                    .is_some_and(|transfer| {
                        transfer.destination.is_some_and(|destination| {
                            possible.contains(&destination)
                                && !transfer.sources.contains(&destination)
                        })
                    })
                {
                    return Err(optional_records::LIVE_DESTINATION.into());
                }
                initialized_effect(statement, &moves, possible);
            }
            lower.effect(statement, &mut env, &mut instructions)?;
        }
        let edge = |target: usize, transfer: EdgeTransfer| -> Result<c::Edge> {
            if graph.nodes[target].implicit_payload != transfer.payload {
                return Err("optional loop payload edge mismatch".into());
            }
            let target = ids[&target];
            if transfer
                .retired
                .is_some_and(|local| incoming[target].contains(&local))
            {
                return Err("optional loop edge retains its moved subject".into());
            }
            let arguments = incoming[target]
                .iter()
                .filter(|&&local| Some(local) != transfer.payload)
                .map(|local| {
                    env.get(local)
                        .map(|v| v.0)
                        .ok_or_else(|| "uninitialized loop edge local".into())
                })
                .collect::<Result<Vec<_>>>()?;
            Ok(c::Edge {
                target: c::BlockId(target),
                arguments,
            })
        };
        let terminator = match &node.end {
            End::Missing => return Err("scalar Core path has no return".into()),
            End::Assert(site, next) => lower.assertion_branch(
                site,
                &env,
                &mut instructions,
                edge(*next, EdgeTransfer::default())?,
            )?,
            End::ExplicitPanic(site) => {
                lower.panic_inputs(site, &env)?;
                c::Terminator::Trap(c::Trap::Explicit)
            }
            End::Return => {
                c::Terminator::Return(env.get(&0).ok_or("uninitialized return local")?.0)
            }
            End::Jump(target) => c::Terminator::Jump(edge(*target, EdgeTransfer::default())?),
            End::MatchOptional {
                option,
                some,
                none,
                transfer,
            } => {
                let payload = transfer.payload.expect("typed Some edge has a payload");
                if env.contains_key(&payload)
                    || (transfer.retired.is_some()
                        && possible
                            .as_ref()
                            .is_some_and(|seen| seen.contains(&payload)))
                {
                    return Err("optional record payload requires a fresh destination".into());
                }
                let (option, ty) = lower.read_place(option, &env, &mut instructions)?;
                let some = edge(*some, *transfer)?;
                let none = edge(*none, EdgeTransfer::default())?;
                match (ty, transfer.retired) {
                    (c::Type::Option(c::OptionPayload::UInt(c::UInt::U32)), None)
                    | (
                        c::Type::Option(c::OptionPayload::Str | c::OptionPayload::String),
                        Some(_),
                    )
                    | (c::Type::OptionalRecord(_), Some(_)) => {
                        c::Terminator::MatchOptionalRecord { option, some, none }
                    }
                    _ => return Err("optional loop match type mismatch".into()),
                }
            }
            End::Switch(switch, targets) => {
                let (subject, ty) = lower.switch_subject(switch, &env, &mut instructions)?;
                let edges = targets
                    .iter()
                    .map(|&target| edge(target, EdgeTransfer::default()))
                    .collect::<Result<Vec<_>>>()?;
                switch_end(lower, switch, subject, ty, &env, &mut instructions, &edges)?
            }
        };
        lower.blocks[index] = Some(c::Block {
            parameters: parameters[index].clone(),
            instructions,
            terminator,
        });
    }
    Ok(())
}

fn switch_end(
    lower: &mut Lower<'_>,
    switch: &l::Switch,
    subject: c::ValueId,
    ty: c::Type,
    env: &Env,
    instructions: &mut Vec<c::Instruction>,
    edges: &[c::Edge],
) -> Result<c::Terminator> {
    let plan = match lower.enum_dispatch_plan(switch)? {
        Some(plan) => plan,
        None => switch_plan::validate(switch, ty)?,
    };
    let (cases, fallback) = match plan {
        switch_plan::SwitchPlan::Bool(arms) => {
            return Ok(c::Terminator::Branch {
                condition: subject,
                yes: edges[arms[1]].clone(),
                no: edges[arms[0]].clone(),
            });
        }
        switch_plan::SwitchPlan::Integer {
            cases, fallback, ..
        } => (cases, fallback),
    };
    if cases.is_empty() {
        return Ok(c::Terminator::Jump(edges[fallback].clone()));
    }
    // Additional tests carry the already evaluated subject and saved local
    // environment, while all tags for an arm share that arm's single CFG node.
    let mut tests = vec![];
    for _ in 1..cases.len() {
        if lower.blocks.len() >= BLOCK_LIMIT {
            return Err("scalar Core block budget exceeded".into());
        }
        let id = lower.blocks.len();
        lower.blocks.push(None);
        let mut test_env = Env::new();
        let mut params = vec![];
        for (&local, &(_, ty)) in env {
            let value = lower.fresh();
            test_env.insert(local, (value, ty));
            params.push((value, ty));
        }
        let value = lower.fresh();
        params.push((value, ty));
        tests.push((id, test_env, params, value));
    }
    let mut first = None;
    let mut active_env = env.clone();
    let mut active_subject = subject;
    let mut active_instructions = std::mem::take(instructions);
    let mut active_index = None;
    let mut active_parameters = vec![];
    for (i, (value, arm)) in cases.into_iter().enumerate() {
        let tag = lower.push(c::Operation::Literal(value), &mut active_instructions);
        let condition = lower.push(
            c::Operation::Compare {
                ty,
                op: c::Comparison::Equal,
                left: active_subject,
                right: tag,
            },
            &mut active_instructions,
        );
        let remap = |edge: &c::Edge| c::Edge {
            target: edge.target,
            arguments: edge
                .arguments
                .iter()
                .map(|argument| {
                    let local = env
                        .iter()
                        .find(|(_, value)| value.0 == *argument)
                        .expect("edge operand comes from saved environment")
                        .0;
                    active_env[local].0
                })
                .collect(),
        };
        let no = if let Some((id, _, _, _)) = tests.get(i) {
            let mut arguments: Vec<_> = active_env.values().map(|v| v.0).collect();
            arguments.push(active_subject);
            c::Edge {
                target: c::BlockId(*id),
                arguments,
            }
        } else {
            remap(&edges[fallback])
        };
        let end = c::Terminator::Branch {
            condition,
            yes: remap(&edges[arm]),
            no,
        };
        if let Some(index) = active_index {
            lower.blocks[index] = Some(c::Block {
                parameters: active_parameters,
                instructions: std::mem::take(&mut active_instructions),
                terminator: end,
            });
        } else {
            first = Some(end);
            *instructions = std::mem::take(&mut active_instructions);
        }
        if let Some((id, next_env, params, next_subject)) = tests.get(i) {
            active_index = Some(*id);
            active_env = next_env.clone();
            active_parameters = params.clone();
            active_subject = *next_subject;
        } else {
            break;
        }
    }
    Ok(first.unwrap_or_else(|| c::Terminator::Jump(edges[fallback].clone())))
}

#[cfg(test)]
mod tests {
    use super::*;
    #[test]
    fn fallback_only_keeps_an_earlier_unused_overflow() {
        let unsigned = c::Type::UInt(c::UInt::U32);
        let literal = |id, value| c::Instruction {
            result: c::ValueId(id),
            operation: c::Operation::Literal(c::Value::UInt {
                ty: c::UInt::U32,
                value,
            }),
        };
        let mut instructions = vec![
            literal(0, u32::MAX.into()),
            literal(1, 1),
            c::Instruction {
                result: c::ValueId(2),
                operation: c::Operation::Binary {
                    ty: c::UInt::U32,
                    op: c::Arithmetic::Add,
                    overflow: c::Overflow::Checked,
                    left: c::ValueId(0),
                    right: c::ValueId(1),
                },
            },
        ];
        let source_type =
            l::Type::Scalar(l::Scalar::Integer(l::IntegerType::Unsigned("U32".into())));
        let switch = l::Switch {
            data: l::SwitchData {
                scrutinee: l::Scrutinee::Value(l::Operand::Const(l::Untagged::Untagged(
                    l::Constant {
                        ty: l::Untagged::Untagged(source_type),
                        kind: l::ConstantKind::Integer(l::IntegerConstant::Unsigned(
                            "U32".into(),
                            "0".into(),
                        )),
                    },
                ))),
                branches: vec![],
                fallback: Some(0),
            },
            branches: vec![l::Block { statements: vec![] }],
        };
        let mut lower = Lower {
            body_regions: 0,
            storage_plan: None,
            type_only: false,
            arrays: Default::default(),
            slice_plan: byte_slices::Plan::default(),
            vector_loans: Default::default(),
            vector_appends: Default::default(),
            option_captures: Default::default(),
            option_call_moves: Default::default(),
            option_source_locals: Default::default(),
            fresh_records: Default::default(),
            optional_parameters: Default::default(),
            text_views: Default::default(),
            moved_vectors: super::moved_vectors::Plan::default(),
            option_drops: super::optional_drops::Plan::default(),
            records: &RecordContext::default(),
            calls: &BTreeMap::new(),
            locals: BTreeMap::new(),
            next: 3,
            blocks: vec![None],
        };
        let terminator = switch_end(
            &mut lower,
            &switch,
            c::ValueId(0),
            unsigned,
            &Env::new(),
            &mut instructions,
            &[c::Edge {
                target: c::BlockId(1),
                arguments: vec![],
            }],
        )
        .unwrap();
        let function = c::Function {
            parameters: vec![],
            result: unsigned,
            blocks: vec![
                c::Block {
                    parameters: vec![],
                    instructions,
                    terminator,
                },
                c::Block {
                    parameters: vec![],
                    instructions: vec![literal(3, 7)],
                    terminator: c::Terminator::Return(c::ValueId(3)),
                },
            ],
        }
        .validate(c::PointerWidth::Bits64)
        .unwrap();
        assert_eq!(
            function.execute(&[]),
            Err(c::ExecutionError::Trap(c::Trap::Overflow))
        );
    }
}
