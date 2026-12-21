//! Recover the decision tree from each checked, acyclic Core graph.
//! Only a fresh tag observation may refine a functional leaf. Keep the
//! arithmetic, receiver identity and projected operands from Aeneas.
use super::*;

mod lower;

const REFUSE: &str = "expected ordered binary payload decisions";
const MISMATCH: &str = "functional decisions disagree with source payload observations";

#[derive(Debug, Copy, Clone, PartialEq, Eq)]
struct Field {
    arg: usize,
    variant: usize,
    index: usize,
}

#[derive(Debug, Clone, PartialEq, Eq)]
enum Decision {
    Select(usize, Vec<Decision>),
    Equal(Field, u32, Box<Decision>, Box<Decision>),
    Literal(u32),
    Read(Field),
    Add(Field, Field),
}

// A tuple projection only recovers an argument identity. A row is
// introduced on the Some edge of a single variant test. Scalar values
// forwarded to cleanup blocks cannot be used as another observation.
#[derive(Clone, Copy, PartialEq, Eq)]
enum Origin {
    Arg(usize),
    Tuple,
    Row(usize, usize),
    Dead,
}

#[derive(Clone, Copy)]
enum Step {
    Slot(usize, usize),
    Field(Field),
    Literal(u32),
    Equal(Id, Id),
    Add(Id, Id),
}

type Origins = BTreeMap<Id, Origin>;
type Steps = Vec<(Id, Step)>;

fn scan(b: &Block, args: Vec<Origin>) -> Result<(Origins, Steps)> {
    if args.len() != b.parameters.len() {
        return Err(REFUSE.into());
    }
    let mut names: BTreeMap<_, _> = b.parameters.iter().map(|p| p.0).zip(args).collect();
    let mut steps = vec![];
    for ins in &b.instructions {
        let step = match &ins.operation {
            Op::Record { fields, .. }
                if fields.len() == 2
                    && fields
                        .iter()
                        .enumerate()
                        .all(|(i, f)| names.get(f) == Some(&Origin::Arg(i))) =>
            {
                names.insert(ins.result, Origin::Tuple);
                continue;
            }
            Op::RecordField { record, field } => match names[record] {
                Origin::Arg(i) => Step::Slot(i, *field),
                Origin::Row(arg, variant) => Step::Field(Field {
                    arg,
                    variant,
                    index: *field,
                }),
                Origin::Tuple if *field < 2 => {
                    names.insert(ins.result, Origin::Arg(*field));
                    continue;
                }
                _ => return Err(REFUSE.into()),
            },
            Op::Literal(c::Value::UInt {
                ty: c::UInt::U32,
                value,
            }) => Step::Literal(u32::try_from(*value).map_err(|_| REFUSE)?),
            Op::Compare {
                ty: WORD,
                op: c::Comparison::Equal,
                left,
                right,
            } => Step::Equal(*left, *right),
            Op::Binary {
                ty: c::UInt::U32,
                op: c::Arithmetic::Add,
                overflow: c::Overflow::Checked,
                left,
                right,
            } => Step::Add(*left, *right),
            _ => return Err(REFUSE.into()),
        };
        names.insert(ins.result, Origin::Dead);
        steps.push((ins.result, step));
    }
    Ok((names, steps))
}

#[derive(Debug)]
enum Node {
    Arm(Decision),
    Test(usize, usize, Decision, Box<Node>),
    Trap,
}

impl Node {
    fn decision(self, count: usize) -> Result<Decision> {
        let mut node = self;
        if let Self::Arm(tree) = node {
            return Ok(tree);
        }
        let mut arms = vec![];
        let Self::Test(receiver, ..) = node else {
            return Err(REFUSE.into());
        };
        for i in 0..count {
            let Self::Test(arg, slot, arm, rest) = node else {
                return Err(REFUSE.into());
            };
            if arg != receiver || slot != i {
                return Err(REFUSE.into());
            }
            arms.push(arm);
            node = *rest;
        }
        if !matches!(node, Self::Trap) {
            return Err(REFUSE.into());
        }
        Ok(Decision::Select(receiver, arms))
    }
}

struct Reader<'a> {
    f: &'a Function,
    visited: BTreeSet<usize>,
    count: usize,
}

impl Reader<'_> {
    fn read(&mut self, index: usize, args: Vec<Origin>, depth: usize) -> Result<Node> {
        // A validated graph can still be cyclic or have joins. This profile
        // only accepts trees, with a bounded number of dispatches per path.
        if depth > 96 || !self.visited.insert(index) {
            return Err(REFUSE.into());
        }
        let b = self.f.blocks.get(index).ok_or(REFUSE)?;
        let (env, steps) = scan(b, args)?;
        let count = self.count;
        let mut visit = |edge: &Edge, payload: Option<Origin>| {
            let next = payload
                .into_iter()
                .chain(edge.arguments.iter().map(|v| env[v]))
                .collect();
            self.read(edge.target.0, next, depth + 1)
        };
        let tree = match (steps.as_slice(), &b.terminator) {
            ([], End::Jump(edge)) => return visit(edge, None),
            ([], End::Trap(c::Trap::Explicit)) => return Ok(Node::Trap),
            ([(v, Step::Slot(arg, slot))], End::MatchOptionalRecord { option, some, none })
                if v == option =>
            {
                let arm = visit(some, Some(Origin::Row(*arg, *slot)))?.decision(count)?;
                let rest = visit(none, None)?;
                return Ok(Node::Test(*arg, *slot, arm, Box::new(rest)));
            }
            (
                [
                    (a, Step::Field(x)),
                    (b, Step::Literal(n)),
                    (c, Step::Equal(l, r)),
                ],
                End::Branch { condition, yes, no },
            ) if (a, b, c) == (l, r, condition) => {
                let on = visit(yes, None)?.decision(count)?;
                let off = visit(no, None)?.decision(count)?;
                Decision::Equal(*x, *n, Box::new(on), Box::new(off))
            }
            ([(v, Step::Literal(n))], End::Return(out)) if v == out => Decision::Literal(*n),
            ([(v, Step::Field(f))], End::Return(out)) if v == out => Decision::Read(*f),
            (
                [
                    (a, Step::Field(x)),
                    (b, Step::Field(y)),
                    (c, Step::Add(l, r)),
                ],
                End::Return(out),
            ) if (a, b, c) == (l, r, out) && x != y => Decision::Add(*x, *y),
            _ => return Err(REFUSE.into()),
        };
        Ok(Node::Arm(tree))
    }
}

fn decode(f: &Function, count: usize) -> Result<Decision> {
    let mut reader = Reader {
        f,
        visited: BTreeSet::new(),
        count,
    };
    let node = reader.read(0, vec![Origin::Arg(0), Origin::Arg(1)], 0)?;
    if reader.visited.len() != f.blocks.len() {
        return Err(REFUSE.into());
    }
    node.decision(count)
}

impl Decision {
    fn find(&self, other: &Self) -> Option<&Self> {
        if self == other {
            return Some(self);
        }
        match self {
            Self::Select(_, arms) => arms.iter().find_map(|arm| arm.find(other)),
            Self::Equal(_, _, on, off) => on.find(other).or_else(|| off.find(other)),
            _ => None,
        }
    }

    // Charon may keep a fallthrough match that the pure extractor
    // flattened. A fresh observation is allowed only on the same receiver,
    // with a literal-only table present in the authenticated functional
    // tree, and the exact same answer for the already selected variant.
    fn observe(
        &self,
        source: &Self,
        root: &Self,
        selected: Option<(usize, usize)>,
    ) -> Result<Self> {
        match (self, source) {
            (Self::Select(a, x), Self::Select(b, y)) if a == b && x.len() == y.len() => {
                let arms = x
                    .iter()
                    .zip(y)
                    .enumerate()
                    .map(|(i, (p, q))| p.observe(q, root, Some((*a, i))))
                    .collect::<Result<_>>()?;
                Ok(Self::Select(*a, arms))
            }
            (Self::Equal(x, n, on, off), Self::Equal(y, m, yes, no)) if (x, n) == (y, m) => {
                Ok(Self::Equal(
                    *x,
                    *n,
                    Box::new(on.observe(yes, root, selected)?),
                    Box::new(off.observe(no, root, selected)?),
                ))
            }
            (Self::Literal(_), Self::Select(arg, table))
                if selected.is_some_and(|(a, i)| a == *arg && table.get(i) == Some(self))
                    && table.iter().all(|item| matches!(item, Self::Literal(_))) =>
            {
                root.find(source)
                    .cloned()
                    .ok_or_else(|| MISMATCH.to_owned())
            }
            _ if self == source => Ok(self.clone()),
            _ => Err(MISMATCH.into()),
        }
    }
}

pub(super) fn kernel(
    plan: &mut Plan,
    functional: &Function,
    original: &Function,
    count: usize,
) -> Result<Function> {
    let pure = decode(functional, count)?;
    let source = decode(original, count)?;
    if !matches!(pure, Decision::Select(0, _)) {
        return Err(REFUSE.into());
    }
    let tree = pure.observe(&source, &pure, None)?;
    Ok(lower::compile(plan, &tree))
}

#[cfg(test)]
mod tests {
    use super::Decision::{self, Literal, Select};

    #[test]
    fn fresh_dispatch_needs_the_same_argument_and_stable_answer() {
        let table = Select(1, vec![Literal(4), Literal(7)]);
        let root = Select(0, vec![table.clone(), Literal(4)]);
        let refine = |index| Literal(4).observe(&table, &root, Some(index));
        assert_eq!(refine((1, 0)).unwrap(), table);
        assert!(refine((0, 0)).is_err());
        assert!(refine((1, 1)).is_err());
        assert!(Literal(4).observe(&table, &root, None).is_err());
    }

    #[test]
    fn unseen_tables_and_additional_field_reads_are_not_tag_observations() {
        let table = Select(1, vec![Literal(4), Literal(7)]);
        let selected = Some((1, 0));
        let unseen = Select(1, vec![Literal(4), Literal(8)]);
        assert!(Literal(4).observe(&unseen, &table, selected).is_err());
        let read = Decision::Read(super::Field {
            arg: 1,
            variant: 1,
            index: 0,
        });
        let observed = Select(1, vec![Literal(4), read]);
        assert!(Literal(4).observe(&observed, &observed, selected).is_err());
    }
}
