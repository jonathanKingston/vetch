//! Compare both checked live programs after removing pure copies and
//! block parameter renaming. Every effect gets its own positional name.
//! An If is followed by exactly two subtrees in true/false order. Traps,
//! returns and checked operations stay in place, including after a join.
use super::*;
use c::{Edge, Function, RecordId, Terminator as End};

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum Atom {
    Input,
    Word(u32),
    Capture(usize),
}
#[derive(Debug, PartialEq, Eq)]
enum Step {
    Observe(Observation, Atom),
    Call(usize, Atom),
    Binary(c::Arithmetic, Atom, Atom),
    Equal(Atom, Atom),
    If(Atom),
    Return(Atom),
    Trap,
}

struct Trace<'a> {
    ops: &'a [Observation],
    // Rust layouts allocate payload rows first. Functional layouts put
    // each sum before its rows. Only authenticated nominal pairs occur.
    names: &'a BTreeMap<RecordId, RecordId>,
    base: usize,
    steps: Vec<Step>,
    fuel: usize,
}
impl Trace<'_> {
    fn observation(&self, index: usize) -> Result<Observation> {
        let name = |id| self.names.get(&id).copied().ok_or(BAD);
        Ok(match *self.ops.get(index).ok_or(BAD)? {
            Observation::Tag(id) => Observation::Tag(name(id)?),
            Observation::Field {
                parent,
                variant: Some(slot),
                index,
            } => Observation::Field {
                parent: name(parent)?,
                variant: Some(slot),
                index,
            },
            _ => return Err(BAD.into()),
        })
    }
    fn walk(&mut self, f: &Function, index: usize, args: Vec<Atom>, depth: usize) -> Result<()> {
        let b = f.blocks.get(index).ok_or(BAD)?;
        if depth > 128 || b.parameters.len() != args.len() {
            return Err(BAD.into());
        }
        // A small DAG can expand into an exponential number of paths.
        self.fuel = self
            .fuel
            .checked_sub(1 + b.instructions.len() + args.len())
            .ok_or(BAD)?;
        let mut env: BTreeMap<_, _> = b.parameters.iter().map(|x| x.0).zip(args).collect();
        for ins in &b.instructions {
            let step = match &ins.operation {
                Op::Copy(v) => {
                    env.insert(ins.result, env[v]);
                    continue;
                }
                Op::Literal(c::Value::UInt {
                    ty: c::UInt::U32,
                    value,
                }) => {
                    env.insert(
                        ins.result,
                        Atom::Word((*value).try_into().map_err(|_| BAD)?),
                    );
                    continue;
                }
                Op::HostCall {
                    capability,
                    arguments,
                } => {
                    let [receiver] = arguments.as_slice() else {
                        return Err(BAD.into());
                    };
                    Step::Observe(self.observation(capability.0)?, env[receiver])
                }
                Op::Call {
                    function,
                    arguments,
                } => {
                    let [receiver] = arguments.as_slice() else {
                        return Err(BAD.into());
                    };
                    Step::Call(function.0.checked_sub(self.base).ok_or(BAD)?, env[receiver])
                }
                Op::Compare {
                    ty: WORD,
                    op: c::Comparison::Equal,
                    left,
                    right,
                } => Step::Equal(env[left], env[right]),
                Op::Binary {
                    ty: c::UInt::U32,
                    op,
                    overflow: c::Overflow::Checked,
                    left,
                    right,
                } => Step::Binary(*op, env[left], env[right]),
                _ => return Err(BAD.into()),
            };
            env.insert(ins.result, Atom::Capture(self.steps.len()));
            self.steps.push(step);
        }
        let next = |t: &mut Self, e: &Edge| {
            t.walk(
                f,
                e.target.0,
                e.arguments.iter().map(|arg| env[arg]).collect(),
                depth + 1,
            )
        };
        match &b.terminator {
            End::Jump(e) => next(self, e)?,
            End::Branch { condition, yes, no } => {
                self.steps.push(Step::If(env[condition]));
                next(self, yes)?;
                next(self, no)?;
            }
            End::Return(v) => self.steps.push(Step::Return(env[v])),
            End::Trap(c::Trap::Explicit) => self.steps.push(Step::Trap),
            _ => return Err(BAD.into()),
        }
        Ok(())
    }
}
fn steps(f: &Function, plan: &Plan, names: &BTreeMap<RecordId, RecordId>) -> Result<Vec<Step>> {
    let mut trace = Trace {
        ops: &plan.effects,
        names,
        base: plan.offset,
        steps: vec![],
        fuel: 16384,
    };
    trace.walk(f, 0, vec![Atom::Input], 0)?;
    Ok(trace.steps)
}

pub(super) fn check(
    original: &c::CompilationUnit,
    witness: &Plan,
    compiled: &c::CompilationUnit,
    plan: &Plan,
    names: &BTreeMap<RecordId, RecordId>,
) -> Result<()> {
    let same = names.values().map(|k| (*k, *k)).collect();
    if witness.offset != plan.offset
        || witness.queue != plan.queue
        || witness.roots != plan.roots
        || witness.queue != [0, 1]
        || witness.offset != 2
        || original.functions().len() != 4
        || compiled.functions().len() != 4
    {
        return Err(BAD.into());
    }
    for i in 2..4 {
        let want = steps(original.functions()[i].ir(), witness, names)?;
        let got = steps(compiled.functions()[i].ir(), plan, &same)?;
        if want != got {
            return Err("functional read disagrees with original payload observations".into());
        }
    }
    Ok(())
}
