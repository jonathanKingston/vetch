//! Check initialisation for the entry and each reachable fall-through edge.
//! A return or jump does not contribute to the next statement. Only breaks
//! targeting a loop contribute to its exit, including labelled outer breaks.
use super::*;

type State = BTreeSet<Id>;

#[derive(Default)]
struct Edges {
    exit: Option<State>,
    again: Option<State>,
}

fn join(exit: &mut Option<State>, path: State) {
    if let Some(current) = exit {
        current.retain(|v| path.contains(v));
    } else {
        *exit = Some(path);
    }
}

fn read(live: &State, p: &Place) -> Check {
    match p {
        Place::Local(i) if live.contains(i) => Ok(()),
        Place::Local(i) => Err(format!("uninitialised local {i}")),
        Place::Deref(x) | Place::Field(x, ..) => read(live, x),
    }
}

fn operand(live: &State, v: &Operand) -> Check {
    match v {
        Operand::Load(p) | Operand::Copy(p) => read(live, p),
        Operand::Literal(_) | Operand::Constant(_) => Ok(()),
    }
}

fn expression(live: &State, e: &Expression) -> Check {
    use Expression::*;
    match e {
        Borrow { source, .. } => read(live, source),
        Binary(_, _, _, a, b) => {
            operand(live, a)?;
            operand(live, b)
        }
        Use(v) | Cast(_, _, v) | Neg(_, v) | Not(_, v) => operand(live, v),
        Product(_, args) | Array(args) | Builtin(_, args) | Call(_, args) => {
            args.iter().try_for_each(|v| operand(live, v))
        }
    }
}

fn block(body: &[Step], mut live: State, exits: &mut Vec<Edges>) -> Check<Option<State>> {
    for step in body {
        match step {
            Step::Clear(i) => {
                live.remove(i);
            }
            Step::Set(dest, e) => {
                expression(&live, e)?;
                if let Place::Local(i) = dest {
                    live.insert(*i);
                } else {
                    read(&live, dest)?;
                }
            }
            Step::Switch { test, arms, .. } => {
                operand(&live, test)?;
                let mut exit = None;
                for arm in arms {
                    if let Some(path) = block(arm, live.clone(), exits)? {
                        join(&mut exit, path);
                    }
                }
                let Some(path) = exit else { return Ok(None) };
                live = path;
            }
            Step::Loop(body) => {
                // A storage death on a back edge can make a read invalid
                // only on the second iteration. Intersect to a fixed point.
                loop {
                    exits.push(Edges::default());
                    let fallthrough = block(body, live.clone(), exits)?;
                    let Edges { exit, mut again } = exits.pop().expect("nested loop");
                    if let Some(path) = fallthrough {
                        join(&mut again, path);
                    }
                    if let Some(path) = again
                        && !live.is_subset(&path)
                    {
                        live.retain(|i| path.contains(i));
                        continue;
                    }
                    let Some(path) = exit else { return Ok(None) };
                    live = path;
                    break;
                }
            }
            Step::Break(n) => {
                let i = exits.len() - 1 - n;
                join(&mut exits[i].exit, live);
                return Ok(None);
            }
            Step::Continue(n) => {
                let i = exits.len() - 1 - n;
                join(&mut exits[i].again, live);
                return Ok(None);
            }
            Step::Return => {
                read(&live, &Place::Local(0))?;
                return Ok(None);
            }
        }
    }
    Ok(Some(live))
}

pub(super) fn verify(f: &Function) -> Check {
    let fallthrough = block(&f.body, (1..=f.args).collect(), &mut vec![])?;
    require(
        fallthrough.is_none(),
        "procedure falls through without a return",
    )
}
