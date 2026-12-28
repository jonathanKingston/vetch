//! Ordered operations on a single owned vector or string cell. A borrow of an
//! owned string is scoped to one call, with explicit write-back to its owner.
use std::collections::{BTreeMap, BTreeSet};

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Kind {
    Unit,
    Bool,
    String,
    Str,
    Cell,
    Vector { signed: bool },
    Slice { signed: bool },
}

#[derive(Debug, Clone)]
pub enum Value {
    Local(usize),
    Flag(bool),
    Text(String),
    Unit,
}

#[derive(Debug, Clone)]
pub enum Action {
    Bind(usize, Value),
    Borrow(usize, usize),
    Clear(usize, usize),
    Append(usize, usize, Value),
    Sort(usize, usize),
    Call {
        dest: usize,
        function: usize,
        args: Vec<Value>,
        write_back: Option<(usize, usize)>,
    },
    Branch(usize, Vec<Action>, Vec<Action>),
}

#[derive(Debug)]
pub struct Function {
    pub arguments: usize,
    /// Index zero is the return slot, then parameters and private locals.
    pub locals: Vec<Kind>,
    pub body: Vec<Action>,
}

#[derive(Debug)]
pub struct Checked {
    functions: BTreeMap<usize, Function>,
    exports: Vec<(usize, String)>,
}

type Result<T> = std::result::Result<T, &'static str>;

impl Checked {
    pub fn functions(&self) -> &BTreeMap<usize, Function> {
        &self.functions
    }
    pub fn exports(&self) -> &[(usize, String)] {
        &self.exports
    }

    pub fn new(
        functions: BTreeMap<usize, Function>,
        exports: Vec<(usize, String)>,
    ) -> Result<Self> {
        let unit = Self { functions, exports };
        let mut names = BTreeSet::new();
        if unit.exports.is_empty()
            || unit
                .exports
                .iter()
                .any(|(id, name)| !unit.functions.contains_key(id) || !names.insert(name))
        {
            return Err("invalid collection edit exports");
        }
        for f in unit.functions.values() {
            let args = f
                .locals
                .get(1..=f.arguments)
                .ok_or("invalid collection edit arity")?;
            if !matches!(f.locals[0], Kind::String | Kind::Unit | Kind::Vector { .. })
                || args
                    .iter()
                    .any(|k| matches!(k, Kind::Slice { .. } | Kind::Unit))
                || args
                    .iter()
                    .filter(|k| matches!(k, Kind::Cell | Kind::Vector { .. }))
                    .count()
                    > 1
            {
                return Err("unsupported collection edit signature");
            }
        }
        for f in unit.functions.values() {
            let mut state = State {
                ready: (1..=f.arguments).collect(),
                owners: BTreeMap::new(),
            };
            state.check(&unit, f, &f.body)?;
            if !state.ready.contains(&0) || !state.owners.is_empty() {
                return Err("incomplete collection edit or outstanding loan");
            }
        }
        Ok(unit)
    }
}

#[derive(Clone)]
struct State {
    ready: BTreeSet<usize>,
    owners: BTreeMap<usize, usize>,
}

impl State {
    fn read(&self, f: &Function, i: usize) -> Result<Kind> {
        if !self.ready.contains(&i) || self.owners.values().any(|&owner| owner == i) {
            return Err("invalid or borrowed collection edit local");
        }
        f.locals
            .get(i)
            .copied()
            .ok_or("unknown collection edit local")
    }

    fn value(&self, f: &Function, v: &Value) -> Result<Kind> {
        Ok(match v {
            Value::Local(i) => self.read(f, *i)?,
            Value::Text(_) => Kind::Str,
            Value::Flag(_) => Kind::Bool,
            Value::Unit => Kind::Unit,
        })
    }

    fn check(&mut self, unit: &Checked, f: &Function, actions: &[Action]) -> Result<()> {
        use Kind::*;
        for a in actions {
            let (dest, kind) = match a {
                Action::Branch(i, yes, no) => {
                    if self.read(f, *i)? != Bool {
                        return Err("expected boolean branch");
                    }
                    let mut other = self.clone();
                    self.check(unit, f, yes)?;
                    other.check(unit, f, no)?;
                    if self.owners != other.owners {
                        return Err("conditional loan escape");
                    }
                    self.ready.retain(|i| other.ready.contains(i));
                    continue;
                }
                Action::Bind(i, v) => {
                    let from = self.value(f, v)?;
                    let to = *f.locals.get(*i).ok_or("missing destination")?;
                    if from != to
                        && !matches!((from, to), (String, Str) | (Str, String))
                        && !matches!((from, to), (Vector { signed: a }, Slice { signed: b }) if a == b)
                    {
                        return Err("collection edit assignment type mismatch");
                    }
                    if let Value::Local(source) = v
                        && let Some(owner) = self.owners.get(source).copied()
                    {
                        self.owners.insert(*i, owner);
                    }
                    (*i, to)
                }
                Action::Borrow(i, source) => {
                    if self.read(f, *source)? != String {
                        return Err("expected owned string");
                    }
                    self.owners.insert(*i, *source);
                    (*i, Cell)
                }
                Action::Clear(i, cell) | Action::Append(i, cell, _) => {
                    if self.read(f, *cell)? != Cell || self.owners.contains_key(cell) {
                        return Err("expected argument cell");
                    }
                    if let Action::Append(_, _, text) = a
                        && self.value(f, text)? != Str
                    {
                        return Err("expected string argument");
                    }
                    (*i, Unit)
                }
                Action::Sort(i, slice) => {
                    if !matches!(self.read(f, *slice)?, Slice { .. }) {
                        return Err("expected integer slice");
                    }
                    (*i, Unit)
                }
                Action::Call {
                    dest,
                    function,
                    args,
                    write_back,
                } => {
                    let callee = unit
                        .functions
                        .get(function)
                        .ok_or("unknown collection edit callee")?;
                    if args.len() != callee.arguments || callee.locals[0] != Unit {
                        return Err("invalid cell call");
                    }
                    let mut owner = None;
                    for (arg, expected) in args.iter().zip(&callee.locals[1..]) {
                        if self.value(f, arg)? != *expected {
                            return Err("cell argument mismatch");
                        }
                        if let Value::Local(i) = arg
                            && let Some(source) = self.owners.get(i)
                        {
                            owner = Some((*i, *source));
                        }
                    }
                    if *write_back != owner {
                        return Err("wrong cell write-back");
                    }
                    if let Some((_, source)) = owner {
                        self.owners.retain(|id, i| {
                            if *i != source {
                                return true;
                            }
                            self.ready.remove(id);
                            false
                        });
                    }
                    (*dest, Unit)
                }
            };
            if f.locals.get(dest) != Some(&kind) || !self.ready.insert(dest) {
                return Err("invalid or repeated collection edit destination");
            }
        }
        Ok(())
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn refuses_uninitialized_reads_and_unclosed_loans() {
        for a in [Action::Bind(0, Value::Local(2)), Action::Borrow(2, 1)] {
            let f = Function {
                arguments: 1,
                locals: vec![Kind::Unit, Kind::String, Kind::Cell],
                body: vec![a, Action::Bind(0, Value::Unit)],
            };
            assert!(Checked::new(BTreeMap::from([(1, f)]), vec![(1, "f".into())]).is_err());
        }
    }
}
