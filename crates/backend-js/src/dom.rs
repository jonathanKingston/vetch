//! Scalar-state applications over the checked DOM wire ABI. Every call and
//! callback refers to a declaration, never to a string supplied by a page.
use super::{LoweringError, named_callbacks};
use js_tooling::{
    Binary, Expr, GeneratedModule, ModuleBuilder, RecordSchema, SchemaType, Stmt, Symbol,
};
use std::collections::BTreeMap;

type Result<T> = std::result::Result<T, LoweringError>;
const INVALID: LoweringError = LoweringError::InvalidExternalTargets;

#[derive(Clone, Copy)]
pub enum Scalar {
    Bool,
    U32,
    F64,
}
#[derive(Clone, Copy, PartialEq, Eq)]
pub enum Handler {
    Event,
    Fetch,
}

pub struct Application {
    pub state: Vec<(String, Scalar)>,
    pub unmount: usize,
    pub handlers: BTreeMap<usize, Handler>,
    pub imports: BTreeMap<usize, (String, String)>,
    pub functions: BTreeMap<usize, Function>,
    pub exports: Vec<(String, usize)>,
}

pub struct Function {
    pub args: usize,
    pub locals: usize,
    pub steps: Vec<Step>,
}
#[derive(Clone, PartialEq, Eq, PartialOrd, Ord)]
pub struct Place(pub usize, pub Vec<String>);
pub enum Step {
    Set(Place, Value),
    Branch(Value, Vec<Step>, Vec<Step>),
    Return,
}

pub enum Value {
    Unit,
    Null,
    Word(u32),
    Flag(bool),
    Float(u64),
    Text(String),
    Record(Vec<(String, Value)>),
    Read(Place),
    Observed(Place, Scalar),
    HasOk(Place),
    Call(usize, Vec<Value>),
    Callback(usize),
    Binary(Op, Box<Value>, Box<Value>),
}

pub enum Op {
    Eq,
    Ge,
    CheckedAdd,
    FloatSub,
}

struct Scope<'a> {
    module: &'a mut ModuleBuilder,
    functions: &'a BTreeMap<usize, Symbol>,
    locals: Vec<Symbol>,
    add: &'a Symbol,
}

impl Scope<'_> {
    fn local(&self, id: usize) -> Result<&Symbol> {
        self.locals.get(id).ok_or(INVALID)
    }

    fn value(&mut self, value: &Value, body: &mut Vec<Stmt>) -> Result<Expr> {
        let symbol = |id| self.functions.get(id).map(Expr::local).ok_or(INVALID);
        Ok(match value {
            Value::Unit => Expr::unit(),
            Value::Null => Expr::null(),
            Value::Word(n) => Expr::number(u64::from(*n))?,
            Value::Flag(b) => Expr::boolean(*b),
            Value::Float(bits) => Expr::f64_bits(*bits),
            Value::Text(s) => Expr::string(s),
            Value::Record(fields) => Expr::object(
                fields
                    .iter()
                    .map(|(k, v)| Ok((k.clone(), self.value(v, body)?)))
                    .collect::<Result<_>>()?,
            )?,
            Value::Read(Place(id, path)) | Value::HasOk(Place(id, path)) => {
                let root = self.local(*id)?;
                let path = path
                    .iter()
                    .map(|name| self.module.admit_schema_field(name))
                    .collect::<Vec<_>>();
                if matches!(value, Value::HasOk(_)) {
                    Expr::schema_path_has_own(root, &path, &self.module.admit_schema_field("ok"))
                } else if path.is_empty() {
                    Expr::local(root)
                } else {
                    Expr::schema_path_read(root, &path)
                }
            }
            // A getter can change after the entry guard. Validate each live
            // observation exactly once before using it in Rust operations.
            Value::Observed(Place(id, path), kind) => {
                let path = path
                    .iter()
                    .map(|key| self.module.admit_schema_field(key))
                    .collect::<Vec<_>>();
                let value = self.module.symbol("observed")?;
                body.push(Stmt::constant(
                    &value,
                    Expr::schema_path_read(self.local(*id)?, &path),
                ));
                body.push(match kind {
                    Scalar::U32 => Stmt::check_u32(&value),
                    Scalar::Bool => Stmt::check_bool(&value),
                    Scalar::F64 => Stmt::check_f64(&value),
                });
                Expr::local(&value)
            }
            Value::Callback(id) => symbol(id)?,
            Value::Call(id, args) => Expr::call(
                symbol(id)?,
                args.iter()
                    .map(|arg| self.value(arg, body))
                    .collect::<Result<_>>()?,
            ),
            Value::Binary(op, a, b) => {
                let (a, b) = (self.value(a, body)?, self.value(b, body)?);
                match op {
                    Op::Eq => Expr::binary(Binary::Equal, a, b),
                    Op::Ge => Expr::binary(Binary::GreaterEqual, a, b),
                    Op::CheckedAdd => Expr::call(Expr::local(self.add), vec![a, b]),
                    Op::FloatSub => Expr::binary(Binary::Sub, a, b),
                }
            }
        })
    }

    fn steps(&mut self, steps: &[Step]) -> Result<Vec<Stmt>> {
        let mut body = vec![];
        for step in steps {
            let stmt = match step {
                Step::Set(Place(id, path), value) => {
                    let value = self.value(value, &mut body)?;
                    let root = self.local(*id)?;
                    match path.as_slice() {
                        [] => Stmt::assign(root, value),
                        [key] => Stmt::schema_field_write(
                            root,
                            &self.module.admit_schema_field(key),
                            value,
                        ),
                        _ => return Err(INVALID),
                    }
                }
                Step::Branch(test, yes, no) => Stmt::if_else(
                    self.value(test, &mut body)?,
                    self.steps(yes)?,
                    self.steps(no)?,
                ),
                Step::Return => Stmt::return_(Expr::local(self.local(0)?)),
            };
            body.push(stmt);
        }
        Ok(body)
    }
}

pub fn lower(app: &Application, profile: core_ir::PointerWidth) -> Result<GeneratedModule> {
    let mut m = if cfg!(feature = "compact-control") {
        ModuleBuilder::with_short_names()
    } else {
        ModuleBuilder::new()
    };
    let mut declarations = vec![];
    let add = named_callbacks::increment(&mut m, &mut declarations, profile)?;
    let (word, guard) = SchemaType::live_u32(&mut m)?;
    declarations.push(guard);
    let state = RecordSchema::new(
        app.state
            .iter()
            .map(|(name, ty)| {
                (
                    m.admit_schema_field(name),
                    match ty {
                        Scalar::Bool => SchemaType::Bool,
                        Scalar::U32 => word.clone(),
                        Scalar::F64 => SchemaType::F64,
                    },
                )
            })
            .collect(),
    )?;
    let event = RecordSchema::new(vec![(m.admit_schema_field("raw"), word)])?;
    let (text, guard) = SchemaType::text(&mut m)?;
    declarations.push(guard);
    let ok = RecordSchema::new(vec![(m.admit_schema_field("ok"), text.clone())])?;
    let error = RecordSchema::new(vec![(m.admit_schema_field("name"), text)])?;
    let err = RecordSchema::new(vec![(
        m.admit_schema_field("err"),
        SchemaType::Record(error),
    )])?;
    let mut functions = BTreeMap::new();
    for (&id, (module, name)) in &app.imports {
        functions.insert(id, m.import(module, name, "host")?);
    }
    for &id in app.functions.keys() {
        if functions.insert(id, m.symbol("procedure")?).is_some() {
            return Err(INVALID);
        }
    }
    let mut group = vec![];
    for (&id, f) in &app.functions {
        if f.locals <= f.args {
            return Err(INVALID);
        }
        let locals = (0..f.locals)
            .map(|_| m.symbol("local"))
            .collect::<std::result::Result<Vec<_>, _>>()?;
        let params = locals[1..=f.args].to_vec();
        let mut body = vec![];
        if id == app.unmount || app.handlers.contains_key(&id) {
            body.push(Stmt::check_rust_value(
                state.predicate(params.first().ok_or(INVALID)?),
            ));
        }
        if let Some(kind) = app.handlers.get(&id) {
            let arg = params.get(1).ok_or(INVALID)?;
            let check = match kind {
                Handler::Event => event.predicate(arg),
                Handler::Fetch => {
                    let valid = |schema: &RecordSchema, other: &str| {
                        Expr::logical_and(
                            schema.predicate(arg),
                            Expr::logical_not(Expr::schema_path_has_own(
                                arg,
                                &[],
                                &m.admit_schema_field(other),
                            )),
                        )
                    };
                    Expr::logical_or(valid(&ok, "err"), valid(&err, "ok"))
                }
            };
            body.push(Stmt::check_rust_value(check));
        }
        // Keep a stable binding per source local. References to the state and
        // function handles retain their object identity across nested branches.
        for (i, local) in locals.iter().enumerate() {
            if i == 0 || i > f.args {
                body.push(Stmt::mutable(local, Expr::unit()));
            }
        }
        let mut scope = Scope {
            module: &mut m,
            functions: &functions,
            locals,
            add: &add,
        };
        body.extend(scope.steps(&f.steps)?);
        group.push(Stmt::function(&functions[&id], params, body));
    }
    declarations.push(Stmt::function_group(group));
    let exports = app
        .exports
        .iter()
        .map(|(name, id)| Ok((name.clone(), functions.get(id).ok_or(INVALID)?.clone())))
        .collect::<Result<_>>()?;
    Ok(m.finish(declarations, exports)?)
}
