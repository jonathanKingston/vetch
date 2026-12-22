//! Boundary for witnessed named callbacks on a freshly owned record.
//! Each module-local function receives the live state from the host on each
//! call. No callback captures an application. Keep handle objects opaque:
//! their identity (including repeat returns) is part of the host ABI.
use super::*;
use js_tooling::{RecordSchema, SchemaType};

#[derive(Debug)]
pub struct Layout {
    pub words: Vec<(String, u32)>,
    pub handles: String,
    pub handle_field: String,
}

#[derive(Debug, PartialEq, Eq)]
pub struct Handler {
    pub counter: usize,
    pub increment: u32,
    /// The event is guarded on entry, but its field is read for the store
    /// only after the checked increment and its setter have completed.
    pub event: Option<(String, usize)>,
}

#[derive(Debug)]
pub struct Registration {
    pub target: usize,
    pub specifier: String,
    pub imported: String,
    pub capture_before: bool,
}

#[derive(Debug)]
pub struct Application {
    pub layout: Layout,
    pub handlers: BTreeMap<usize, Handler>,
    pub registrations: Vec<Registration>,
}

type Result<T> = std::result::Result<T, LoweringError>;
const INVALID: LoweringError = LoweringError::InvalidExternalTargets;

// Delegate arithmetic and panic order to the normal checked Core backend.
// No state or function identity ever crosses the private scalar boundary.
pub(super) fn increment(
    m: &mut ModuleBuilder,
    decls: &mut Vec<Stmt>,
    profile: core_ir::PointerWidth,
) -> Result<Symbol> {
    let word = Type::UInt(UInt::U32);
    let kernel = core_ir::Function {
        parameters: vec![word, word],
        result: word,
        blocks: vec![core_ir::Block {
            parameters: vec![(ValueId(0), word), (ValueId(1), word)],
            instructions: vec![core_ir::Instruction {
                result: ValueId(2),
                operation: Operation::Binary {
                    ty: UInt::U32,
                    op: Arithmetic::Add,
                    overflow: Overflow::Checked,
                    left: ValueId(0),
                    right: ValueId(1),
                },
            }],
            terminator: Terminator::Return(ValueId(2)),
        }],
    }
    .validate(profile)
    .map_err(|_| INVALID)?;
    scalar_into(
        m,
        &kernel,
        decls,
        None,
        ScalarTables {
            static_bytes: &Default::default(),
            decimal_parser: None,
            records: &[],
            enums: &[],
            record_objects: &[],
            copies: None,
            complete_unit: true,
            byte_reads: super::ByteReads::ReuseGuard,
            live_checks: &[],
            host_symbols: &host_imports::Targets {
                entries: BTreeMap::new(),
                wire: false,
                external: false,
                lengths: Default::default(),
            },
        },
    )
}

fn row(m: &ModuleBuilder, key: &str, word: &SchemaType) -> Result<RecordSchema> {
    Ok(RecordSchema::new(vec![(
        m.admit_schema_field(key),
        word.clone(),
    )])?)
}

fn checked_read(
    m: &mut ModuleBuilder,
    body: &mut Vec<Stmt>,
    base: &Symbol,
    key: &str,
) -> Result<Expr> {
    let value = m.symbol("observed")?;
    body.push(Stmt::constant(
        &value,
        Expr::schema_field_read(base, &m.admit_schema_field(key)),
    ));
    body.push(Stmt::check_u32(&value));
    Ok(Expr::local(&value))
}

/// Only use with a closed source plan and independently authorized host imports.
pub fn lower(
    app: &Application,
    profile: core_ir::PointerWidth,
    exports: &[(String, bool)],
) -> Result<GeneratedModule> {
    let layout = &app.layout;
    let mut m = if cfg!(feature = "compact-control") {
        ModuleBuilder::with_short_names()
    } else {
        ModuleBuilder::new()
    };
    let mut decls = vec![];
    let add = increment(&mut m, &mut decls, profile)?;
    let (word, guard) = SchemaType::live_u32(&mut m)?;
    decls.push(guard);
    let handle = row(&m, &layout.handle_field, &word)?;
    let (lengths, length_guard) = match profile {
        core_ir::PointerWidth::Bits32 => js_tooling::ArrayLength::checked32(&mut m)?,
        core_ir::PointerWidth::Bits64 => js_tooling::ArrayLength::checked(&mut m)?,
    };
    decls.push(length_guard);
    let (list, vector_guard) =
        SchemaType::vector_with_length(&mut m, &SchemaType::Record(handle.clone()), &lengths)?;
    decls.push(vector_guard);
    let handles = m.admit_schema_field(&layout.handles);
    let words = layout
        .words
        .iter()
        .map(|(name, _)| (m.admit_schema_field(name), word.clone()));
    let state = RecordSchema::new(words.chain([(handles.clone(), list)]).collect())?;
    let mut callbacks = BTreeMap::new();
    for (&id, action) in &app.handlers {
        let handler = m.symbol("callback")?;
        let owner = m.symbol("state")?;
        let mut params = vec![owner.clone()];
        let mut body = vec![Stmt::check_rust_value(state.predicate(&owner))];
        if let Some((key, _)) = &action.event {
            let arg = m.symbol("event")?;
            body.push(Stmt::check_rust_value(row(&m, key, &word)?.predicate(&arg)));
            params.push(arg);
        }
        let (name, _) = layout.words.get(action.counter).ok_or(INVALID)?;
        let current = checked_read(&mut m, &mut body, &owner, name)?;
        let value = Expr::call(
            Expr::local(&add),
            vec![current, Expr::number(action.increment.into())?],
        );
        body.push(Stmt::schema_field_write(
            &owner,
            &m.admit_schema_field(name),
            value,
        ));
        if let Some((key, dest)) = &action.event {
            let (name, _) = layout.words.get(*dest).ok_or(INVALID)?;
            let value = checked_read(&mut m, &mut body, &params[1], key)?;
            body.push(Stmt::schema_field_write(
                &owner,
                &m.admit_schema_field(name),
                value,
            ));
        }
        decls.push(Stmt::function(&handler, params, body));
        callbacks.insert(id, handler);
    }

    let constructor = m.symbol("create")?;
    let owner = m.symbol("owned")?;
    let mut fields = vec![];
    for (name, value) in &layout.words {
        fields.push((name.clone(), Expr::number((*value).into())?));
    }
    fields.push((layout.handles.clone(), Expr::record(vec![])));
    let mut body = vec![Stmt::constant(&owner, Expr::object(fields)?)];
    let mut imports = BTreeMap::new();
    let mut used = std::collections::BTreeSet::new();
    for site in &app.registrations {
        let key = (&site.specifier, &site.imported);
        if let std::collections::btree_map::Entry::Vacant(e) = imports.entry(key) {
            e.insert(m.import_named(key.0, key.1, "register")?);
        }
        let target = callbacks.get(&site.target).ok_or(INVALID)?;
        used.insert(site.target);
        let vector = m.symbol("handles")?;
        let value = m.symbol("listener")?;
        let capture = Stmt::constant(&vector, Expr::schema_field_read(&owner, &handles));
        let register = Stmt::constant(
            &value,
            Expr::call(Expr::local(&imports[&key]), vec![Expr::local(target)]),
        );
        if site.capture_before {
            body.extend([capture, register]);
        } else {
            body.extend([register, capture]);
        }
        body.push(Stmt::expression(Expr::array_push_one(
            &vector,
            Expr::local(&value),
        )));
    }
    if used.is_empty() || used.len() != callbacks.len() {
        return Err(INVALID);
    }
    body.push(Stmt::return_(Expr::local(&owner)));
    decls.push(Stmt::function(&constructor, vec![], body));
    let accessor = m.symbol("project")?;
    let arg = m.symbol("handle")?;
    let mut body = vec![Stmt::check_rust_value(handle.predicate(&arg))];
    let field = checked_read(&mut m, &mut body, &arg, &layout.handle_field)?;
    body.push(Stmt::return_(field));
    decls.push(Stmt::function(&accessor, vec![arg], body));
    let exports = exports
        .iter()
        .map(|(name, create)| {
            (
                name.clone(),
                if *create {
                    constructor.clone()
                } else {
                    accessor.clone()
                },
            )
        })
        .collect();
    Ok(m.finish(decls, exports)?)
}
