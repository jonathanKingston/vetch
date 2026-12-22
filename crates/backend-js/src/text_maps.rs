//! The receiver is an unforgeable, module-local token. Capture it separately
//! from SSA. Each map operation is performed once, in Core instruction order.
use super::*;
use core_ir::text_maps::{CONTAINS, Entry, INSERT, LENGTH, WORD};

struct Helpers {
    store: Expr,
    fresh: Symbol,
    insert: Symbol,
    add: Option<Symbol>,
}

fn helpers(m: &mut ModuleBuilder, body: &mut Vec<Stmt>) -> Result<Helpers, BuildError> {
    let [maps, store, token] = m.map_store_symbols()?;
    body.push(Stmt::constant(
        &maps,
        Expr::object(vec![("u32".into(), Expr::new_weak_map())])?,
    ));
    let fresh = m.symbol("newMap")?;
    body.push(Stmt::function(
        &fresh,
        vec![store.clone()],
        vec![
            Stmt::constant(&token, Expr::object(vec![])?),
            Stmt::expression(Expr::map_set(
                Expr::local(&store),
                Expr::local(&token),
                Expr::new_map(),
            )),
            Stmt::return_(Expr::local(&token)),
        ],
    ));

    // `undefined` is never a stored u32. A stored zero must still be Some.
    let option = m.symbol("mapOption")?;
    let previous = m.symbol("previous")?;
    body.push(Stmt::function(
        &option,
        vec![previous.clone()],
        vec![Stmt::return_(Expr::conditional(
            Expr::binary(Binary::Equal, Expr::local(&previous), Expr::unit()),
            Expr::null(),
            Expr::object(vec![("value".into(), Expr::local(&previous))])?,
        ))],
    ));
    let insert = m.symbol("mapInsert")?;
    let map = m.symbol("map")?;
    let key = m.symbol("key")?;
    let value = m.symbol("value")?;
    let old = m.symbol("old")?;
    body.push(Stmt::function(
        &insert,
        vec![map.clone(), key.clone(), value.clone()],
        vec![
            Stmt::constant(&old, Expr::map_get(Expr::local(&map), Expr::local(&key))),
            Stmt::expression(Expr::map_set(
                Expr::local(&map),
                Expr::local(&key),
                Expr::local(&value),
            )),
            Stmt::return_(Expr::call(Expr::local(&option), vec![Expr::local(&old)])),
        ],
    ));
    Ok(Helpers {
        store: Expr::schema_field_read(&maps, &m.admit_schema_field("u32")),
        fresh,
        insert,
        add: None,
    })
}

struct Kernel<'a> {
    function: &'a ValidatedFunction,
    helpers: &'a Helpers,
    receiver: &'a Symbol,
}

impl Kernel<'_> {
    fn lower(
        &self,
        m: &mut ModuleBuilder,
        block: BlockId,
        args: Vec<Symbol>,
    ) -> Result<Vec<Stmt>, LoweringError> {
        let block = &self.function.ir().blocks[block.0];
        let mut vars = block
            .parameters
            .iter()
            .map(|(id, _)| *id)
            .zip(args)
            .collect::<BTreeMap<_, _>>();
        let mut body = vec![];
        let map = || Expr::map_get(self.helpers.store.clone(), Expr::local(self.receiver));
        for instruction in &block.instructions {
            let local = |id: &ValueId| Expr::local(&vars[id]);
            let unsupported = LoweringError::UnsupportedOperation(instruction.result);
            let expr = match &instruction.operation {
                Operation::Literal(Value::UInt { value, .. }) => Expr::number(*value)?,
                Operation::Literal(Value::Bool(b)) => Expr::boolean(*b),
                Operation::Not(value) => Expr::logical_not(local(value)),
                // Size is only obtained from the encapsulated Map. The map
                // boundary and certificate bound its cardinality to u32.
                Operation::Cast { value, .. } | Operation::Copy(value) => local(value),
                Operation::Binary { left, right, .. } => Expr::call(
                    Expr::local(self.helpers.add.as_ref().ok_or(unsupported)?),
                    vec![local(left), local(right)],
                ),
                Operation::HostCall {
                    capability,
                    arguments,
                } => match (*capability, arguments.as_slice()) {
                    (CONTAINS, [key]) => Expr::map_has(map(), local(key)),
                    (LENGTH, []) => Expr::map_size(map()),
                    (INSERT, [key, value]) => Expr::call(
                        Expr::local(&self.helpers.insert),
                        vec![map(), local(key), local(value)],
                    ),
                    _ => return Err(unsupported),
                },
                _ => return Err(unsupported),
            };
            let dest = m.symbol("slot")?;
            body.push(Stmt::constant(&dest, expr));
            vars.insert(instruction.result, dest);
        }
        let edge = |m: &mut ModuleBuilder, e: &core_ir::Edge| {
            self.lower(
                m,
                e.target,
                e.arguments.iter().map(|v| vars[v].clone()).collect(),
            )
        };
        body.push(match &block.terminator {
            Terminator::Branch { condition, yes, no } => {
                Stmt::if_else(Expr::local(&vars[condition]), edge(m, yes)?, edge(m, no)?)
            }
            Terminator::Return(value) => Stmt::return_(Expr::local(&vars[value])),
            _ => return Err(LoweringError::UnsupportedControlFlow),
        });
        Ok(body)
    }
}

pub(super) fn section(
    mut m: ModuleBuilder,
    roots: &[Entry],
) -> Result<assembly::Section, LoweringError> {
    let width = roots
        .first()
        .ok_or(LoweringError::UnsupportedSignature)?
        .core()
        .profile();
    let mut body = vec![];
    let mut h = helpers(&mut m, &mut body)?;
    let mut text_guard = None;
    let mut exports = vec![];
    for entry in roots {
        let unit = entry.core();
        if unit.profile() != width {
            return Err(LoweringError::UnsupportedSignature);
        }
        let function = &unit.functions()[0];
        let wrapper = m.symbol("mapRoot")?;
        let mut params = vec![];
        let mut code = vec![];
        if let Some(position) = entry.receiver() {
            if h.add.is_none()
                && function
                    .ir()
                    .blocks
                    .iter()
                    .flat_map(|b| &b.instructions)
                    .any(|i| matches!(i.operation, Operation::Binary { .. }))
            {
                h.add = Some(checked_word_helper(&mut m, &mut body, false)?);
            }
            let receiver = m.symbol("receiver")?;
            let mut input = function.ir().parameters.iter();
            let mut values = vec![];
            for index in 0..=input.len() {
                if index == position {
                    code.push(Stmt::check_map_token(h.store.clone(), &receiver));
                    params.push(receiver.clone());
                    continue;
                }
                let arg = m.symbol("input")?;
                code.push(
                    match *input.next().ok_or(LoweringError::UnsupportedSignature)? {
                        WORD => Stmt::check_u32(&arg),
                        Type::Bool => Stmt::check_bool(&arg),
                        Type::Str => {
                            if text_guard.is_none() {
                                text_guard = Some(text::argument_guard(&mut m, &mut body)?);
                            }
                            Stmt::check_text_argument(text_guard.as_ref().unwrap(), &arg)
                        }
                        _ => return Err(LoweringError::UnsupportedSignature),
                    },
                );
                params.push(arg.clone());
                values.push(arg);
            }
            code.extend(
                Kernel {
                    function,
                    helpers: &h,
                    receiver: &receiver,
                }
                .lower(&mut m, BlockId(0), values)?,
            );
        } else {
            code.push(Stmt::return_(Expr::call(
                Expr::local(&h.fresh),
                vec![h.store.clone()],
            )));
        }
        body.push(Stmt::function(&wrapper, params, code));
        exports.push((unit.exports()[0].name.clone(), wrapper));
    }
    Ok(assembly::Section {
        builder: m,
        body,
        exports,
    })
}
