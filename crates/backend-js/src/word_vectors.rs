//! Each checked public invocation binds just its own JS array. The Core
//! kernel controls bounds, argument passing and ordering of host effects.
use super::*;
use core_ir::word_vectors::{
    Absent, Action, Effect, Element, Entry, Init, Observation, Row, RowOp,
};
use js_tooling::{ArrayLength, SchemaType};

fn schema(element: Element) -> SchemaType {
    match element {
        Element::U8 => SchemaType::U8,
        Element::U32 => SchemaType::U32,
        Element::Bool => SchemaType::Bool,
        Element::I32 => SchemaType::I32,
        Element::F64 => SchemaType::F64,
    }
}

fn record_guard(
    m: &mut ModuleBuilder,
    decls: &mut Vec<Stmt>,
    lengths: &ArrayLength,
    row: &Row,
) -> Result<SchemaType, LoweringError> {
    let (word, check) = SchemaType::live_u32(m)?;
    decls.push(check);
    let fields = row
        .fields
        .iter()
        .map(|(name, ty)| {
            let field = match ty {
                Element::U32 => word.clone(),
                other => schema(*other),
            };
            (m.admit_schema_field(name.clone()), field)
        })
        .collect();
    let item = SchemaType::Record(js_tooling::RecordSchema::new(fields)?);
    let (list, guard) = SchemaType::vector_with_length(m, &item, lengths)?;
    decls.push(guard);
    Ok(list)
}

fn argument(root: &Entry, arg: &Symbol) -> Result<Expr, LoweringError> {
    let Some(row) = root.row() else {
        return Ok(Expr::local(arg));
    };
    let RowOp::Append(init) = &row.operation else {
        return Err(LoweringError::UnsupportedSignature);
    };
    let fields = row
        .fields
        .iter()
        .zip(init)
        .map(|((name, _), source)| {
            let value = match source {
                Init::Argument => Expr::local(arg),
                Init::Bool(v) => Expr::boolean(*v),
                Init::U32(v) => Expr::number(u64::from(*v))?,
            };
            Ok((name.clone(), value))
        })
        .collect::<Result<Vec<_>, BuildError>>()?;
    Ok(Expr::object(fields)?)
}

fn observation(
    m: &mut ModuleBuilder,
    receiver: &Symbol,
    lengths: &ArrayLength,
    selected: Option<&Symbol>,
    kind: Effect,
    root: &Entry,
    name: &Symbol,
) -> Result<Stmt, LoweringError> {
    let arg = m.symbol("operand")?;
    let mut params = vec![];
    let mut body = vec![];
    match kind {
        Effect::Length => body.push(Stmt::return_(lengths.read(receiver))),
        Effect::SelectLength => {
            let slot = selected.ok_or(LoweringError::UnsupportedSignature)?;
            let index = m.numeric_index("outer")?;
            body.push(Stmt::checked_index(&index, Expr::local(&arg), u32::MAX));
            body.push(Stmt::assign(slot, Expr::indexed_read(receiver, &index)));
            body.push(Stmt::return_(lengths.read(slot)));
            params.push(arg);
        }
        Effect::RemoveRow => {
            let slot = selected.ok_or(LoweringError::UnsupportedSignature)?;
            let index = m.numeric_index("index")?;
            body.push(Stmt::checked_index(&index, Expr::local(&arg), u32::MAX));
            body.push(Stmt::assign(slot, Expr::array_remove_one(receiver, &index)));
            body.push(Stmt::return_(Expr::unit()));
            params.push(arg);
        }
        Effect::Pop => {
            let item = m.symbol("popped")?;
            body.push(Stmt::constant(&item, Expr::array_pop(receiver)));
            body.push(Stmt::check_rust_value(
                schema(root.element()).predicate(&item),
            ));
            body.push(Stmt::return_(Expr::local(&item)));
        }
        Effect::Read | Effect::Remove => {
            let receiver = selected.unwrap_or(receiver);
            // Core has compared the widened index to the full live length.
            // Only normalize the index here. Do not read length a second time.
            let index = m.numeric_index("index")?;
            let item = m.symbol("observed")?;
            body.push(
                if matches!(
                    root.action(),
                    Action::ReadArgument
                        | Action::ReadWidenedArgument
                        | Action::ReadOffset(_)
                        | Action::IndexedPair(_)
                        | Action::Edit(_)
                        | Action::Observe(_)
                ) {
                    Stmt::checked_word_index(&index, Expr::local(&arg))
                } else {
                    Stmt::checked_index(&index, Expr::local(&arg), u32::MAX)
                },
            );
            let observed = if kind == Effect::Remove {
                Expr::array_remove_one(receiver, &index)
            } else {
                Expr::indexed_read(receiver, &index)
            };
            let observed = if let Some(row) = root.row() {
                let RowOp::Field(i) = row.operation else {
                    return Err(LoweringError::UnsupportedSignature);
                };
                let captured = m.symbol("row")?;
                body.push(Stmt::constant(&captured, observed));
                Expr::schema_field_read(&captured, &m.admit_schema_field(row.fields[i].0.clone()))
            } else {
                observed
            };
            body.push(Stmt::constant(&item, observed));
            body.push(Stmt::check_rust_value(
                schema(root.element()).predicate(&item),
            ));
            body.push(Stmt::return_(Expr::local(&item)));
            params.push(arg);
        }
        Effect::Store => {
            // The successful Core borrow edge carries this precise slot.
            // Do not observe the length or read the old element on a store.
            let index = m.numeric_index("index")?;
            let value = m.symbol("value")?;
            body.push(Stmt::checked_word_index(&index, Expr::local(&arg)));
            body.push(Stmt::indexed_write(receiver, &index, Expr::local(&value)));
            body.push(Stmt::return_(Expr::unit()));
            params.extend([arg, value]);
        }
        Effect::Push => {
            body.push(Stmt::expression(Expr::array_push_one(
                receiver,
                argument(root, &arg)?,
            )));
            body.push(Stmt::return_(Expr::unit()));
            params.push(arg);
        }
    }
    Ok(Stmt::function(name, params, body))
}

pub fn lower(roots: &[Entry]) -> Result<GeneratedModule, LoweringError> {
    section(ModuleBuilder::new(), roots)?.finish()
}

pub(crate) fn section(mut m: ModuleBuilder, roots: &[Entry]) -> Result<Section, LoweringError> {
    let profile = roots
        .first()
        .ok_or(LoweringError::UnsupportedSignature)?
        .core()
        .profile();
    let (lengths, length_guard) = match profile {
        core_ir::PointerWidth::Bits32 => ArrayLength::checked32(&mut m)?,
        core_ir::PointerWidth::Bits64 => ArrayLength::checked(&mut m)?,
    };
    let mut lists = BTreeMap::new();
    let mut decls = vec![length_guard];
    for root in roots {
        if root.row().is_none()
            && let std::collections::btree_map::Entry::Vacant(slot) = lists.entry(root.element())
        {
            let (list, guard) =
                SchemaType::vector_with_length(&mut m, &schema(root.element()), &lengths)?;
            slot.insert(list);
            decls.push(guard);
        }
    }
    let mut exports = vec![];
    for root in roots {
        let unit = root.core();
        let action = root.action();
        // checked_index uses an exclusive u32 limit.
        if unit.profile() != profile
            || matches!(
                &action,
                Action::Read(u32::MAX)
                    | Action::Remove(u32::MAX)
                    | Action::ReadPair { left: u32::MAX, .. }
                    | Action::ReadPair {
                        right: u32::MAX,
                        ..
                    }
                    | Action::Nested {
                        outer: u32::MAX,
                        ..
                    }
                    | Action::Nested {
                        inner: u32::MAX,
                        ..
                    }
            )
        {
            return Err(LoweringError::UnsupportedSignature);
        }
        let entry = m.symbol("entry")?;
        let receiver = m.symbol("receiver")?;
        let mut params = vec![receiver.clone()];
        let mut args = vec![];
        let nested = matches!(&action, Action::Nested { .. });
        let field = root.vector_field().map(|name| m.admit_schema_field(name));
        let valid = if root.absent_value().is_some() {
            SchemaType::optional(&m, lists[&root.element()].clone()).predicate(&receiver)
        } else if let Some(label) = &field {
            js_tooling::RecordSchema::new(vec![(label.clone(), lists[&root.element()].clone())])?
                .predicate(&receiver)
        } else if nested {
            let (outer, guard) =
                SchemaType::vector_with_length(&mut m, &lists[&root.element()], &lengths)?;
            decls.push(guard);
            outer.predicate(&receiver)
        } else if let Some(row) = root.row() {
            record_guard(&mut m, &mut decls, &lengths, row)?.predicate(&receiver)
        } else {
            lists[&root.element()].predicate(&receiver)
        };
        let mut body = vec![Stmt::check_rust_value(valid)];
        let field = if let Some(absent) = root.absent_value() {
            body.push(Stmt::if_then(
                Expr::is_null(&receiver),
                vec![Stmt::return_(match absent {
                    Absent::Word(n) => Expr::number(u64::from(n))?,
                    Absent::Flag(b) => Expr::boolean(b),
                })],
            ));
            Some(m.admit_schema_field("value"))
        } else {
            field
        };
        // A getter may replace the array between validation and the
        // actual borrow. The subsequent length and read use the same array.
        let receiver = if let Some(label) = field {
            let vector = m.symbol("vector")?;
            body.push(Stmt::constant(
                &vector,
                Expr::schema_field_read(&receiver, &label),
            ));
            vector
        } else {
            receiver
        };
        // Validate all scalar arguments before the first effect.
        let count = match &action {
            Action::Edit(edit) => edit.parameters().len(),
            Action::PushSeries(series) => series.arity(),
            Action::IndexedPair(pair) => pair.arity(),
            Action::PushOwned
            | Action::PushBorrowed
            | Action::ReadArgument
            | Action::ReadWidenedArgument
            | Action::Observe(Observation::LengthPlusArgument)
            | Action::ReadOffset(_) => 1,
            _ => 0,
        };
        for slot in 0..count {
            let value = m.symbol("word")?;
            body.push(
                if matches!(
                    &action,
                    Action::ReadArgument
                        | Action::ReadWidenedArgument
                        | Action::ReadOffset(_)
                        | Action::IndexedPair(_)
                        | Action::Observe(Observation::LengthPlusArgument)
                ) {
                    Stmt::check_u32(&value)
                } else {
                    let kind = match &action {
                        Action::Edit(edit) => edit.parameters()[slot],
                        _ => root.element(),
                    };
                    match kind {
                        Element::U8 => Stmt::check_u8(&value),
                        Element::U32 => Stmt::check_u32(&value),
                        Element::Bool => Stmt::check_bool(&value),
                        Element::I32 => Stmt::check_i32(&value),
                        Element::F64 => Stmt::check_f64(&value),
                    }
                },
            );
            args.push(Expr::local(&value));
            params.push(value);
        }
        // Keep the capture local to this invocation, including during
        // reentrant calls from getters at either level.
        let removed = root.effects().contains(&Effect::RemoveRow);
        let selected = if nested || removed {
            let slot = m.symbol("selected")?;
            body.push(Stmt::mutable(&slot, Expr::unit()));
            Some(slot)
        } else {
            None
        };
        let mut targets = host_imports::Targets {
            entries: BTreeMap::new(),
            wire: false,
            external: false,
            lengths: Default::default(),
        };
        for (i, &effect) in root.effects().iter().enumerate() {
            let op = m.symbol("observe")?;
            body.push(observation(
                &mut m,
                &receiver,
                &lengths,
                selected.as_ref(),
                effect,
                root,
                &op,
            )?);
            targets
                .entries
                .insert(i, host_imports::Target::WordVector(op, effect));
        }
        let kernel = scoped_kernel(&mut m, &unit.functions()[0], &mut body, &targets)?;
        let result = Expr::call(Expr::local(&kernel), args);
        if removed {
            body.push(Stmt::expression(result));
            let slot = selected
                .as_ref()
                .ok_or(LoweringError::UnsupportedSignature)?;
            body.push(Stmt::return_(Expr::local(slot)));
        } else if matches!(&action, Action::PushOwned | Action::ReturnOwned) {
            body.push(Stmt::expression(result));
            body.push(Stmt::return_(Expr::local(&receiver)));
        } else {
            body.push(Stmt::return_(result));
        }
        decls.push(Stmt::function(&entry, params, body));
        exports.push((unit.exports()[0].name.clone(), entry));
    }
    Ok(Section {
        builder: m,
        body: vec![Stmt::function_group(decls)],
        exports,
    })
}
