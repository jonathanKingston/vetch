//! The functional body supplies the transfer or ordered pushes. Aeneas
//! erases the difference between returning a vector and writing back a
//! mutable borrow, so the Rust ownership witness is mandatory.
use super::*;
use core_ir::word_vectors::{Action, Element as Item, Init, PushSeries, Row, RowOp};
use serde_json::json;

const BODY: &str = "expected closed live vector transfers or push chains";
const ABI: &str = "functional vector update does not match its Rust ownership or push schedule";

#[derive(Debug, PartialEq)]
pub(crate) struct Update {
    item: Item,
    arity: usize,
    order: Vec<usize>,
}

impl Update {
    // Manufacture the schedule from the functional operands and verify it
    // against the original moves, loan ends, copies and failure exits.
    pub(crate) fn authorize(self, item: Item, witness: &Action) -> Result<Action> {
        if self.item != item {
            return Err(ABI.into());
        }
        let action = match self.order.as_slice() {
            [] if self.arity == 0 => Action::ReturnOwned,
            [0] if self.arity == 1 => match witness {
                Action::PushOwned => Action::PushOwned,
                Action::PushBorrowed => Action::PushBorrowed,
                _ => return Err(ABI.into()),
            },
            _ => Action::PushSeries(PushSeries::new(self.arity, self.order).ok_or(ABI)?),
        };
        if action != *witness {
            return Err(ABI.into());
        }
        Ok(action)
    }
}

fn schedule(decl: &Declaration) -> Result<Update> {
    let [vector, scalars @ ..] = decl.parameters.as_slice() else {
        return Err(BODY.into());
    };
    let ty = vector.core();
    let (item, tag, scalar) = match ty {
        c::Type::Vector(c::VectorElement::UInt(c::UInt::U32)) => {
            (Item::U32, "u32", c::Type::UInt(c::UInt::U32))
        }
        c::Type::Vector(c::VectorElement::I32) => (Item::I32, "i32", c::Type::I32),
        c::Type::Vector(c::VectorElement::Bool) => (Item::Bool, "bool", c::Type::Bool),
        _ => return Err(BODY.into()),
    };
    if decl.result.core() != ty || scalars.iter().any(|t| t.core() != scalar) {
        return Err(BODY.into());
    }
    let mut order = vec![];
    let mut cursor = &decl.body;
    let mut base = json!(["param", 0]);
    if scalars.is_empty() {
        if *cursor != json!(["ret", base]) {
            return Err(BODY.into());
        }
    } else {
        loop {
            let (step, next) = match parts(cursor)? {
                ("bind", [bound, step, next]) if *bound == json!({"vector": tag}) => {
                    (step, Some(next))
                }
                _ => (cursor, None),
            };
            let ("vector_append", [element, previous, arg]) = parts(step)? else {
                return Err(BODY.into());
            };
            let ("param", [index]) = parts(arg)? else {
                return Err(BODY.into());
            };
            let slot = index
                .as_u64()
                .and_then(|n| usize::try_from(n).ok())
                .and_then(|n| n.checked_sub(1))
                .ok_or(BODY)?;
            if element != tag || *previous != base || slot >= scalars.len() {
                return Err(BODY.into());
            }
            base = json!(["local", order.len()]);
            order.push(slot);
            let Some(next) = next else { break };
            cursor = next;
        }
        if (item == Item::I32 && order.len() != 1)
            || !(0..scalars.len()).all(|slot| order.contains(&slot))
        {
            return Err(BODY.into());
        }
    }
    Ok(Update {
        item,
        arity: scalars.len(),
        order,
    })
}

pub(crate) enum Schedules {
    Scalars(Vec<Update>),
    Rows(Vec<LiveVector>),
}

// Only a fresh row whose fields have no observable evaluation. The
// dependency walk uses this same grammar, leaving render operands closed.
pub(super) fn initializers(value: &Value) -> Result<Vec<Init>> {
    let ("record", [id, values]) = parts(value)? else {
        return Err(BODY.into());
    };
    if id != 0 {
        return Err(BODY.into());
    }
    let mut argument = false;
    let mut fields = Vec::new();
    for expr in values.as_array().ok_or(BODY)? {
        fields.push(match parts(expr)? {
            ("param", [slot]) if slot == 1 && !argument => {
                argument = true;
                Init::Argument
            }
            ("boolean", [b]) => Init::Bool(b.as_bool().ok_or(BODY)?),
            ("literal", [n]) => {
                Init::U32(n.as_u64().and_then(|v| u32::try_from(v).ok()).ok_or(BODY)?)
            }
            _ => return Err(BODY.into()),
        });
    }
    if !argument {
        return Err(BODY.into());
    }
    Ok(fields)
}

fn row_schedule(decl: &Declaration, layout: &Record) -> Result<LiveVector> {
    let [vector, arg] = decl.parameters.as_slice() else {
        return Err(BODY.into());
    };
    let ("vector_append", [item, receiver, value]) = parts(&decl.body)? else {
        return Err(BODY.into());
    };
    if !matches!(
        vector,
        Scalar::Vector {
            vector: Element::Record { record: 0 }
        }
    ) || decl.result.core() != vector.core()
        || item != &json!({"record": 0})
        || receiver != &json!(["param", 0])
    {
        return Err(BODY.into());
    }
    let element = match arg.core() {
        c::Type::UInt(c::UInt::U32) => Item::U32,
        c::Type::Bool => Item::Bool,
        _ => return Err(BODY.into()),
    };
    let row = Row {
        fields: layout.live_fields().ok_or(BODY)?,
        operation: RowOp::Append(initializers(value)?),
    };
    Ok(LiveVector {
        element,
        action: Action::PushBorrowed,
        receiver: LiveReceiver::Row {
            nominal: layout.name.clone(),
            row,
        },
    })
}

pub(crate) fn lower(
    input: &[u8],
    roots: &[String],
    artifacts: Option<&SourceArtifacts>,
) -> Result<(crate::llbc::Source, Schedules)> {
    let inner = input
        .strip_prefix(br#"{"live_aeneas_update":"#)
        .and_then(|body| body.strip_suffix(b"}"))
        .ok_or(BODY)?;
    let (source, doc) = bound(inner, roots, artifacts)?;
    Ok((source, schedules(doc, roots)?))
}

pub(crate) fn lower_mixed(
    input: &[u8],
    roots: &[String],
    artifacts: Option<&SourceArtifacts>,
) -> Result<(crate::llbc::Source, live_index::mixed::Mixed<Schedules>)> {
    use live_index::mixed::{Mixed, Slot, lower_offsets};
    const ERROR: &str = "expected live vector updates and independent checked scalar offsets";
    let inner = input
        .strip_prefix(br#"{"mixed_aeneas_update":"#)
        .and_then(|body| body.strip_suffix(b"}"))
        .ok_or(ERROR)?;
    let (source, mut doc) = bound(inner, roots, artifacts)?;
    let mut slots = Vec::with_capacity(roots.len());
    let mut vectors = Vec::new();
    let mut vector_roots = Vec::new();
    let mut offsets = Vec::new();
    // Partition once by input type. An invalid update cannot be reinterpreted
    // as a scalar, nor can a scalar acquire write authority from a neighbor.
    for decl in doc.functions {
        if matches!(decl.parameters.as_slice(), [Scalar::Named(Primitive::U32)]) {
            slots.push(Slot::Scalar(offsets.len()));
            offsets.push(decl);
        } else {
            slots.push(Slot::Vector(vectors.len()));
            vector_roots.push(decl.name.clone());
            vectors.push(decl);
        }
    }
    if offsets.is_empty() || vectors.is_empty() {
        return Err(ERROR.into());
    }
    doc.functions = vectors;
    let vectors = schedules(doc, &vector_roots)?;
    let scalars = lower_offsets(offsets)?;
    Ok((
        source,
        Mixed {
            slots,
            vector_roots,
            vectors,
            scalars,
        },
    ))
}

pub(crate) struct BorrowedWrites {
    pub source: crate::llbc::Source,
    pub indices: Vec<usize>,
    pub pushes: Schedules,
    pub copies: record_updates::CheckedUpdates,
}

/// The two families share the authenticated input and ordered declarations.
/// A pure updated value supplies no permission to mutate either argument.
pub(crate) fn borrowed_writes(
    input: &[u8],
    roots: &[String],
    artifacts: Option<&SourceArtifacts>,
) -> Result<BorrowedWrites> {
    const ERROR: &str = "expected independent borrowed vector pushes and record field copies";
    let inner = input
        .strip_prefix(br#"{"mixed_aeneas_borrowed_writes":"#)
        .and_then(|body| body.strip_suffix(b"}"))
        .ok_or(ERROR)?;
    let (source, mut doc) = bound(inner, roots, artifacts)?;
    let [record] = doc.records.as_slice() else {
        return Err(ERROR.into());
    };
    if record.fields.is_empty()
        || record
            .fields
            .iter()
            .any(|f| !matches!(f.ty, Scalar::Named(Primitive::Bool | Primitive::U32)))
    {
        return Err(ERROR.into());
    }
    let mut indices = Vec::new();
    let mut vectors = Vec::new();
    let mut vector_roots = Vec::new();
    let mut copies = Vec::new();
    let mut record_roots = Vec::new();
    for (i, decl) in std::mem::take(&mut doc.functions).into_iter().enumerate() {
        if matches!(decl.parameters.first(), Some(Scalar::Vector { .. })) {
            let update = schedule(&decl)?;
            if !matches!(update.item, Item::U32 | Item::Bool)
                || update.arity != 1
                || update.order != [0]
            {
                return Err(ERROR.into());
            }
            indices.push(i);
            vector_roots.push(decl.name.clone());
            vectors.push(decl);
        } else {
            if !record_updates::is_field_copy(&decl, &doc.records) {
                return Err(ERROR.into());
            }
            record_roots.push(decl.name.clone());
            copies.push(decl);
        }
    }
    if vectors.is_empty() || copies.is_empty() {
        return Err(ERROR.into());
    }
    let vector_doc = Document {
        version: doc.version,
        functions: vectors,
        records: vec![],
        enums: vec![],
        hosts: vec![],
        source_target: doc.source_target.clone(),
    };
    doc.functions = copies;
    let pushes = schedules(vector_doc, &vector_roots)?;
    let copies = record_updates::bound_updates(doc, &record_roots, &source, false, false)?;
    Ok(BorrowedWrites {
        source,
        indices,
        pushes,
        copies,
    })
}

fn bound(
    inner: &[u8],
    roots: &[String],
    artifacts: Option<&SourceArtifacts>,
) -> Result<(crate::llbc::Source, Document)> {
    let doc = signed_signature::read(inner)?;
    if roots.is_empty()
        || roots.len() > 256
        || doc.records.len() > 1
        || !doc.enums.is_empty()
        || !doc.hosts.is_empty()
        || doc.functions.iter().map(|d| &d.name).ne(roots)
    {
        return Err(BODY.into());
    }
    let source = source_provenance::bound_source(doc.source_target.as_ref(), artifacts)?;
    Ok((source, doc))
}

fn schedules(doc: Document, roots: &[String]) -> Result<Schedules> {
    if let [layout] = doc.records.as_slice() {
        let actions = doc
            .functions
            .iter()
            .map(|d| row_schedule(d, layout))
            .collect::<Result<_>>()?;
        validate_live_vectors(doc, roots, Features::LiveUpdates, "update")?;
        return Ok(Schedules::Rows(actions));
    }
    let updates = doc.functions.iter().map(schedule).collect::<Result<_>>()?;
    let program = lower_scalar_document(doc, roots, Features::LiveUpdates)?;
    for function in program.functions {
        function
            .validate(c::PointerWidth::Bits64)
            .map_err(|e| format!("functional vector update: {e}"))?;
    }
    Ok(Schedules::Scalars(updates))
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn fresh_row_initializers_need_one_scalar_copy_and_closed_typed_literals() {
        let arg = json!(["param", 1]);
        let row = |fields: Value| json!(["record", 0, fields]);
        let valid = row(json!([["literal", u32::MAX], arg, ["boolean", false]]));
        assert_eq!(
            initializers(&valid).unwrap(),
            vec![Init::U32(u32::MAX), Init::Argument, Init::Bool(false)]
        );
        for bad in [
            json!([]),
            json!([arg, arg]),
            json!([arg, ["param", 0]]),
            json!([arg, ["literal", 4294967296u64]]),
            json!([arg, ["literal", -1]]),
            json!([arg, ["boolean", 1]]),
            json!([arg, ["local", 0]]),
            json!([arg, ["field", 0, 0, ["param", 1]]]),
        ] {
            assert!(initializers(&row(bad)).is_err());
        }
    }

    fn declaration(parameters: Value, body: Value) -> Declaration {
        serde_json::from_value(json!({
            "name": "Source.apply",
            "parameters": parameters,
            "result": {"vector": "bool"},
            "body": body
        }))
        .unwrap()
    }

    #[test]
    fn only_the_matching_ownership_witness_selects_the_public_result() {
        let vector = json!({"vector": "bool"});
        let move_only = declaration(json!([vector]), json!(["ret", ["param", 0]]));
        let push = declaration(
            json!([vector, "bool"]),
            json!(["vector_append", "bool", ["param", 0], ["param", 1]]),
        );
        let moved = |a| schedule(&move_only).unwrap().authorize(Item::Bool, a);
        assert_eq!(moved(&Action::ReturnOwned).unwrap(), Action::ReturnOwned);
        assert!(moved(&Action::PushOwned).is_err());
        for action in [Action::PushOwned, Action::PushBorrowed] {
            assert_eq!(
                schedule(&push)
                    .unwrap()
                    .authorize(Item::Bool, &action)
                    .unwrap(),
                action
            );
        }
        assert!(
            schedule(&push)
                .unwrap()
                .authorize(Item::Bool, &Action::ReturnOwned)
                .is_err()
        );
        assert!(
            schedule(&push)
                .unwrap()
                .authorize(Item::U32, &Action::PushBorrowed)
                .is_err()
        );
    }

    #[test]
    fn check_each_vector_version_element_and_argument_in_order() {
        let vector = json!({"vector": "bool"});
        let args = json!([vector, "bool", "bool"]);
        let body = json!([
            "bind",
            vector,
            ["vector_append", "bool", ["param", 0], ["param", 2]],
            ["vector_append", "bool", ["local", 0], ["param", 1]]
        ]);
        let update = || schedule(&declaration(args.clone(), body.clone())).unwrap();
        let series = |order| Action::PushSeries(PushSeries::new(2, order).unwrap());
        let valid = series(vec![1, 0]);
        assert_eq!(update().authorize(Item::Bool, &valid).unwrap(), valid);
        assert!(update().authorize(Item::Bool, &series(vec![0, 1])).is_err());
        for (part, value) in [
            (1, json!("u32")),
            (2, json!(["param", 0])),
            (2, json!(["local", 1])),
            (3, json!(["param", 2])),
            (3, json!(["param", 0])),
            (3, json!(["param", 3])),
            (3, json!(["local", 0])),
        ] {
            let mut wrong = body.clone();
            wrong[3][part] = value;
            assert!(schedule(&declaration(args.clone(), wrong)).is_err());
        }
        assert!(schedule(&declaration(json!([vector, "bool", "u32"]), body)).is_err());
    }
}
