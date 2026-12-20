//! Decode the functional (removed item, ordered remainder) product.
//! The original Rust body separately authenticates move versus mutable loan.
use super::*;
use core_ir::word_vectors::{Action, Element as Item, PushSeries, Row, RowOp};
use serde_json::json;

const BODY: &str = "expected a checked vector front removal";

#[derive(Clone, Copy, PartialEq, Eq)]
pub(crate) enum Receiver {
    Owned,
    Mutable,
}

pub(crate) struct Removal {
    pub receiver: Receiver,
    pub item: Item,
    pub action: Action,
    pub row: Option<(String, Row)>,
}

pub(crate) struct Selected {
    pub source: crate::llbc::Source,
    pub removal: Removal,
    pub offsets: BTreeMap<usize, c::Function>,
}

pub(crate) fn lower(
    input: &[u8],
    roots: &[String],
    source: Option<&SourceArtifacts>,
) -> Result<Selected> {
    let inner = input
        .strip_prefix(br#"{"live_aeneas_remove_front":"#)
        .and_then(|s| s.strip_suffix(b"}"))
        .ok_or(BODY)?;
    let doc: Document =
        serde_json::from_slice(inner).map_err(|e| format!("Aeneas front removal JSON: {e}"))?;
    if doc.version != 1
        || roots.is_empty()
        || roots.len() > 256
        || doc.functions.iter().map(|f| &f.name).ne(roots)
        || !doc.hosts.is_empty()
        || !doc.enums.is_empty()
    {
        return Err(BODY.into());
    }
    let source = source_provenance::bound_source(doc.source_target.as_ref(), source)?;
    let mut receiver = None;
    let mut offsets = BTreeMap::new();
    for (i, f) in doc.functions.into_iter().enumerate() {
        if offset::companion(&f) {
            offsets.insert(i, offset::lower(f.name, f.body)?);
        } else if receiver.replace(f).is_some() {
            return Err(BODY.into());
        }
    }
    let f = receiver.ok_or(BODY)?;
    let (receiver, id) = match f.result {
        Scalar::Record { record } => (Receiver::Mutable, record),
        Scalar::Named(Primitive::U32) => (Receiver::Owned, 0),
        _ => return Err(BODY.into()),
    };
    let product = doc.records.get(id).ok_or(BODY)?;
    let [first, rest] = product.fields.as_slice() else {
        return Err(BODY.into());
    };
    if product.name != format!("_product{id}") || first.name != "fst" || rest.name != "snd" {
        return Err(BODY.into());
    }
    use Element::{Named as PrimitiveElement, Record as RowElement};
    use Scalar::{Named, Record as Product, Vector};
    let removal = match (
        doc.records.as_slice(),
        f.parameters.as_slice(),
        first.ty,
        rest.ty,
    ) {
        (
            [_],
            [
                Vector {
                    vector: PrimitiveElement(ElementPrimitive::U32),
                },
            ],
            Named(Primitive::U32),
            Vector {
                vector: PrimitiveElement(ElementPrimitive::U32),
            },
        ) if id == 0 => {
            let remove = json!(["vector_remove_front", "u32", 0, ["param", 0]]);
            let expected = match receiver {
                Receiver::Mutable => remove,
                Receiver::Owned => json!(["bind", {"record":0}, remove,
                    ["ret", ["field", 0, 0, ["local", 0]]]]),
            };
            if f.body != expected {
                return Err(BODY.into());
            }
            Removal {
                receiver,
                item: Item::U32,
                action: Action::Remove(0),
                row: None,
            }
        }
        (
            [_],
            [
                Vector {
                    vector: PrimitiveElement(ElementPrimitive::U32),
                },
                Named(Primitive::U32),
            ],
            Named(Primitive::U32),
            Vector {
                vector: PrimitiveElement(ElementPrimitive::U32),
            },
        ) if receiver == Receiver::Mutable && id == 0 => {
            if f.body
                != json!(["bind", {"vector":"u32"},
                    ["vector_append","u32",["param",0],["param",1]],
                    ["vector_remove_front","u32",0,["local",0]]])
            {
                return Err(BODY.into());
            }
            Removal {
                receiver,
                item: Item::U32,
                action: Action::PushSeries(PushSeries::then_remove(1, vec![0], 0).ok_or(BODY)?),
                row: None,
            }
        }
        (
            [row, _],
            [
                Vector {
                    vector: RowElement { record: 0 },
                },
            ],
            Product { record: 0 },
            Vector {
                vector: RowElement { record: 0 },
            },
        ) if receiver == Receiver::Mutable && id == 1 => {
            if f.body != json!(["vector_remove_front",{"record":0},1,["param",0]]) {
                return Err(BODY.into());
            }
            let fields = row.live_fields().ok_or(BODY)?;
            Removal {
                item: fields.first().ok_or(BODY)?.1,
                action: Action::Remove(0),
                receiver,
                row: Some((
                    row.name.clone(),
                    Row {
                        fields,
                        operation: RowOp::Remove,
                    },
                )),
            }
        }
        _ => return Err(BODY.into()),
    };
    Ok(Selected {
        source,
        removal,
        offsets,
    })
}
