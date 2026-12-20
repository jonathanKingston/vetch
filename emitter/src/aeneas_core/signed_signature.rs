//! Opt-in signed signatures for live vectors, direct casts, stores and fresh records.
//! Each reader checks its own full type and operation contract before lowering.
//! Ordinary scalar, record, render and private vector codecs stay closed.
use super::*;

#[derive(Deserialize)]
#[serde(try_from = "String")]
pub(super) struct SignedWord;
impl TryFrom<String> for SignedWord {
    type Error = &'static str;
    fn try_from(name: String) -> std::result::Result<Self, Self::Error> {
        (name == "i32").then_some(Self).ok_or("expected i32")
    }
}

#[derive(Deserialize)]
#[serde(untagged, deny_unknown_fields)]
pub(super) enum SignedType {
    Ordinary(Scalar),
    Signed(SignedWord),
    SignedVector { vector: SignedWord },
}

impl SignedType {
    pub(super) fn scalar(self) -> Scalar {
        match self {
            Self::Ordinary(ty) => ty,
            Self::Signed(SignedWord) => Scalar::Named(Primitive::I32),
            Self::SignedVector { vector: SignedWord } => Scalar::Vector {
                vector: Element::Named(ElementPrimitive::I32),
            },
        }
    }
}

pub(super) fn read(input: &[u8]) -> Result<Document> {
    let data: Document<Declaration<SignedType, SignedType>> =
        serde_json::from_slice(input).map_err(|e| format!("Aeneas scalar JSON: {e}"))?;
    if data.version != 1 {
        return Err("unsupported Aeneas scalar version".into());
    }
    Ok(Document {
        version: data.version,
        functions: data
            .functions
            .into_iter()
            .map(|f| Declaration {
                name: f.name,
                parameters: f.parameters.into_iter().map(SignedType::scalar).collect(),
                result: f.result.scalar(),
                body: f.body,
            })
            .collect(),
        records: data.records,
        enums: data.enums,
        hosts: data.hosts,
        source_target: data.source_target,
    })
}

/// A direct scalar profile cannot carry pointer layout, hosts or auxiliary
/// declarations. Reject even a null source_target before closing the roots.
pub(super) fn direct(input: &[u8], roots: &[String], shape: &'static str) -> Result<Document> {
    let doc = read(input)?;
    let raw: Value = serde_json::from_slice(input).map_err(|_| shape)?;
    if roots.is_empty()
        || roots.len() > 256
        || raw.get("source_target").is_some()
        || !doc.records.is_empty()
        || !doc.enums.is_empty()
        || !doc.hosts.is_empty()
        || doc.functions.iter().map(|f| &f.name).ne(roots)
    {
        return Err(shape.into());
    }
    Ok(doc)
}

pub(super) fn permutation(body: &Value, record: usize) -> bool {
    let order = |a, b| serde_json::json!(["ret", ["record", record, [["param", a], ["param", b]]]]);
    *body == order(0, 1) || *body == order(1, 0)
}

/// An explicitly selected fresh record can only permute its two signed
/// arguments. Keep ordinary record deserialization unchanged. The Lean
/// certificate separately binds the field names, order and source helper.
pub(crate) fn copy_record(input: &[u8], roots: &[String]) -> Result<crate::compilation::Program> {
    const BAD: &str = "expected one fresh signed two-field permutation";
    let raw: Document<Declaration<Scalar, SignedWord>, Record<SignedWord>> =
        serde_json::from_slice(input).map_err(|_| BAD)?;
    let [function] = <[_; 1]>::try_from(raw.functions).map_err(|_| BAD)?;
    let [record] = <[_; 1]>::try_from(raw.records).map_err(|_| BAD)?;
    let source: Value = serde_json::from_slice(input).map_err(|_| BAD)?;
    if raw.version != 1
        || source.get("source_target").is_some()
        || !raw.enums.is_empty()
        || !raw.hosts.is_empty()
        || roots != std::slice::from_ref(&function.name)
        || !matches!(function.result, Scalar::Record { record: 0 })
        || function.parameters.len() != 2
        || record.fields.len() != 2
        || record.fields[0].name == record.fields[1].name
    {
        return Err(BAD.into());
    }
    if !permutation(&function.body, 0) {
        return Err(BAD.into());
    }
    let signed = Scalar::Named(Primitive::I32);
    let doc = Document {
        version: raw.version,
        functions: vec![Declaration {
            name: function.name,
            parameters: vec![signed, signed],
            result: function.result,
            body: function.body,
        }],
        records: vec![Record {
            name: record.name,
            fields: record
                .fields
                .into_iter()
                .map(|f| Field {
                    name: f.name,
                    ty: signed,
                })
                .collect(),
        }],
        hosts: vec![],
        enums: vec![],
        source_target: None,
    };
    lower_scalar_document(doc, roots, Features::Scalar)
}

#[cfg(test)]
mod tests {
    use super::*;
    use serde_json::json;

    #[test]
    fn signed_vector_types_are_local_to_opt_in_signatures() {
        let mut raw = json!({"version":1,"functions":[{
            "name":"M.get","parameters":[{"vector":"i32"},"u32"],"result":"i32",
            "body":["bind","usize",["ret",["cast","usize",["param",1]]],
                    ["vector_index","i32",["param",0],["local",0]]]
        }]});
        let bytes = serde_json::to_vec(&raw).unwrap();
        assert!(document(&bytes).is_err());
        let doc = read(&bytes).unwrap();
        let sig = &doc.functions[0];
        assert_eq!(sig.result.core(), c::Type::I32);
        assert_eq!(
            sig.parameters[0].core(),
            c::Type::Vector(c::VectorElement::I32)
        );
        for invalid in [
            json!({"vector":"i32","record":0}),
            json!({"vector":{"i32":null}}),
            json!({"vector":"f64"}),
            json!({"vector":{"vector":"i32"}}),
        ] {
            raw["functions"][0]["parameters"][0] = invalid;
            assert!(read(&serde_json::to_vec(&raw).unwrap()).is_err());
        }
    }
}
