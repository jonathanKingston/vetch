//! One closed document for generic scalar wrappers with private record
//! receivers. Preserve the same narrow signed choices and signed returns as
//! the individual profiles. No dictionaries, hosts or pointers at runtime.
use super::{signed_signature::SignedType, *};

const BAD: &str = "expected ordered closed scalar roots and isolated signed Copy operations";

fn plain(s: Scalar) -> bool {
    matches!(s, Scalar::Named(Primitive::U32 | Primitive::Bool))
}

fn signed(s: Scalar) -> bool {
    matches!(s, Scalar::Named(Primitive::I32))
}

pub(crate) fn lower(input: &[u8], roots: &[String]) -> Result<crate::compilation::Program> {
    let raw: Document<Declaration<SignedType, SignedType>, Record<SignedType>> =
        serde_json::from_slice(input).map_err(|_| BAD)?;
    if raw.version != 1
        || roots.is_empty()
        || raw.functions.len() <= roots.len()
        || raw.functions.len() > 256
        || raw.records.len() > 256
        || !raw.hosts.is_empty()
        || !raw.enums.is_empty()
        || serde_json::from_slice::<Value>(input)
            .map_err(|_| BAD)?
            .get("source_target")
            .is_some()
    {
        return Err(BAD.into());
    }

    let mut product = None;
    let mut records = Vec::new();
    for (id, r) in raw.records.into_iter().enumerate() {
        let fields: Vec<_> = r
            .fields
            .into_iter()
            .map(|f| Field {
                name: f.name,
                ty: f.ty.scalar(),
            })
            .collect();
        if fields.len() == 2 && fields.iter().all(|field| signed(field.ty)) {
            if product.replace(id).is_some() || fields[0].name == fields[1].name {
                return Err(BAD.into());
            }
        } else if fields.is_empty() || !fields.iter().all(|field| plain(field.ty)) {
            return Err(BAD.into());
        }
        records.push(Record {
            name: r.name,
            fields,
        });
    }
    let mut functions = Vec::new();
    let mut returns_product = false;
    let mut used = vec![false; records.len()];
    for (i, raw_fn) in raw.functions.into_iter().enumerate() {
        let f = Declaration {
            name: raw_fn.name,
            result: raw_fn.result.scalar(),
            parameters: raw_fn
                .parameters
                .into_iter()
                .map(SignedType::scalar)
                .collect(),
            body: raw_fn.body,
        };
        if let Some(root) = roots.get(i) {
            if root != &f.name {
                return Err(BAD.into());
            }
            if let Scalar::Record { record } = f.result {
                if product != Some(record)
                    || returns_product
                    || f.parameters.len() != 2
                    || !f.parameters.iter().copied().all(signed)
                    || !signed_signature::permutation(&f.body, record)
                {
                    return Err(BAD.into());
                }
                returns_product = true;
                used[record] = true;
            } else if !(word_bits::word_choice(&f)
                || plain(f.result) && f.parameters.iter().copied().all(plain))
            {
                return Err(BAD.into());
            }
        } else {
            if !plain(f.result) {
                return Err(BAD.into());
            }
            for &ty in &f.parameters {
                match ty {
                    Scalar::Record { record } if Some(record) != product => {
                        *used.get_mut(record).ok_or(BAD)? = true;
                    }
                    _ if plain(ty) => {}
                    _ => return Err(BAD.into()),
                }
            }
        }
        functions.push(f);
    }
    if product.is_some() != returns_product
        || records.len() <= usize::from(returns_product)
        || used.contains(&false)
    {
        return Err(BAD.into());
    }
    lower_scalar_document(
        Document {
            version: 1,
            functions,
            records,
            enums: vec![],
            hosts: vec![],
            source_target: None,
        },
        roots,
        Features::Scalar,
    )
}
