//! Observe a private Result<E, ()> returned by a conversion helper.
//! E is a nominal fieldless enum. Its discriminants describe the returned
//! values and never prescribe which input produces which constructor.
use super::*;
use serde_json::json;

const INVALID: &str = "expected scalar observers of internal enum Results";
const IDENTITY: &str = "wrong nominal enum Result";
const TAGS: &str = "enum Result tag inventory mismatch";

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct Envelope {
    aeneas_enum_results: Observers,
}

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct Observers {
    version: u32,
    enums: Vec<Enumeration>,
    functions: Vec<Declaration<Value, Value>>,
}

pub(super) fn layout(id: c::EnumId) -> c::ResultType {
    c::ResultType::new(
        c::ResultPayload::Value(c::OptionPayload::Enum(id)),
        c::ResultPayload::Value(c::OptionPayload::Unit),
    )
}

fn index(v: &Value) -> Result<usize> {
    v.as_u64()
        .and_then(|n| usize::try_from(n).ok())
        .ok_or_else(|| IDENTITY.into())
}

pub(super) fn ty(value: &Value) -> Result<Scalar> {
    match value.as_str() {
        Some("u32") => Ok(Scalar::Named(Primitive::U32)),
        Some("unit") => Ok(Scalar::Named(Primitive::Unit)),
        _ => {
            let fields = value.as_object().filter(|m| m.len() == 1).ok_or(INVALID)?;
            Ok(Scalar::EnumResult(index(
                fields.get("enum_result").ok_or(INVALID)?,
            )?))
        }
    }
}

fn observer(body: &Value) -> Result<usize> {
    let ("bind", [bound, call, rest]) = parts(body)? else {
        return Err(INVALID.into());
    };
    let Scalar::EnumResult(id) = ty(bound)? else {
        return Err(INVALID.into());
    };
    let ("call", [_, args]) = parts(call)? else {
        return Err(INVALID.into());
    };
    let ("match_enum_result", [identity, _, subject, ok, _]) = parts(rest)? else {
        return Err(INVALID.into());
    };
    let ("match_enum", [nominal, payload, _]) = parts(ok)? else {
        return Err(INVALID.into());
    };
    if index(identity)? != id || index(nominal)? != id {
        return Err(IDENTITY.into());
    }
    if *args != json!([["param", 0]])
        || *subject != json!(["local", 0])
        || *payload != json!(["local", 1])
    {
        return Err(INVALID.into());
    }
    Ok(id)
}

pub(crate) fn lower(input: &[u8], roots: &[String]) -> Result<crate::compilation::Program> {
    let doc = serde_json::from_slice::<Envelope>(input)
        .map_err(|_| INVALID)?
        .aeneas_enum_results;
    if doc.version != 1
        || roots.is_empty()
        || doc.functions.len() > 256
        || doc.functions.len() <= roots.len()
        || doc.enums.is_empty()
        || doc.enums.len() > 256
        || doc
            .functions
            .iter()
            .take(roots.len())
            .map(|f| &f.name)
            .ne(roots)
    {
        return Err(INVALID.into());
    }
    let mut observed = BTreeSet::new();
    let mut functions = Vec::with_capacity(doc.functions.len());
    for (position, f) in doc.functions.into_iter().enumerate() {
        if !matches!(f.parameters.as_slice(),[t] if t=="u32") {
            return Err(INVALID.into());
        }
        let result = ty(&f.result)?;
        if position < roots.len() {
            if f.result != "u32" {
                return Err(INVALID.into());
            }
            observed.insert(observer(&f.body)?);
        } else if !matches!(result, Scalar::Named(Primitive::Unit))
            && !matches!(result, Scalar::EnumResult(id) if observed.contains(&id))
        {
            return Err(INVALID.into());
        }
        functions.push(Declaration {
            name: f.name,
            parameters: vec![Scalar::Named(Primitive::U32)],
            result,
            body: f.body,
        });
    }
    if observed.into_iter().ne(0..doc.enums.len()) {
        return Err(IDENTITY.into());
    }
    lower_scalar_document(
        Document {
            version: doc.version,
            enums: doc.enums,
            functions,
            hosts: vec![],
            records: vec![],
            source_target: None,
        },
        roots,
        Features::EnumResults,
    )
}

impl Lower<'_> {
    pub(super) fn enum_result(
        &mut self,
        identity: &Value,
        ok: Option<&Value>,
        frame: &[(c::ValueId, c::Type)],
        out: &mut Vec<c::Instruction>,
    ) -> Result<(c::ValueId, c::Type)> {
        let id = c::EnumId(index(identity)?);
        let tags = &self.enums.get(id.0).ok_or(IDENTITY)?.discriminants;
        let (arm, payload) = if let Some(value) = ok {
            let ("enum_literal", [nominal, tag]) = parts(value)? else {
                return Err(IDENTITY.into());
            };
            let key = u32::try_from(index(tag)?).map_err(|_| TAGS)?;
            if index(nominal)? != id.0 || !tags.contains(&key) {
                return Err(IDENTITY.into());
            }
            let (payload, _) = self.expression(value, frame, out)?;
            (c::ResultArm::Ok, payload)
        } else {
            (
                c::ResultArm::Err,
                self.push(out, c::Operation::Literal(c::Value::Unit)),
            )
        };
        let layout = layout(id);
        Ok((
            self.push(
                out,
                c::Operation::Result {
                    layout,
                    arm,
                    payload,
                },
            ),
            c::Type::Result(layout),
        ))
    }

    pub(super) fn match_enum_result(
        &mut self,
        (identity, tags, subject): (&Value, &Value, &Value),
        (success, failure): (&Value, &Value),
        frame: &[(c::ValueId, c::Type)],
        out: &mut Vec<c::Instruction>,
        mode: Mode,
    ) -> Result<c::Terminator> {
        let id = c::EnumId(index(identity)?);
        if *tags != json!(self.enums.get(id.0).ok_or(IDENTITY)?.discriminants) {
            return Err(TAGS.into());
        }
        let (result, ty) = self.expression(subject, frame, out)?;
        if ty != c::Type::Result(layout(id)) {
            return Err(IDENTITY.into());
        }
        let (ok, err) = self.optional_edges(frame, c::Type::Enum(id), success, failure, mode)?;
        // The Aeneas tree erases the Unit error binder. Core supplies an
        // actual value before the captured locals. Add it only after
        // lowering the arm so all source local indices stay unchanged.
        let unit = self.fresh();
        self.blocks[err.target.0]
            .as_mut()
            .ok_or("unfinished enum Result arm")?
            .parameters
            .insert(0, (unit, c::Type::Unit));
        Ok(c::Terminator::MatchResult { result, ok, err })
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn private_result_types_stay_out_of_the_plain_reader() {
        let ty_json = json!({"enum_result":0});
        assert!(serde_json::from_value::<Scalar>(ty_json.clone()).is_err());
        assert_eq!(
            ty(&ty_json).unwrap().core(),
            c::Type::Result(layout(c::EnumId(0)))
        );
        for bad in [
            json!({"enum_result":0,"enum":1}),
            json!({"enum_result":-1}),
            json!("bool"),
        ] {
            assert!(ty(&bad).is_err());
        }
        let a = layout(c::EnumId(0));
        let b = layout(c::EnumId(1));
        assert_ne!(a, b);
        assert_eq!(a.payload(c::ResultArm::Ok), c::Type::Enum(c::EnumId(0)));
        assert_eq!(a.payload(c::ResultArm::Err), c::Type::Unit);
    }

    #[test]
    fn match_requires_the_exact_conversion_and_payload_slots() {
        let body = json!(["bind",{"enum_result":0},["call","T.convert",[["param",0]]],
            ["match_enum_result",0,[0,8],["local",0],
            ["match_enum",0,["local",1],[[0,["ret",["literal",1]]],[8,["ret",["literal",2]]]]],
            ["ret",["literal",3]]]]);
        assert_eq!(observer(&body).unwrap(), 0);
        for (path, bad) in [
            ("/1/enum_result", json!(1)),
            ("/2/2/0", json!(["literal", 0])),
            ("/3/1", json!(1)),
            ("/3/3", json!(["param", 0])),
            ("/3/4/1", json!(1)),
            ("/3/4/2", json!(["local", 0])),
        ] {
            let mut changed = body.clone();
            *changed.pointer_mut(path).unwrap() = bad;
            assert!(observer(&changed).is_err(), "{path}");
        }
    }
}
