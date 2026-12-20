//! Pure moves into Some, optionally controlled by one Boolean argument.
//! Optional owned text may also be tested for presence. Its public guard
//! captures the validated payload once, so reject any projection or escape.
use super::*;
use serde_json::json;

const BAD: &str = "expected a direct or conditional scalar Option result";

#[derive(Deserialize, Clone, Copy, PartialEq, Eq)]
#[serde(rename_all = "lowercase")]
enum Input {
    Bool,
    I32,
    String,
}

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct Output {
    option: Input,
}

fn declaration(d: Declaration<Output, Input>, text: bool) -> Result<Declaration> {
    let (payload, tag, parameter, option) = if text {
        (
            Input::String,
            "string",
            Primitive::String,
            OptionPayload::String,
        )
    } else {
        (Input::I32, "i32", Primitive::I32, OptionPayload::I32)
    };
    if d.result.option != payload {
        return Err(BAD.into());
    }
    let (value, flag) = match d.parameters.as_slice() {
        [p] if *p == payload => (0, None),
        [p, Input::Bool] if *p == payload => (0, Some(1)),
        [Input::Bool, p] if *p == payload => (1, Some(0)),
        _ => return Err(BAD.into()),
    };
    let present = json!(["ret", ["some", ["param", value]]]);
    let absent = json!(["ret", ["none", tag]]);
    let valid = match flag {
        None => d.body == present,
        Some(i) => {
            d.body == json!(["branch", ["param", i], present, absent])
                || d.body == json!(["branch", ["param", i], absent, present])
        }
    };
    if !valid {
        return Err(BAD.into());
    }
    Ok(Declaration {
        name: d.name,
        parameters: d
            .parameters
            .into_iter()
            .map(|input| {
                Scalar::Named(if input == Input::Bool {
                    Primitive::Bool
                } else {
                    parameter
                })
            })
            .collect(),
        result: Scalar::Option { option },
        body: d.body,
    })
}

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct OptionalText {
    option: String,
}

fn presence(d: Declaration<String, OptionalText>) -> Result<Declaration> {
    if !matches!(d.parameters.as_slice(), [p] if p.option == "string") || d.result != "bool" {
        return Err(BAD.into());
    }
    let valid = [true, false].into_iter().any(|empty| {
        d.body
            == json!([
                "match_option",
                ["param", 0],
                ["ret", ["boolean", empty]],
                ["ret", ["boolean", !empty]]
            ])
    });
    if !valid {
        return Err(BAD.into());
    }
    Ok(Declaration {
        name: d.name,
        parameters: vec![Scalar::Option {
            option: OptionPayload::String,
        }],
        result: Scalar::Named(Primitive::Bool),
        body: d.body,
    })
}

fn check<T, P>(
    d: Document<Declaration<T, P>>,
    roots: &[String],
    convert: impl Fn(Declaration<T, P>) -> Result<Declaration>,
) -> Result<crate::compilation::Program> {
    if d.version != 1
        || roots.is_empty()
        || roots.len() > 256
        || d.functions.iter().map(|f| &f.name).ne(roots)
        || !d.records.is_empty()
        || !d.hosts.is_empty()
        || !d.enums.is_empty()
    {
        return Err(BAD.into());
    }
    let doc = Document {
        version: d.version,
        records: d.records,
        hosts: d.hosts,
        enums: d.enums,
        source_target: None,
        functions: d
            .functions
            .into_iter()
            .map(convert)
            .collect::<Result<_>>()?,
    };
    lower_scalar_document(doc, roots, Features::OptionValues)
}

pub(crate) fn lower(
    input: &[u8],
    roots: &[String],
    text: bool,
) -> Result<crate::compilation::Program> {
    let raw: Value = serde_json::from_slice(input).map_err(|_| BAD)?;
    if raw.get("source_target").is_some() {
        return Err(BAD.into());
    }
    // Only the checked Option boundary accepts an optional text parameter.
    // Keep String out of the ordinary scalar deserializer.
    if !text
        && let Ok(d) = serde_json::from_slice::<Document<Declaration<String, OptionalText>>>(input)
    {
        return check(d, roots, presence);
    }
    let d = serde_json::from_slice(input).map_err(|_| BAD)?;
    check(d, roots, |f| declaration(f, text))
}

#[cfg(test)]
mod tests {
    use super::*;
    #[test]
    fn optional_text_can_only_be_observed_by_its_discriminant() {
        let roots = ["M.is_present".to_owned()];
        for empty in [false, true] {
            let raw = json!({"version":1, "functions":[{"name":roots[0],
                "parameters":[{"option":"string"}], "result":"bool",
                "body":["match_option",["param",0],["ret",["boolean",empty]],
                    ["ret",["boolean",!empty]]]}]});
            let bytes = serde_json::to_vec(&raw).unwrap();
            assert!(document(&bytes).is_err());
            assert!(lower(&bytes, &roots, true).is_err());
            assert!(lower(&bytes, &["M.other".to_owned()], false).is_err());
            let program = lower(&bytes, &roots, false).unwrap();
            program
                .functions
                .into_iter()
                .next()
                .unwrap()
                .validate(c::PointerWidth::Bits64)
                .unwrap();
            for (path, value) in [
                ("/parameters/0", json!({"option":"str"})),
                ("/parameters/0", json!({"option":"string", "extra":1})),
                ("/parameters/0", json!({"option":{"option":"string"}})),
                ("/result", json!("string")),
                ("/body/1", json!(["param", 1])),
                ("/body/2", json!(["ret", ["local", 0]])),
                ("/body/3", json!(["ret", ["local", 0]])),
                ("/body/3", json!(["ret", ["boolean", empty]])),
                ("/body/3", json!(["call", "M.escape", [["local", 0]]])),
            ] {
                let mut bad = raw.clone();
                *bad["functions"][0].pointer_mut(path).unwrap() = value;
                assert!(
                    lower(&serde_json::to_vec(&bad).unwrap(), &roots, false).is_err(),
                    "{path}"
                );
            }
            let mut tagged = raw;
            tagged["source_target"] = json!(null);
            assert!(lower(&serde_json::to_vec(&tagged).unwrap(), &roots, false).is_err());
        }
    }

    #[test]
    fn conditional_moves_keep_the_exact_payload_and_decision() {
        let roots = ["M.choose".to_string()];
        for (tag, text) in [("i32", false), ("string", true)] {
            for order in [true, false] {
                let (p, b, args) = if order {
                    (0, 1, json!([tag, "bool"]))
                } else {
                    (1, 0, json!(["bool", tag]))
                };
                let some = json!(["ret", ["some", ["param", p]]]);
                let none = json!(["ret", ["none", tag]]);
                for (l, r) in [(&some, &none), (&none, &some)] {
                    let mut raw = json!({"version":1,"functions":[{"name":"M.choose","parameters":args,
            "result":{"option":tag},"body":["branch",["param",b],l,r]}]});
                    let bytes = serde_json::to_vec(&raw).unwrap();
                    assert!(document(&bytes).is_err());
                    assert!(lower(&bytes, &roots, !text).is_err());
                    let f = lower(&bytes, &roots, text)
                        .unwrap()
                        .functions
                        .into_iter()
                        .next()
                        .unwrap();
                    f.validate(c::PointerWidth::Bits64).unwrap();
                    for (path, value) in [
                        ("/body/1/1", json!(p)),
                        ("/body/2", r.clone()),
                        ("/result/option", json!("bool")),
                        ("/parameters/0", json!("str")),
                    ] {
                        let mut bad = raw.clone();
                        *bad["functions"][0].pointer_mut(path).unwrap() = value;
                        assert!(
                            lower(&serde_json::to_vec(&bad).unwrap(), &roots, text).is_err(),
                            "{path}"
                        );
                    }
                    raw["source_target"] = json!(null);
                    assert!(lower(&serde_json::to_vec(&raw).unwrap(), &roots, text).is_err());
                }
            }
        }
    }
}
