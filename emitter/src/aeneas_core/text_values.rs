//! Unhosted text at the production-compatible value boundary.
//! The ordinary functional decoder never publishes borrowed results.
use super::{Result, document, lower_program, parts};
use crate::compilation::{Program, project_choice};
use core_ir::Type;
use serde_json::Value;

const BAD: &str = "expected closed text operations or shared string choices";

fn parameter(expr: &Value) -> Result<usize> {
    let ("param", [index]) = parts(expr)? else {
        return Err(BAD.into());
    };
    index
        .as_u64()
        .and_then(|i| usize::try_from(i).ok())
        .ok_or_else(|| BAD.into())
}

fn returned(body: &Value) -> Result<usize> {
    let ("ret", [value]) = parts(body)? else {
        return Err(BAD.into());
    };
    parameter(value)
}

// A returned String could also be a mutable receiver's final state.
// Bind the complete source here. The caller checks every owned move
// or returned shared view against its original declaration and dataflow.
pub(crate) fn moves(
    bytes: &[u8],
    roots: &[String],
    artifacts: &super::SourceArtifacts,
) -> Result<(Program, crate::llbc::Source)> {
    let doc = document(bytes)?;
    if roots.is_empty()
        || roots.len() > 256
        || !doc.hosts.is_empty()
        || !doc.records.is_empty()
        || !doc.enums.is_empty()
        || doc.functions.iter().map(|decl| &decl.name).ne(roots)
    {
        return Err(BAD.into());
    }
    let source =
        super::source_provenance::bound_source(doc.source_target.as_ref(), Some(artifacts))?;
    Ok((lower_bound(doc, roots, super::Features::BoundText)?, source))
}

fn lower_bound(
    doc: super::Document,
    roots: &[String],
    features: super::Features,
) -> Result<Program> {
    for decl in &doc.functions {
        if matches!(decl.result, super::Scalar::Named(super::Primitive::Str)) {
            let ("ret" | "str_trim", [input]) = parts(&decl.body)? else {
                return Err(BAD.into());
            };
            if parameter(input)? != 0 {
                return Err(BAD.into());
            }
        }
    }
    super::lower_scalar_document(doc, roots, features)
}

pub(crate) struct Views {
    pub source: crate::llbc::Source,
    pub text: Program,
    pub indices: Vec<usize>,
    pub reads: Vec<super::LiveVector>,
}

pub(crate) fn mixed(
    input: &[u8],
    roots: &[String],
    artifacts: Option<&super::SourceArtifacts>,
) -> Result<Views> {
    use super::{Element, ElementPrimitive, Primitive, Scalar};
    const INVALID: &str = "expected independent borrowed text and Boolean vector reads";
    let bytes = input
        .strip_prefix(br#"{"mixed_aeneas_text_index":"#)
        .and_then(|s| s.strip_suffix(b"}"))
        .ok_or(INVALID)?;
    let mut doc = document(bytes)?;
    if doc.version != 1
        || roots.is_empty()
        || roots.len() > 256
        || !doc.hosts.is_empty()
        || !doc.records.is_empty()
        || !doc.enums.is_empty()
        || doc.functions.iter().map(|d| &d.name).ne(roots)
    {
        return Err(INVALID.into());
    }
    let source = super::source_provenance::bound_source(doc.source_target.as_ref(), artifacts)?;
    let (mut indices, mut vector_names, mut vector_fns) = (vec![], vec![], vec![]);
    let mut text_names = vec![];
    for (index, decl) in std::mem::take(&mut doc.functions).into_iter().enumerate() {
        match (decl.parameters.as_slice(), decl.result) {
            ([Scalar::Named(Primitive::Str)], Scalar::Named(Primitive::Str)) => {
                text_names.push(decl.name.clone());
                doc.functions.push(decl);
            }
            (
                [
                    Scalar::Vector {
                        vector: Element::Named(ElementPrimitive::Bool),
                    },
                ],
                Scalar::Named(Primitive::Bool),
            ) => {
                indices.push(index);
                vector_names.push(decl.name.clone());
                vector_fns.push(decl);
            }
            _ => return Err(INVALID.into()),
        }
    }
    if indices.is_empty() || text_names.is_empty() {
        return Err(INVALID.into());
    }
    let vectors = super::Document {
        version: doc.version,
        records: vec![],
        enums: vec![],
        hosts: vec![],
        source_target: doc.source_target.take(),
        functions: vector_fns,
    };
    let reads = super::live_index::direct_reads(vectors, &vector_names)?;
    let text = lower_bound(doc, &text_names, super::Features::Scalar)?;
    Ok(Views {
        source,
        text,
        indices,
        reads,
    })
}

pub(crate) fn lower(bytes: &[u8], roots: &[String]) -> Result<Program> {
    let doc = document(bytes)?;
    if roots.is_empty()
        || doc.functions.len() > 256
        || !doc.hosts.is_empty()
        || !doc.records.is_empty()
        || !doc.enums.is_empty()
        || doc.source_target.is_some()
    {
        return Err(BAD.into());
    }
    // Keep the ordinary graph, operand, type and name checks. A unary
    // computation may use private text helpers, but no unselected bodies.
    let mut program = lower_program(bytes, roots)?;
    if program.functions.len() != doc.functions.len() {
        return Err(BAD.into());
    }
    if program
        .functions
        .iter()
        .all(|f| f.parameters == [Type::Str] && matches!(f.result, Type::String | Type::Bool))
    {
        return Ok(program);
    }

    // A mixed scalar module must be entirely direct. In particular the
    // presence of a text operation cannot authorize a private offset helper.
    if doc.functions.iter().any(super::offset::companion) {
        let direct = |f: &super::Declaration| {
            matches!(
                f.parameters.as_slice(),
                [super::Scalar::Named(super::Primitive::Str)]
            ) && matches!(f.result, super::Scalar::Named(super::Primitive::Bool))
                && matches!(parts(&f.body), Ok(("str_is_empty", [arg])) if parameter(arg).ok() == Some(0))
        };
        if doc.functions.iter().map(|f| &f.name).eq(roots)
            && doc.functions.iter().any(direct)
            && doc
                .functions
                .iter()
                .all(|f| direct(f) || super::offset::companion(f))
        {
            return Ok(program);
        }
        return Err(BAD.into());
    }

    // Borrowed public results cannot have private callers. The entire
    // document must be direct choices between the original arguments.
    if roots.len() != doc.functions.len() {
        return Err(BAD.into());
    }
    for (name, f) in roots.iter().zip(&mut program.functions) {
        let decl = doc.functions.iter().find(|d| d.name == *name).ok_or(BAD)?;
        let ("branch", [flag, yes, no]) = parts(&decl.body)? else {
            return Err(BAD.into());
        };
        if f.result != Type::Str {
            return Err(BAD.into());
        }
        *f = project_choice(
            f.parameters.clone(),
            parameter(flag)?,
            returned(yes)?,
            returned(no)?,
        )?;
    }
    Ok(program)
}

#[cfg(test)]
mod tests {
    use crate::compilation::compile_text_values;
    use core_ir::{
        FunctionId,
        Value::{Bool, Str, String as Owned},
    };
    use serde_json::json;

    const POLICY: &[u8] = br#"{"roots":["right","left"],"exports":[{"name":"r","function":0},{"name":"l","function":1}],"boundary":"checked_rust_text"}"#;

    #[test]
    fn checked_offset_can_precede_a_direct_text_predicate() {
        use core_ir::{UInt, Value};
        let offset = json!({"name":"right","parameters":["u32"],"result":"u32",
            "body":["sub",["param",0],["literal",2]]});
        let empty = json!({"name":"left","parameters":["str"],"result":"bool",
            "body":["str_is_empty",["param",0]]});
        let compile = |fs| {
            let bytes = serde_json::to_vec(&json!({"version":1,"functions":fs})).unwrap();
            compile_text_values(&bytes, POLICY)
        };
        let word = |value| Value::UInt {
            ty: UInt::U32,
            value,
        };
        let unit = compile([offset.clone(), empty.clone()]).unwrap();
        assert_eq!(
            unit.execute(FunctionId(0), &[word(7)], 100).unwrap(),
            word(5)
        );
        assert!(unit.execute(FunctionId(0), &[word(1)], 100).is_err());
        assert_eq!(
            unit.execute(FunctionId(1), &[Str("".into())], 100).unwrap(),
            Bool(true)
        );
        let mut changed = empty.clone();
        changed["body"] = json!(["call", "right", [["literal", 2]]]);
        assert!(compile([offset.clone(), changed]).is_err());
        let mut second = offset.clone();
        second["name"] = json!("left");
        assert!(compile([offset, second]).is_err());
    }

    #[test]
    fn unary_returns_need_the_original_shared_loan() {
        let policy=br#"{"roots":["x"],"exports":[{"name":"x","function":0}],"boundary":"checked_rust_text"}"#;
        let compile = |body: serde_json::Value| {
            let json = json!({"version":1,"functions":[{"name":"x","parameters":["str"],"result":"str","body":body}]});
            compile_text_values(json.to_string().as_bytes(), policy)
        };
        for expr in [
            json!(["ret", ["param", 0]]),
            json!(["str_trim", ["param", 0]]),
            json!(["ret", ["param", 1]]),
            json!(["str_trim", ["local", 0]]),
            json!(["str_is_empty", ["param", 0]]),
            json!([
                "bind",
                "str",
                ["str_trim", ["param", 0]],
                ["ret", ["local", 0]]
            ]),
        ] {
            assert!(compile(expr).is_err());
        }
    }

    #[test]
    fn order_is_selected_by_manifest_and_arms_keep_parameter_identity() {
        let doc = json!({"version":1,"functions":[
            {"name":"left","parameters":["str","bool","str"],"result":"str",
                "body":["branch",["param",1],["ret",["param",0]],["ret",["param",2]]]},
            {"name":"right","parameters":["str","bool","str"],"result":"str",
                "body":["branch",["param",1],["ret",["param",2]],["ret",["param",0]]]}
        ]});
        let unit = compile_text_values(doc.to_string().as_bytes(), POLICY).unwrap();
        for (id, expected) in ["b", "a"].into_iter().enumerate() {
            let args = [Str("a".into()), Bool(true), Str("b".into())];
            assert_eq!(
                unit.execute(FunctionId(id), &args, 100).unwrap(),
                Owned(expected.into())
            );
        }
        for (path, value) in [
            ("/functions/0/name", json!("right")),
            ("/functions/0/body/1", json!(["boolean", false])),
            ("/functions/1/body/3/1", json!(["param", 1])),
            ("/functions/0/result", json!("string")),
            ("/functions/0/parameters/2", json!("string")),
            ("/version", json!(2)),
        ] {
            let mut invalid = doc.clone();
            *invalid.pointer_mut(path).unwrap() = value;
            assert!(
                compile_text_values(invalid.to_string().as_bytes(), POLICY).is_err(),
                "{path}"
            );
        }
        let mut extra = doc.clone();
        let mut third = doc["functions"][0].clone();
        third["name"] = json!("unselected");
        extra["functions"].as_array_mut().unwrap().push(third);
        assert!(compile_text_values(extra.to_string().as_bytes(), POLICY).is_err());
    }
}
