//! Guarded lookups and ordered scalar calls with fresh vector results. The checked
//! import owns the inner Option<String> ABI. Never inspect or copy its reply.
use super::{Declaration as Host, l, owned_text, provenance};
use crate::aeneas_core::{
    Declaration, Document, Features, LinkedProgram, OptionPayload, Primitive, Result, Scalar,
    SourceArtifacts, lower_document, source_provenance,
};
use serde::Deserialize;
use serde_json::{Value, json};

const SHAPE: &str = "expected a guarded u32 query returning nested optional text";
const SOURCE: &str = "optional query does not match the original Rust declarations";

#[derive(Deserialize, Clone, Copy, PartialEq, Eq)]
#[serde(rename_all = "lowercase")]
enum Atom {
    U32,
    Bool,
}
#[derive(Deserialize, Clone, Copy, PartialEq, Eq)]
#[serde(rename_all = "lowercase")]
enum Text {
    String,
}
#[derive(Deserialize, Clone, Copy, PartialEq, Eq)]
#[serde(deny_unknown_fields)]
struct Maybe<T> {
    option: T,
}

#[derive(Deserialize, Clone, Copy, PartialEq, Eq)]
#[serde(untagged, deny_unknown_fields)]
enum Kind {
    Scalar(Atom),
    Optional(Maybe<Text>),
    Nested(Maybe<Maybe<Text>>),
    Vector { vector: Atom },
}
const WORD: Kind = Kind::Scalar(Atom::U32);
const FLAG: Kind = Kind::Scalar(Atom::Bool);
const REPLY: Kind = Kind::Optional(Maybe {
    option: Text::String,
});
const NESTED: Kind = Kind::Nested(Maybe {
    option: Maybe {
        option: Text::String,
    },
});
const WORDS: Kind = Kind::Vector { vector: Atom::U32 };

impl Kind {
    fn scalar(self) -> Result<Scalar> {
        use crate::aeneas_core::{Element, ElementPrimitive};
        Ok(match self {
            WORD => Scalar::Named(Primitive::U32),
            FLAG => Scalar::Named(Primitive::Bool),
            REPLY => Scalar::Option {
                option: OptionPayload::String,
            },
            NESTED => Scalar::Option {
                option: OptionPayload::OptionalString,
            },
            WORDS => Scalar::Vector {
                vector: Element::Named(ElementPrimitive::U32),
            },
            _ => return Err(SHAPE.into()),
        })
    }
}

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct Request {
    name: String,
    symbol: String,
    parameters: [Kind; 1],
    result: Kind,
}

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct Input {
    version: u32,
    source_target: source_provenance::SourceTarget,
    functions: Vec<Declaration<Kind, Kind>>,
    hosts: Vec<Request>,
}

#[derive(Clone, Copy, PartialEq, Eq)]
pub(crate) enum Profile {
    Query,
    Ordered,
}

fn body_matches(body: &Value, name: &str) -> bool {
    let Some(literal) = body.pointer("/1/2/1").and_then(Value::as_u64) else {
        return false;
    };
    u32::try_from(literal).is_ok()
        && *body
            == json!(["branch", ["equal", ["param", 0], ["literal", literal]],
            ["ret", ["none", {"option":"string"}]],
            ["bind", {"option":"string"}, ["call", name, [["param",0]]],
                ["ret", ["some", ["local",0]]]]])
}

// The new profile accepts free functions from this crate. Keep local aliases,
// ambiguous paths, erased type arguments and foreign lookalikes out.
fn local<'a>(source: &'a l::Source, name: &str, foreign: bool) -> Result<&'a l::Declaration> {
    let mut found = source
        .translated
        .fun_decls
        .iter()
        .enumerate()
        .filter_map(|(id, d)| {
            let f = d.as_ref()?;
            let [krate, item] = f.item_meta.name.as_slice() else {
                return None;
            };
            (krate.ident() == Some(&source.translated.crate_name) && item.ident() == Some(name))
                .then_some((id, f))
        });
    let (Some((id, f)), None) = (found.next(), found.next()) else {
        return Err(SOURCE.into());
    };
    if id != f.def_id
        || !f.item_meta.is_local
        || f.item_meta.is_extern != foreign
        || f.src != "Normal"
        || f.item_meta
            .name
            .iter()
            .any(|p| !matches!(p, l::PathPart::Ident {ident: (_, tag)} if tag.as_u64()==Some(0)))
        || f.generics.len() != 6
        || f.generics.values().any(|v| !v.is_empty())
    {
        return Err(SOURCE.into());
    }
    Ok(f)
}

struct Types<'a> {
    source: &'a l::Source,
    text: owned_text::Intrinsics,
    vectors: crate::scalar_core::vectors::Intrinsics,
    option: Option<&'a l::TypeDeclaration>,
}
impl Types<'_> {
    fn check(&self, kind: Kind, ty: &l::Type) -> Result<()> {
        let word = |ty: &l::Type| matches!(ty,l::Type::Scalar(l::Scalar::Integer(l::IntegerType::Unsigned(width))) if width=="U32");
        let ok = match kind {
            WORD => word(ty),
            FLAG => matches!(ty, l::Type::Scalar(l::Scalar::Bool)),
            REPLY | NESTED => {
                let option = self.option.ok_or(SOURCE)?;
                let payload = |ty: &l::Type| -> Result<l::Untagged<l::Type>> {
                    let l::Type::Adt(adt) = ty else {
                        return Err(SOURCE.into());
                    };
                    Ok(l::option_schema::payload(option, adt)?.ok_or(SOURCE)?)
                };
                let mut value = payload(ty)?;
                if kind == NESTED {
                    value = payload(value.get())?
                }
                self.text.is_string(value.get())
            }
            WORDS => self.vectors.element(ty)?.is_some_and(|v| word(v.get())),
            _ => false,
        };
        if !ok {
            return Err(SOURCE.into());
        }
        Ok(())
    }
    fn caller(&self, name: &str, f: &Declaration<Kind, Kind>) -> Result<()> {
        let original = local(self.source, name, false)?;
        let sig: l::Signature =
            serde_json::from_value(original.signature.clone()).map_err(|_| SOURCE)?;
        if original.body.get("Structured").is_none()
            || sig.is_unsafe != false
            || sig.abi != "Rust"
            || sig.is_variadic
            || sig.inputs.len() != f.parameters.len()
        {
            return Err(SOURCE.into());
        }
        for (&ty, arg) in f.parameters.iter().zip(&sig.inputs) {
            self.check(ty, arg.get())?
        }
        self.check(f.result, sig.output.get())
    }
}

fn presence(body: &Value) -> bool {
    [true, false].into_iter().any(|empty| {
        *body
            == json!([
                "match_option",
                ["param", 0],
                ["ret", ["boolean", empty]],
                ["ret", ["boolean", !empty]]
            ])
    })
}

pub(crate) fn lower(
    bytes: &[u8],
    roots: &[String],
    artifacts: &SourceArtifacts,
    authorized: &[u8],
    profile: Profile,
) -> Result<LinkedProgram> {
    if authorized != include_bytes!("../../optional-text-host.json") {
        return Err("unreviewed optional text host table".into());
    }
    let rejection = match profile {
        Profile::Query => SHAPE,
        Profile::Ordered => "expected checked scalar calls building a fresh word vector",
    };
    let raw: Input = serde_json::from_slice(bytes).map_err(|_| rejection)?;
    let ordered = profile == Profile::Ordered;
    if raw.version != 1
        || roots.is_empty()
        || raw.functions.len() > 256
        || raw
            .functions
            .iter()
            .take(roots.len())
            .map(|f| &f.name)
            .ne(roots)
        || !(1..=2).contains(&raw.hosts.len())
        || (!ordered && (raw.functions.len() != roots.len() || raw.hosts.len() != 1))
    {
        return Err(rejection.into());
    }
    let rust = source_provenance::bound_source(Some(&raw.source_target), Some(artifacts))?;
    let namespace = roots[0].split_once('.').ok_or(SOURCE)?.0;
    let krate = &rust.translated.crate_name;
    if namespace.is_empty()
        || !artifacts.lean_module.starts_with(&format!(
            "-- THIS FILE WAS AUTOMATICALLY GENERATED BY AENEAS\n-- [{krate}]\n"
        ))
    {
        return Err(SOURCE.into());
    }
    let mut hosts = Vec::new();
    let mut query = None;
    let mut producer = None;
    for host in &raw.hosts {
        let signature = match host.result {
            REPLY if query.is_none() => {
                query = Some(host.name.as_str());
                "Std.U32 → Result (Option String)"
            }
            WORD if ordered && producer.is_none() => {
                producer = Some(host.name.as_str());
                "Std.U32 → Result Std.U32"
            }
            _ => return Err(rejection.into()),
        };
        if host.parameters != [WORD] {
            return Err(rejection.into());
        }
        let symbol = &host.symbol;
        if host.name != format!("{namespace}.{symbol}")
            || symbol.contains('.')
            || !provenance::generated_axiom(
                artifacts.lean_module.lines(),
                namespace,
                &format!("{krate}::{symbol}"),
                symbol,
                signature,
            )
        {
            return Err(SOURCE.into());
        }
        local(&rust, symbol, true)?;
        hosts.push(Host {
            name: host.name.clone(),
            symbol: symbol.clone(),
            parameters: vec![WORD.scalar()?],
            result: host.result.scalar()?,
        });
    }
    if producer.is_some() != ordered {
        return Err(rejection.into());
    }
    let types = Types {
        source: &rust,
        text: owned_text::Intrinsics::identify(&rust)?,
        vectors: crate::scalar_core::vectors::Intrinsics::identify(&rust)?,
        option: l::option_schema::identify(&rust)?
            .and_then(|id| rust.translated.type_decls.get(id))
            .and_then(Option::as_ref),
    };
    let helpers: Vec<_> = raw.functions[roots.len()..]
        .iter()
        .map(|f| f.name.as_str())
        .collect();
    let mut functions = Vec::new();
    let mut queried = false;
    let mut built = false;
    for (index, f) in raw.functions.iter().enumerate() {
        let (ns, name) = f.name.split_once('.').ok_or(SOURCE)?;
        if ns != namespace {
            return Err(SOURCE.into());
        }
        let valid = match (index < roots.len(), f.parameters.as_slice(), f.result) {
            (true, [WORD], NESTED) => {
                queried = true;
                query.is_some_and(|host| body_matches(&f.body, host))
            }
            (true, [REPLY], FLAG) if ordered => presence(&f.body),
            (true, [], WORDS) if ordered => {
                built = true;
                producer.is_some_and(|host| super::sequence::build(&f.body, host, &helpers))
            }
            (false, [WORD, WORD], WORD) if ordered => super::sequence::choice(&f.body),
            _ => false,
        };
        if !valid {
            return Err(rejection.into());
        }
        types.caller(name, f)?;
        functions.push(Declaration {
            name: f.name.clone(),
            parameters: f
                .parameters
                .iter()
                .copied()
                .map(Kind::scalar)
                .collect::<Result<_>>()?,
            result: f.result.scalar()?,
            body: f.body.clone(),
        });
    }
    if built != ordered || queried != query.is_some() {
        return Err(rejection.into());
    }
    let doc = Document {
        version: 1,
        functions,
        records: vec![],
        enums: vec![],
        source_target: Some(raw.source_target),
        hosts,
    };
    let mut linked = super::link(&doc, &rust, authorized, roots)?;
    let (program, declarations) =
        lower_document(&doc, roots, &mut linked, Features::HostedValues, None)?;
    if declarations.len() != doc.functions.len() {
        return Err(rejection.into());
    }
    Ok(LinkedProgram {
        program,
        declarations,
        capabilities: linked.capabilities,
        targets: linked.targets,
    })
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn guarded_lookup_preserves_argument_callee_and_reply() {
        let host = "Example.lookup";
        let body = json!(["branch", ["equal", ["param", 0], ["literal", u32::MAX]],
            ["ret", ["none", {"option":"string"}]],
            ["bind", {"option":"string"}, ["call", host, [["param",0]]],
                ["ret", ["some", ["local",0]]]]]);
        assert!(body_matches(&body, host));
        assert!(!body_matches(&body, "Other.lookup"));
        for (path, wrong) in [
            ("/1/2/1", json!(1u64 << 32)),
            ("/1/1/1", json!(1)),
            ("/2/1", json!(["none", "string"])),
            ("/3/2/2/0", json!(["literal", 7])),
            ("/3/3/1", json!(["local", 0])),
            ("/3/3/1/1", json!(["param", 0])),
        ] {
            let mut bad = body.clone();
            *bad.pointer_mut(path).unwrap() = wrong;
            assert!(!body_matches(&bad, host), "{path}");
        }
    }
}
