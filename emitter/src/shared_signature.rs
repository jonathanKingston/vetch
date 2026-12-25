//! Authenticate the selected public shape before running the functional
//! translator. Only anonymous, independent shared byte views are erased.
//! Generic results require an explicit closed signed pair. No borrowed
//! result or host capability is inferred.
use super::{Result, Type, UInt, llbc};
use core_ir::CompilationUnit;

pub(super) struct Signature {
    parameters: Vec<Type>,
    result: Output,
}

enum Output {
    Scalar(Type),
    Record {
        name: String,
        fields: Vec<(String, Output)>,
    },
}

// Core retains record layouts by index. Compare the namespace-qualified
// names from the checked document as well, even for two empty layouts.
#[derive(serde::Deserialize)]
struct Named {
    name: String,
}
#[derive(serde::Deserialize)]
pub(super) struct Names {
    #[serde(default)]
    records: Vec<Named>,
}

impl Output {
    fn matches(&self, unit: &CompilationUnit, names: &Names, ty: Type) -> bool {
        match (self, ty) {
            (Self::Scalar(expected), ty) => *expected == ty,
            (Self::Record { name, fields }, Type::Record(id)) => {
                let Some(layout) = unit.records().get(id.0) else {
                    return false;
                };
                names.records.get(id.0).is_some_and(|n| n.name == *name)
                    && layout.fields.len() == fields.len()
                    && fields
                        .iter()
                        .zip(&layout.fields)
                        .all(|((name, ty), field)| {
                            *name == field.name && ty.matches(unit, names, field.ty)
                        })
            }
            _ => false,
        }
    }
}

impl Signature {
    pub(super) fn signed(&self) -> bool {
        self.parameters.contains(&Type::I32) || matches!(self.result, Output::Scalar(Type::I32))
    }

    pub(super) fn signed_pair(&self) -> bool {
        matches!(&self.result, Output::Record { fields, .. }
            if fields.len() == 2 && fields.iter().all(|(_, ty)| matches!(ty, Output::Scalar(Type::I32))))
    }

    pub(super) fn byte_input(&self) -> bool {
        self.parameters.contains(&Type::UInt(UInt::U8))
    }

    pub(super) fn byte_port(&self) -> bool {
        self.byte_input() || matches!(self.result, Output::Scalar(Type::UInt(UInt::U8)))
    }

    pub(super) fn bytes(&self) -> bool {
        self.parameters.contains(&Type::ByteSlice)
    }

    pub(super) fn flat_return(&self) -> bool {
        match &self.result {
            Output::Scalar(_) => true,
            Output::Record { fields, .. } => fields
                .iter()
                .all(|(_, ty)| matches!(ty, Output::Scalar(Type::UInt(UInt::U32) | Type::Bool))),
        }
    }

    pub(super) fn owned_record(&self) -> bool {
        !self.bytes() && matches!(&self.result, Output::Record { .. })
    }

    pub(super) fn matches(&self, unit: &CompilationUnit, names: &Names, index: usize) -> bool {
        let ir = unit.functions()[index].ir();
        ir.parameters == self.parameters && self.result.matches(unit, names, ir.result)
    }
}

// The signed profile applies only to direct scalar positions. Preserve
// the existing field rules for owned records and byte-view results.
fn scalar(ty: &llbc::Type, byte_controls: bool) -> Result<Type> {
    if byte_controls
        && matches!(ty, llbc::Type::Scalar(llbc::Scalar::Integer(llbc::IntegerType::Unsigned(w))) if w=="U8")
    {
        return Ok(Type::UInt(UInt::U8));
    }
    if matches!(ty, llbc::Type::Scalar(llbc::Scalar::Integer(llbc::IntegerType::Signed(w))) if w == "I32")
    {
        Ok(Type::I32)
    } else {
        word(ty)
    }
}

fn word(ty: &llbc::Type) -> Result<Type> {
    match ty {
        llbc::Type::Scalar(llbc::Scalar::Integer(llbc::IntegerType::Unsigned(w))) if w == "U32" => {
            Ok(Type::UInt(UInt::U32))
        }
        llbc::Type::Scalar(llbc::Scalar::Bool) => Ok(Type::Bool),
        llbc::Type::Adt(a)
            if a.builtin.as_deref() == Some("Tuple") && a.generics.values().all(Vec::is_empty) =>
        {
            Ok(Type::Unit)
        }
        _ => Err("expected a scalar public signature".into()),
    }
}

// This is a concrete instantiation, never a generic public function.
// Admit only a single unconstrained type variable used directly by both
// public fields. Core separately checks a permutation of the two inputs.
fn signed_pair_layout(d: &llbc::TypeDeclaration, adt: &llbc::Adt) -> bool {
    let Some([binder]) = d.generics.get("types").map(Vec::as_slice) else {
        return false;
    };
    let Some([argument]) = adt.generics.get("types").map(Vec::as_slice) else {
        return false;
    };
    let Some(fields) = d.kind["Struct"].as_array() else {
        return false;
    };
    let only_type = |g: &llbc::Generics| g.iter().all(|(k, v)| k == "types" || v.is_empty());
    only_type(&d.generics)
        && only_type(&adt.generics)
        && binder["index"] == 0
        && binder["name"]
            .as_str()
            .is_some_and(super::super::identifier)
        && binder["variance"] == "Covariant"
        && argument == &serde_json::json!({"Untagged":{"Scalar":{"Integer":{"Signed":"I32"}}}})
        && fields.len() == 2
        && fields[0]["name"] != fields[1]["name"]
        && fields.iter().all(|f| {
            f["name"].as_str().is_some_and(super::super::identifier)
                && f["is_positional"] == false
                && f["ty"] == serde_json::json!({"Untagged":{"TypeVar":{"Free":0}}})
        })
}

fn returned_record(
    source: &llbc::Source,
    adt: &llbc::Adt,
    flat: bool,
    remaining: &mut usize,
    depth: usize,
) -> Result<Output> {
    // Reject cyclic or exponentially expanded source layouts before starting Lean.
    if depth > 64 || *remaining == 0 {
        return Err("public record expansion limit".into());
    }
    *remaining -= 1;
    let wrong = if flat {
        "expected a public flat word record"
    } else {
        "expected an owned public word record"
    };
    let d = source
        .translated
        .type_decls
        .get(adt.id)
        .and_then(Option::as_ref)
        .ok_or(wrong)?;
    use llbc::PathPart::Ident;
    let generic = d
        .generics
        .values()
        .chain(adt.generics.values())
        .any(|v| !v.is_empty());
    if adt.builtin.is_some()
        || (generic && (flat || depth != 0 || !signed_pair_layout(d, adt)))
        || d.def_id != adt.id
        || d.src != "Normal"
        || !d.item_meta.is_local
        || d.item_meta.is_extern
        || !d.item_meta.attr_info.public
        || !matches!(d.item_meta.name.as_slice(),
            [Ident { ident: (owner, x) }, Ident { ident: (name, y) }]
            if owner == &source.translated.crate_name && x == 0 && y == 0 && super::super::identifier(name))
    {
        return Err(wrong.into());
    }
    let llbc::RecordKind::Struct(fields) =
        serde_json::from_value(d.kind.clone()).map_err(|_| wrong)?;
    let fields = fields
        .into_iter()
        .enumerate()
        .map(|(index, f)| {
            if d.kind["Struct"][index]["attr_info"]["public"] != true {
                return Err(wrong.into());
            }
            let ty = match f.ty.get() {
                llbc::Type::TypeVar(_) if generic => Output::Scalar(Type::I32),
                llbc::Type::Adt(inner) if !flat && inner.builtin.is_none() => {
                    returned_record(source, inner, flat, remaining, depth + 1)?
                }
                other => {
                    let t = word(other)?;
                    if t == Type::Unit {
                        return Err(wrong.into());
                    }
                    Output::Scalar(t)
                }
            };
            Ok((f.name, ty))
        })
        .collect::<Result<Vec<_>>>()?;
    if flat && fields.is_empty() {
        return Err(wrong.into());
    }
    let name = d.item_meta.name[1].ident().ok_or(wrong)?;
    Ok(Output::Record {
        name: format!("AuditSource.{name}"),
        fields,
    })
}

pub(super) fn public_signature(
    source: &llbc::Source,
    name: &str,
    byte_controls: bool,
) -> Result<Signature> {
    let mut matches = source.translated.fun_decls.iter().flatten().filter(|d| {
        d.item_meta.is_local
            && d.src == "Normal"
            && d.item_meta.name.last().and_then(llbc::PathPart::ident) == Some(name)
    });
    let d = matches.next().ok_or("missing source declaration")?;
    let sig: llbc::Signature = serde_json::from_value(d.signature.clone())
        .map_err(|e| format!("invalid signature for {name}: {e}"))?;
    if matches.next().is_some()
        || !d.item_meta.attr_info.public
        || d.item_meta.is_extern
        || d.generics
            .iter()
            .any(|(k, v)| k != "regions" && !v.is_empty())
        || !d
            .body
            .get("Structured")
            .is_some_and(serde_json::Value::is_object)
        || sig.is_unsafe != false
        || sig.abi != "Rust"
        || sig.is_variadic
    {
        return Err(format!(
            "expected one safe public Rust definition for {name}"
        ));
    }
    let regions = d.generics.get("regions").map_or(&[][..], Vec::as_slice);
    let mut next = 0;
    let mut parameters = Vec::new();
    for param in &sig.inputs {
        let ty = match param.get() {
            llbc::Type::Ref(region, inner, llbc::Mutability::Shared)
                if matches!(inner.get(), llbc::Type::Slice(item, None)
                    if matches!(item.get(), llbc::Type::Scalar(llbc::Scalar::Integer(llbc::IntegerType::Unsigned(w))) if w == "U8")) =>
            {
                if *region != serde_json::json!({"Var": {"Free": next}})
                    || !regions.get(next).is_some_and(|binder| {
                        binder["index"] == next
                            && binder["late_bound"] == true
                            && binder.get("name").is_some_and(serde_json::Value::is_null)
                    })
                {
                    return Err("expected an independent shared byte lifetime".into());
                }
                next += 1;
                Type::ByteSlice
            }
            other => scalar(other, byte_controls)?,
        };
        if ty == Type::Unit {
            return Err("public unit parameters are unsupported".into());
        }
        parameters.push(ty);
    }
    if next != regions.len() {
        return Err("unused public lifetime".into());
    }
    let result = match sig.output.get() {
        llbc::Type::Adt(adt) if adt.builtin.is_none() => {
            let mut remaining = 256;
            returned_record(source, adt, next > 0, &mut remaining, 0)?
        }
        ty => Output::Scalar(scalar(ty, byte_controls)?),
    };
    let signature = Signature { parameters, result };
    if signature.signed_pair() && signature.parameters != [Type::I32, Type::I32] {
        return Err("signed pair requires two signed parameters".into());
    }
    Ok(signature)
}
