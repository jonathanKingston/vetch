use super::{Context, Id, Result, l};
use std::collections::BTreeSet;

pub(super) const TYPE_DEPTH: u8 = 8;

#[derive(Clone, Debug, PartialEq, Eq)]
pub(super) enum Ty {
    Unit,
    Word,
    Bool,
    Float,
    Str,
    Text,
    Record(Id),
    Option(Box<Ty>),
    Result(Box<Ty>, Box<Ty>),
    Ref(Box<Ty>, bool),
    Pointer,
}

pub(super) fn parse<T: serde::de::DeserializeOwned>(raw: &serde_json::Value) -> Result<T> {
    serde_json::from_value(raw.clone()).map_err(|e| format!("invalid DOM source: {e}"))
}

impl<'s> Context<'s> {
    fn record(&self, id: Id) -> Result<&'s l::TypeDeclaration> {
        self.source
            .translated
            .type_decls
            .get(id)
            .and_then(Option::as_ref)
            .filter(|d| d.def_id == id)
            .ok_or_else(|| "missing DOM nominal type".into())
    }

    pub(super) fn fields(&self, id: Id) -> Result<Vec<(String, Ty)>> {
        let d = self.record(id)?;
        let mut names = BTreeSet::new();
        let fields = d.kind["Struct"].as_array().ok_or("expected a DOM record")?;
        if fields.is_empty()
            || fields.len() > 16
            || d.kind.as_object().is_none_or(|o| o.len() != 1)
            || !d.item_meta.is_local
            || d.item_meta.is_extern
            || d.item_meta.opacity != "Transparent"
            || d.src != "Normal"
            || d.ptr_metadata != "None"
            || d.generics.values().any(|v| !v.is_empty())
        {
            return Err("expected a closed local DOM record".into());
        }
        fields
            .iter()
            .map(|f| {
                let name = f["name"].as_str().ok_or("unnamed DOM field")?;
                let ty: l::Untagged<l::Type> = parse(&f["ty"])?;
                let ty = self.ty(ty.get())?;
                if !names.insert(name) || !matches!(ty, Ty::Bool | Ty::Word | Ty::Float | Ty::Text)
                {
                    return Err("invalid DOM field type or name".into());
                }
                Ok((name.to_owned(), ty))
            })
            .collect()
    }

    pub(super) fn signature(&self, d: &l::Declaration) -> Result<(Vec<Ty>, Ty)> {
        let sig: l::Signature = parse(&d.signature)?;
        if sig.is_variadic
            || sig.is_unsafe != false
            || sig.abi != "Rust"
            || d.generics
                .iter()
                .any(|(k, v)| k != "regions" && !v.is_empty())
        {
            return Err("expected a safe monomorphic DOM function".into());
        }
        Ok((
            sig.inputs
                .iter()
                .map(|p| self.ty(p.get()))
                .collect::<Result<_>>()?,
            self.ty(sig.output.get())?,
        ))
    }

    pub(super) fn ty(&self, t: &l::Type) -> Result<Ty> {
        self.ty_at(t, TYPE_DEPTH)
    }

    fn ty_at(&self, t: &l::Type, depth: u8) -> Result<Ty> {
        if depth == 0 {
            return Err("DOM type nesting limit exceeded".into());
        }
        Ok(match t {
            l::Type::Scalar(l::Scalar::Bool) => Ty::Bool,
            l::Type::Scalar(l::Scalar::Float(f)) if f == "F64" => Ty::Float,
            t if t.unsigned("U32") => Ty::Word,
            t if self.records.owned_text.is_string(t) => Ty::Text,
            t if self.records.owned_text.canonical_str(t) => Ty::Str,
            l::Type::Ref(_, inner, kind) if depth == TYPE_DEPTH => {
                let inner = self.ty_at(inner.get(), depth - 1)?;
                let mutable = *kind == l::Mutability::Mut;
                if mutable && inner != Ty::Record(self.state)
                    || matches!(inner, Ty::Pointer | Ty::Ref(..))
                {
                    return Err("unsupported DOM loan".into());
                }
                Ty::Ref(Box::new(inner), mutable)
            }
            l::Type::FnPtr(_) if depth == TYPE_DEPTH => Ty::Pointer,
            l::Type::Adt(a) => self.adt(a, depth)?,
            _ => return Err("unsupported DOM value".into()),
        })
    }

    pub(super) fn adt(&self, a: &l::Adt, depth: u8) -> Result<Ty> {
        let d = self.record(a.id)?;
        let simple = a.generics.len() == 4 && a.generics.values().all(Vec::is_empty);
        if simple
            && a.builtin.as_deref() == Some("Tuple")
            && d.src == serde_json::json!({"Builtin":"Tuple"})
        {
            return Ok(Ty::Unit);
        }
        if let Some(payload) = l::option_schema::payload(d, a)? {
            return Ok(Ty::Option(Box::new(self.ty_at(payload.get(), depth - 1)?)));
        }
        if let Some([yes, no]) = l::result_schema::payloads(d, a)? {
            return Ok(Ty::Result(
                Box::new(self.ty_at(yes.get(), depth - 1)?),
                Box::new(self.ty_at(no.get(), depth - 1)?),
            ));
        }
        if !simple
            || a.builtin.is_some()
            || !d.item_meta.is_local
            || d.src != "Normal"
            || !d.kind["Struct"].is_array()
        {
            return Err("unsupported DOM aggregate".into());
        }
        Ok(Ty::Record(a.id))
    }
}
