//! Exact pinned source signatures for builtin readonly Str methods.
use super::super::{Intrinsics, Result, arguments, l, parameters, signature, tag};
use super::shared_ref;
use serde_json::{Value, json};

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum Method {
    Trim,
    IsEmpty,
    Len,
}

impl Method {
    fn name(self) -> &'static str {
        match self {
            Self::Trim => "trim",
            Self::IsEmpty => "is_empty",
            Self::Len => "len",
        }
    }

    fn diagnostic(self) -> Value {
        match self {
            Self::Trim => json!("str_trim"),
            Self::IsEmpty => Value::Null,
            Self::Len => json!("str_len"),
        }
    }

    fn variance(self) -> &'static str {
        match self {
            Self::Trim => "Invariant",
            Self::IsEmpty | Self::Len => "Covariant",
        }
    }

    fn path(self, decl: &l::Declaration) -> Option<&Value> {
        match decl.item_meta.name.as_slice() {
            [core, string, l::PathPart::Other(source), method]
                if core.ident() == Some("core")
                    && string.ident() == Some("str")
                    && method.ident() == Some(self.name()) =>
            {
                Some(source)
            }
            _ => None,
        }
    }

    pub(crate) fn classify(decl: &l::Declaration) -> Option<Self> {
        if decl.item_meta.diagnostic_item == "str_trim" || Self::Trim.path(decl).is_some() {
            Some(Self::Trim)
        } else if Self::IsEmpty.path(decl).is_some() {
            Some(Self::IsEmpty)
        } else if Self::Len.path(decl).is_some() {
            Some(Self::Len)
        } else {
            None
        }
    }

    pub(in crate::scalar_core::owned_text) fn check_declaration(
        self,
        decl: &l::Declaration,
        view: &Value,
    ) -> Result<()> {
        let inherent = json!({"Impl":{"Ty":{
            "params":parameters(json!([])),"skip_binder":view,"kind":"InherentImplBlock"
        }}});
        let scope = parameters(json!([{"index":0,"name":null,"variance":self.variance(),
            "mutability":"Unknown","late_bound":true}]));
        let input = tag(json!({"Ref":[{"Var":{"Free":0}},view,"Shared"]}));
        let output = match self {
            Self::Trim => input.clone(),
            Self::IsEmpty => tag(json!({"Scalar":"Bool"})),
            Self::Len => tag(json!({"Scalar":{"Integer":{"Unsigned":"Usize"}}})),
        };
        if decl.item_meta.diagnostic_item != self.diagnostic()
            || decl.item_meta.is_local
            || decl.item_meta.is_extern
            || self.path(decl) != Some(&inherent)
            || decl.src != json!({"InherentImpl":{"self_ty":view}})
            || serde_json::to_value(&decl.generics).ok() != Some(scope)
            || decl.signature != signature(input, output)
            || decl.body != "Opaque"
        {
            return Err(format!(
                "str::{} declaration identity or signature mismatch",
                self.name()
            ));
        }
        Ok(())
    }
}

impl Intrinsics {
    pub(crate) fn validate_str_method(
        &self,
        call: &l::CallStatement,
        checked_cleanup: bool,
    ) -> Result<Option<Method>> {
        let l::Function::Regular(target) = &call.call.func;
        let l::FunctionKind::Fun(declaration) = target.kind;
        let Some((method, checked)) = self.str_methods.get(&declaration) else {
            return Ok(None);
        };
        checked.clone()?;
        let [l::Operand::Move(input)] = call.call.args.as_slice() else {
            return Err(format!(
                "str::{} requires one moved shared loan",
                method.name()
            ));
        };
        let is_view = |ty: &l::Type| {
            super::promoted_str::shared_ref(ty)
                && matches!(shared_ref(ty), Some((_, adt)) if Some(adt.id) == self.str_view)
        };
        let output = match method {
            Method::Trim => is_view(call.dest.ty.get()),
            Method::IsEmpty => matches!(call.dest.ty.get(), l::Type::Scalar(l::Scalar::Bool)),
            Method::Len => call.dest.ty.get().unsigned("Usize"),
        };
        if !exact_body_arguments(target)
            || !matches!(input.kind, l::PlaceKind::Local(_))
            || !is_view(input.ty.get())
            || !matches!(call.dest.kind, l::PlaceKind::Local(_))
            || !output
            || call.call.safety != "Inherit"
        {
            return Err(format!(
                "str::{} call instantiation or place mismatch",
                method.name()
            ));
        }
        if !checked_cleanup {
            crate::scalar_core::cleanup_free_call(call)?;
        }
        Ok(Some(*method))
    }
}

pub(super) fn exact_body_arguments(target: &l::FunctionRef) -> bool {
    let regions = target.generics.get("regions").map(Vec::as_slice);
    matches!(regions, Some([r]) if r["Body"].as_u64().is_some()
        && r.as_object().is_some_and(|o|o.len()==1))
        && serde_json::to_value(&target.generics).ok() == Some(arguments(json!(regions), json!([])))
}
