//! Private typed Core helpers for scalar Option and Result extraction. As
//! ordinary calls they preserve eager evaluation of the fallback and message,
//! including when Some/Ok makes the argument's value irrelevant.
use super::{Env, Lower, RecordContext, Result, c, cleanup_free_call, l, wire_views};

mod identity;
pub(crate) use identity::predicate;

pub(crate) fn option_extract(
    unit: &l::Translated,
    target: &l::FunctionRef,
    adt: &l::Adt,
    fallback: bool,
) -> bool {
    let l::FunctionKind::Fun(id) = target.kind;
    let method = if fallback { Method::Or } else { Method::Unwrap };
    identity::candidate(unit, id) == Some((method, false))
        && identity::extraction(unit, target, adt, method, false, &[])
}

const INVALID: &str = "invalid standard Option or Result extraction";

/// Check the inherent Result::unwrap_or identity for a closed parse leaf.
/// Its caller validates the concrete Result schema, both moves, destination
/// and unwind sequence. No opaque error is admitted as a Core value.
pub(crate) fn result_or(unit: &l::Translated, call: &l::CallStatement) -> bool {
    let l::Function::Regular(target) = &call.call.func;
    let l::FunctionKind::Fun(id) = target.kind;
    let [receiver, fallback] = call.call.args.as_slice() else {
        return false;
    };
    let l::Type::Adt(adt) = receiver.ty() else {
        return false;
    };
    identity::candidate(unit, id) == Some((Method::Or, true))
        && identity::extraction(
            unit,
            target,
            adt,
            Method::Or,
            true,
            std::slice::from_ref(fallback),
        )
}

/// Route only private, directly extracted scalar Result locals. Public Result
/// values and match/try arms retain the payload profile. The scalar frontend
/// still checks the complete call, declaration and implementation witnesses.
pub(crate) fn private_result(
    unit: &l::Translated,
    body: &serde_json::Value,
    local: &l::Local,
    args: usize,
    decl: &l::TypeDeclaration,
) -> bool {
    let l::Type::Adt(adt) = local.ty.get() else {
        return false;
    };
    if local.index <= args
        || !matches!(l::result_schema::payloads(decl, adt), Ok(Some(values))
            if values.iter().all(|v| super::ty(v.get()).is_ok_and(scalar)))
    {
        return false;
    }
    body["Structured"]["body"]["statements"]
        .as_array()
        .into_iter()
        .flatten()
        .filter_map(|s| s["kind"].get("Call"))
        .filter_map(|c| serde_json::from_value::<l::CallStatement>(c.clone()).ok())
        .any(|call| {
            let l::Function::Regular(target) = &call.call.func;
            let l::FunctionKind::Fun(id) = target.kind;
            matches!(identity::candidate(unit, id), Some((_, true)))
                && matches!(call.call.args.first(), Some(l::Operand::Move(place))
                    if matches!(place.kind, l::PlaceKind::Local(i) if i == local.index))
        })
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum Method {
    Unwrap,
    Expect,
    Or,
}

#[derive(Clone, Copy, PartialEq, Eq)]
pub(crate) struct Extraction {
    method: Method,
    receiver: c::Type,
    payload: c::Type,
    error: Option<c::Type>,
}

impl Extraction {
    fn parameters(self) -> Vec<c::Type> {
        let mut parameters = vec![self.receiver];
        match self.method {
            Method::Or => parameters.push(self.payload),
            Method::Expect => parameters.push(c::Type::Str),
            Method::Unwrap => {}
        }
        parameters
    }

    fn lower(self) -> c::Function {
        let parameters = self.parameters();
        let receiver = c::ValueId(0);
        let success = c::Edge {
            target: c::BlockId(1),
            arguments: vec![],
        };
        let mut rejected = vec![];
        if let Some(error) = self.error {
            rejected.push((c::ValueId(3), error));
        }
        let (arguments, failure) = if self.method == Method::Or {
            rejected.push((c::ValueId(4), self.payload));
            (vec![c::ValueId(1)], c::Terminator::Return(c::ValueId(4)))
        } else {
            (vec![], c::Terminator::Trap(c::Trap::Explicit))
        };
        let other = c::Edge {
            target: c::BlockId(2),
            arguments,
        };
        let dispatch = if self.error.is_some() {
            c::Terminator::MatchResult {
                result: receiver,
                ok: success,
                err: other,
            }
        } else {
            c::Terminator::MatchOptionalRecord {
                option: receiver,
                some: success,
                none: other,
            }
        };
        let block = |parameters, terminator| c::Block {
            parameters,
            instructions: vec![],
            terminator,
        };
        c::Function {
            blocks: vec![
                block(
                    parameters
                        .iter()
                        .enumerate()
                        .map(|(i, &ty)| (c::ValueId(i), ty))
                        .collect(),
                    dispatch,
                ),
                block(
                    vec![(c::ValueId(2), self.payload)],
                    c::Terminator::Return(c::ValueId(2)),
                ),
                block(rejected, failure),
            ],
            parameters,
            result: self.payload,
        }
    }
}

fn scalar(ty: c::Type) -> bool {
    matches!(
        ty,
        c::Type::Bool | c::Type::UInt(c::UInt::U32) | c::Type::I32 | c::Type::Unit
    )
}

impl RecordContext<'_> {
    pub(crate) fn extraction(&self, call: &l::CallStatement) -> Result<Option<Extraction>> {
        let Some(source) = self.pattern_source else {
            return Ok(None);
        };
        let l::Function::Regular(target) = &call.call.func;
        let l::FunctionKind::Fun(id) = target.kind;
        let Some((method, result)) = identity::candidate(&source.translated, id) else {
            return Ok(None);
        };
        let Some((receiver, extra)) = call.call.args.split_first() else {
            return Err(INVALID.into());
        };
        let l::Type::Adt(adt) = receiver.ty() else {
            return Err(INVALID.into());
        };
        let ty = self.ty(receiver.ty())?;
        let (payload, error) = match ty {
            c::Type::Result(layout) if result => (
                layout.payload(c::ResultArm::Ok),
                Some(layout.payload(c::ResultArm::Err)),
            ),
            c::Type::Option(payload) if !result => (payload.ty(), None),
            _ => return Err(INVALID.into()),
        };
        let expected = match method {
            Method::Unwrap => None,
            Method::Or => Some(payload),
            Method::Expect => Some(c::Type::Str),
        };
        if !scalar(payload)
            || error.is_some_and(|ty| !scalar(ty))
            || call.call.safety != "Inherit"
            || self.ty(call.dest.ty.get())? != payload
            || extra.len() != usize::from(expected.is_some())
            || extra
                .first()
                .is_some_and(|arg| super::ty(arg.ty()).ok() != expected)
            || !identity::extraction(&source.translated, target, adt, method, result, extra)
        {
            return Err(INVALID.into());
        }
        cleanup_free_call(call)?;
        Ok(Some(Extraction {
            method,
            receiver: ty,
            payload,
            error,
        }))
    }
}

#[derive(Default)]
pub(crate) struct Methods {
    first: usize,
    methods: Vec<Extraction>,
}

impl Methods {
    pub(crate) fn discover(
        &mut self,
        records: &RecordContext<'_>,
        call: &l::CallStatement,
    ) -> Result<bool> {
        let Some(extraction) = records.extraction(call)? else {
            return Ok(false);
        };
        if !self.methods.contains(&extraction) {
            self.methods.push(extraction);
        }
        Ok(true)
    }

    // Generic methods can appear at multiple scalar types in a single unit.
    pub(crate) fn link(&mut self, first: usize) -> Result<Vec<c::Function>> {
        if first + self.methods.len() > 256 {
            return Err("scalar function budget exceeded".into());
        }
        self.first = first;
        Ok(self
            .methods
            .iter()
            .copied()
            .map(Extraction::lower)
            .collect())
    }
}

impl Lower<'_> {
    pub(super) fn lower_extraction(
        &mut self,
        method: Extraction,
        call: &l::CallStatement,
        env: &Env,
        out: &mut Vec<c::Instruction>,
    ) -> Result<(c::ValueId, c::Type)> {
        self.check_unwind_storage(call)?;
        let helpers = &self.records.extractions;
        let index = helpers
            .methods
            .iter()
            .position(|x| *x == method)
            .ok_or(INVALID)?;
        let function = c::FunctionId(helpers.first + index);
        if method.method == Method::Expect {
            let l::Function::Regular(target) = &call.call.func;
            let l::Type::Ref(region, _, _) = call.call.args[1].ty() else {
                return Err(INVALID.into());
            };
            if !wire_views::body_region(region, self.body_regions)
                || !wire_views::body_region(&target.generics["regions"][0], self.body_regions)
            {
                return Err(INVALID.into());
            }
        }
        let mut arguments = vec![];
        for (argument, expected) in call.call.args.iter().zip(method.parameters()) {
            let (value, ty) = self.operand(argument, env, out)?;
            if ty != expected {
                return Err(INVALID.into());
            }
            arguments.push(value);
        }
        Ok((
            self.push(
                c::Operation::Call {
                    function,
                    arguments,
                },
                out,
            ),
            method.payload,
        ))
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn private_extractors_distinguish_false_from_absence_and_err() {
        let layout = c::ResultType::new(
            c::ResultPayload::Value(c::OptionPayload::Bool),
            c::ResultPayload::Value(c::OptionPayload::I32),
        );
        let option = |value: Option<bool>| c::Value::Option {
            payload: c::OptionPayload::Bool,
            value: value.map(|v| c::Value::Bool(v).into()),
        };
        let result = |arm, payload: c::Value| c::Value::Result {
            layout,
            arm,
            payload: payload.into(),
        };
        for (good, bad, error) in [
            (option(Some(false)), option(None), None),
            (
                result(c::ResultArm::Ok, c::Value::Bool(false)),
                result(c::ResultArm::Err, c::Value::I32(-1)),
                Some(c::Type::I32),
            ),
        ] {
            for method in [Method::Unwrap, Method::Expect, Method::Or] {
                let extraction = Extraction {
                    method,
                    receiver: good.ty(),
                    payload: c::Type::Bool,
                    error,
                };
                for profile in [c::PointerWidth::Bits32, c::PointerWidth::Bits64] {
                    let f = extraction.lower().validate(profile).unwrap();
                    let run = |value| {
                        let mut args = vec![value];
                        match method {
                            Method::Unwrap => {}
                            Method::Expect => args.push(c::Value::Str("message".into())),
                            Method::Or => args.push(c::Value::Bool(true)),
                        }
                        f.execute(&args)
                    };
                    assert_eq!(run(good.clone()), Ok(c::Value::Bool(false)));
                    let rejected = if method == Method::Or {
                        Ok(c::Value::Bool(true))
                    } else {
                        Err(c::ExecutionError::Trap(c::Trap::Explicit))
                    };
                    assert_eq!(run(bad.clone()), rejected);
                }
            }
        }
    }
}
