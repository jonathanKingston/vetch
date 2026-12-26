//! Pinned, non-generic inherent integer methods. Only reachable methods
//! must pass the witness. No local shim or name-only match is an intrinsic.
use super::{Env, Lower, RecordContext, Result, c, l, words};
use c::{Arithmetic, WordOp};
use serde_json::json;

const U32: c::Type = c::Type::UInt(c::UInt::U32);
const U64: c::Type = c::Type::UInt(c::UInt::U64);
#[derive(Clone, Copy)]
pub(crate) enum Method {
    Wrap(Arithmetic),
    Neg,
    CheckedNeg,
    Shift(WordOp),
    Checked(Arithmetic),
}

impl Method {
    /// The frontends independently check method identity and operand types.
    /// Only the wrapping and checked binary operations share this expansion.
    pub(crate) fn binary(
        self,
        word: c::Type,
        left: c::ValueId,
        right: c::ValueId,
        mut push: impl FnMut(c::Operation) -> c::ValueId,
    ) -> Result<c::Operation> {
        if word == U64 && matches!(self, Self::Wrap(Arithmetic::Mul)) {
            return Ok(c::Operation::Binary {
                ty: c::UInt::U64,
                op: Arithmetic::Mul,
                overflow: c::Overflow::Wrapping,
                left,
                right,
            });
        }
        if !matches!(word, U32 | c::Type::I32) {
            return Err("expected a 32-bit integer for a word method".into());
        }
        let signed = word == c::Type::I32;
        let right = if matches!(self, Self::Shift(_)) {
            let mask = push(c::Operation::Literal(words::constant(31)));
            push(c::Operation::Word32 {
                op: WordOp::And,
                left: right,
                right: mask,
            })
        } else {
            right
        };
        let cast = |value, target| c::Operation::Numeric(c::Numeric::Cast { value, target });
        Ok(match self {
            Method::Neg | Method::CheckedNeg => {
                return Err("integer negation requires unary lowering".into());
            }
            Method::Shift(op) if signed => {
                c::Operation::Numeric(c::Numeric::SignedWord { op, left, right })
            }
            Method::Shift(op) => c::Operation::Word32 { op, left, right },
            Method::Checked(op) if signed => {
                c::Operation::Numeric(c::Numeric::TryI32 { op, left, right })
            }
            Method::Checked(op) => c::Operation::CheckedU32 { op, left, right },
            Method::Wrap(op) => {
                // Signed and unsigned wrapping arithmetic have the same low
                // 32 bits. Only signed right shift needs its own operation.
                let (left, right) = if signed {
                    (push(cast(left, U32)), push(cast(right, U32)))
                } else {
                    (left, right)
                };
                let bits = c::Operation::Binary {
                    ty: c::UInt::U32,
                    op,
                    left,
                    right,
                    overflow: c::Overflow::Wrapping,
                };
                if signed { cast(push(bits), word) } else { bits }
            }
        })
    }

    pub(crate) fn wrapping_binary(name: &str) -> Option<Self> {
        Some(match name {
            "wrapping_add" => Self::Wrap(Arithmetic::Add),
            "wrapping_sub" => Self::Wrap(Arithmetic::Sub),
            "wrapping_mul" => Self::Wrap(Arithmetic::Mul),
            "wrapping_shl" => Self::Shift(WordOp::Shl),
            "wrapping_shr" => Self::Shift(WordOp::Shr),
            _ => return None,
        })
    }

    fn result(self, ty: c::Type) -> c::Type {
        match self {
            Self::Checked(_) | Self::CheckedNeg => {
                c::Type::Option(c::OptionPayload::of(ty).expect("checked word"))
            }
            _ => ty,
        }
    }

    fn name(name: &str) -> Option<Self> {
        match name {
            "wrapping_neg" => Some(Self::Neg),
            "checked_neg" => Some(Self::CheckedNeg),
            _ => Self::checked_binary(name).or_else(|| Self::wrapping_binary(name)),
        }
    }

    pub(crate) fn checked_binary(name: &str) -> Option<Self> {
        Some(match name {
            "checked_add" => Self::Checked(Arithmetic::Add),
            "checked_sub" => Self::Checked(Arithmetic::Sub),
            "checked_mul" => Self::Checked(Arithmetic::Mul),
            "checked_div" => Self::Checked(Arithmetic::Div),
            "checked_rem" => Self::Checked(Arithmetic::Rem),
            _ => return None,
        })
    }
}

impl RecordContext<'_> {
    pub(crate) fn word_method(&self, call: &l::CallStatement) -> Result<Option<(Method, c::Type)>> {
        let Some(source) = self.word_source else {
            return Ok(None);
        };
        let l::Function::Regular(target) = &call.call.func;
        let l::FunctionKind::Fun(id) = target.kind;
        let Some(d) = source.fun_decls.get(id).and_then(Option::as_ref) else {
            return Ok(None);
        };
        let meta = &d.item_meta;
        let [krate, module, l::PathPart::Other(binder), name] = meta.name.as_slice() else {
            return Ok(None);
        };
        if krate.ident() != Some("core") || module.ident() != Some("num") {
            return Ok(None);
        }
        let Some(method) = name.ident().and_then(Method::name) else {
            return Ok(None);
        };
        let unsigned = json!({"Untagged":{"Scalar":{"Integer":{"Unsigned":"U32"}}}});
        let signed = json!({"Untagged":{"Scalar":{"Integer":{"Signed":"I32"}}}});
        let ty = &binder["Impl"]["Ty"]["skip_binder"];
        let word = if ty == &unsigned && !matches!(method, Method::CheckedNeg) {
            U32
        } else if matches!(method, Method::Wrap(Arithmetic::Mul))
            && self.shared_profile.is_some()
            && ty == &json!({"Untagged":{"Scalar":{"Integer":{"Unsigned":"U64"}}}})
        {
            U64
        } else if ty == &signed {
            c::Type::I32
        } else {
            return Ok(None);
        };
        let params = json!({"regions":[],"types":[],"const_generics":[],"trait_clauses":[],"outlives":[],"trait_type_constraints":[]});
        let args = json!({"regions":[],"types":[],"const_generics":[],"trait_refs":[]});
        let empty_impl =
            json!({"Impl":{"Ty":{"params":params,"skip_binder":ty,"kind":"InherentImplBlock"}}});
        // Charon no longer serializes item_names. Foreign methods need not
        // have short_names, so check uniqueness against the function slots.
        let duplicate = source.fun_decls.iter().enumerate().any(|(index, slot)| {
            let Some(other) = slot else { return false };
            index != id
                && (other.def_id == id
                    || matches!(other.item_meta.name.as_slice(),
                    [a,b,l::PathPart::Other(owner),n] if a.ident() == krate.ident()
                    && b.ident() == module.ident() && owner == binder && n.ident() == name.ident()))
        });
        let canonical = |part: &l::PathPart| matches!(part,l::PathPart::Ident{ident:(_,n)} if n==0);
        if d.def_id != id
            || meta.is_local
            || meta.is_extern
            || !meta.attr_info.public
            || meta.opacity != "Foreign"
            || meta.lang_item.is_some()
            || !meta.diagnostic_item.is_null()
            || ![krate, module, name].into_iter().all(canonical)
            || *binder != empty_impl
            || json!(d.generics) != params
            || d.src != json!({"InherentImpl":{"self_ty":ty}})
            || d.body != "Opaque"
            || duplicate
        {
            return Err("invalid inherent integer method identity".into());
        }
        let (inputs, expected) = match method {
            Method::Neg | Method::CheckedNeg => (vec![ty], vec![word]),
            Method::Shift(_) => (vec![ty, &unsigned], vec![word, U32]),
            _ => (vec![ty, ty], vec![word, word]),
        };
        let output = if matches!(method, Method::Checked(_) | Method::CheckedNeg) {
            let option = self
                .option_declaration
                .ok_or("checked method requires standard Option")?;
            let mut generics = args.clone();
            generics["types"] = json!([ty]);
            json!({"Untagged":{"Adt":{"id":option.def_id,"generics":generics,"builtin":null}}})
        } else {
            ty.clone()
        };
        if d.signature
            != json!({"is_unsafe":false,"abi":"Rust","is_variadic":false,"inputs":inputs,"output":output})
            || call.call.safety != "Inherit"
            || json!(target.generics) != args
            || call.call.args.len() != inputs.len()
            || call
                .call
                .args
                .iter()
                .zip(expected)
                .any(|(arg, want)| super::ty(arg.ty()) != Ok(want))
            || self.ty(call.dest.ty.get())? != method.result(word)
        {
            return Err("invalid inherent integer method signature or call".into());
        }
        super::cleanup_free_call(call)?;
        Ok(Some((method, word)))
    }
}

impl Lower<'_> {
    pub(super) fn lower_word_method(
        &mut self,
        (method, word): (Method, c::Type),
        call: &l::CallStatement,
        env: &Env,
        out: &mut Vec<c::Instruction>,
    ) -> Result<(c::ValueId, c::Type)> {
        self.check_unwind_storage(call)?;
        let result = method.result(word);
        if self.locate(&call.dest)?.2 != result {
            return Err("integer method destination type mismatch".into());
        }
        let mut read = |arg, want| {
            let (v, ty) = self.operand(arg, env, out)?;
            if ty != want {
                return Err("integer method operand type mismatch".to_string());
            }
            Ok(v)
        };
        let first = read(&call.call.args[0], word)?;
        let signed = word == c::Type::I32;
        let (operation, left, right) = match method {
            Method::Neg | Method::CheckedNeg => {
                let zero = if signed {
                    c::Value::I32(0)
                } else {
                    words::constant(0)
                };
                let zero = self.push(c::Operation::Literal(zero), out);
                let sub = if matches!(method, Method::Neg) {
                    Method::Wrap(Arithmetic::Sub)
                } else {
                    Method::Checked(Arithmetic::Sub)
                };
                (sub, zero, first)
            }
            Method::Shift(_) => (method, first, read(&call.call.args[1], U32)?),
            _ => (method, first, read(&call.call.args[1], word)?),
        };
        let op = operation.binary(word, left, right, |op| self.push(op, out))?;
        Ok((self.push(op, out), result))
    }
}
