//! Rustc's format_args! expansion (pinned toolchain). Only fold the complete
//! chain from a tuple of frozen primitive values to alloc::fmt::format. The
//! arguments have already been evaluated; no std formatting object escapes.
use super::*;

fn local(place: &Place) -> Option<Id> {
    match place.kind {
        PlaceKind::Local(id) => Some(id),
        _ => None,
    }
}

fn moved(arg: &Operand) -> Option<Id> {
    match arg {
        Operand::Move(p) => local(p),
        _ => None,
    }
}

fn shared(kind: &StatementKind) -> Option<(Id, &Place)> {
    let StatementKind::Assign(dst, Rvalue::Ref(b)) = kind else {
        return None;
    };
    matches!(b.kind, BorrowKind::Shared).then_some((local(dst)?, &b.place))
}

fn deref(p: &Place) -> Option<&Place> {
    match &p.kind {
        PlaceKind::Projection(base, Projection::Deref) => Some(base),
        _ => None,
    }
}

// Inline lengths 1..=127, sequential plain placeholders 0xc0, terminator 0.
// A different opcode (including width, precision or position) must fail closed.
fn interpolate(mut bytes: &[u8], args: &[String]) -> Result<String> {
    let invalid =
        || "unsupported format! template (expected plain Display placeholders)".to_string();
    let mut index = 0;
    let mut parts = Vec::new();
    loop {
        let (&tag, tail) = bytes.split_first().ok_or_else(invalid)?;
        bytes = tail;
        match tag {
            0 if bytes.is_empty() && index == args.len() => return Ok(parts.join(" + ")),
            1..=127 => {
                let (text, rest) = bytes.split_at_checked(tag.into()).ok_or_else(invalid)?;
                parts.push(js_string(std::str::from_utf8(text).map_err(|_| invalid())?));
                bytes = rest;
            }
            0xc0 => {
                // Start with a string even for adjacent numeric placeholders.
                if parts.is_empty() {
                    parts.push("\"\"".into());
                }
                parts.push(args.get(index).ok_or_else(invalid)?.clone());
                index += 1;
            }
            _ => return Err(invalid()),
        }
    }
}

impl FunctionEmitter<'_> {
    fn fmt_step<'a>(
        &self,
        kind: &'a StatementKind,
        path: &[Option<&str>],
    ) -> Option<&'a CallStatement> {
        let StatementKind::Call(step) = kind else {
            return None;
        };
        let llbc::Function::Regular(reference) = &step.call.func;
        let FunctionKind::Fun(id) = reference.kind;
        let meta = &self.module.functions.get(&id)?.item_meta;
        (!meta.is_local
            && meta
                .name
                .iter()
                .map(PathPart::ident)
                .eq(path.iter().copied())
            && step.on_unwind.statements.iter().all(|s| {
                matches!(
                    s.kind,
                    StatementKind::StorageDead(_)
                        | StatementKind::UnwindResume
                        | StatementKind::UndefinedBehavior
                )
            }))
        .then_some(step)
    }

    // With no dynamic placeholders rustc uses Arguments::from_str directly.
    pub(super) fn literal_format<'a>(
        &self,
        kind: &StatementKind,
        rest: &'a [Statement],
    ) -> Option<(&'a Place, usize, Result<String>)> {
        let from = self.fmt_step(kind, &[Some("core"), Some("fmt"), None, Some("from_str")])?;
        let [text] = from.call.args.as_slice() else {
            return None;
        };
        let (index, next) = rest.iter().enumerate().find(|(_, s)| !ignored(&s.kind))?;
        let format = self.fmt_step(&next.kind, &[Some("alloc"), Some("fmt"), Some("format")])?;
        let [input] = format.call.args.as_slice() else {
            return None;
        };
        if !text.ty().borrowed_str()
            || moved(input)? != local(&from.dest)?
            || !self.module.is_string(format.dest.ty.get())
        {
            return None;
        }
        Some((&format.dest, index + 1, self.operand(text)))
    }

    pub(super) fn format_macro<'a>(
        &self,
        tuple: &Place,
        fields: &[Operand],
        rest: &'a [Statement],
    ) -> Option<(&'a Place, usize, Result<String>)> {
        let mut steps = rest
            .iter()
            .enumerate()
            .filter(|(_, s)| !ignored(&s.kind))
            .map(|(i, s)| (i, &s.kind));
        let mut slots = BTreeMap::new();
        for _ in fields {
            let (arg, p) = shared(steps.next()?.1)?;
            let PlaceKind::Projection(base, Projection::Field(None, i)) = &deref(p)?.kind else {
                return None;
            };
            let Type::Ref(_, ty, Mutability::Shared) = fields.get(*i)?.ty() else {
                return None;
            };
            if local(base)? != local(tuple)?
                || moved(&fields[*i]).is_none()
                || !(ty.get().i32()
                    || ty.get().unsigned("U32")
                    || ty.get().boolean()
                    || ty.get().borrowed_str()
                    || self.module.is_string(ty.get()))
            {
                return None;
            }
            let step = self.fmt_step(
                steps.next()?.1,
                &[
                    Some("core"),
                    Some("fmt"),
                    Some("rt"),
                    None,
                    Some("new_display"),
                ],
            )?;
            let [input] = step.call.args.as_slice() else {
                return None;
            };
            if moved(input)? != arg {
                return None;
            }
            if slots.insert(local(&step.dest)?, *i).is_some() {
                return None;
            }
        }
        let StatementKind::Assign(args, Rvalue::Aggregate(Aggregate::Array(..), entries)) =
            steps.next()?.1
        else {
            return None;
        };
        if entries.len() != fields.len() {
            return None;
        }
        let indices = entries
            .iter()
            .map(|op| slots.remove(&moved(op)?))
            .collect::<Option<Vec<_>>>()?;
        let StatementKind::Assign(template, Rvalue::Aggregate(Aggregate::Array(ty, ..), data)) =
            steps.next()?.1
        else {
            return None;
        };
        if !ty.get().unsigned("U8") {
            return None;
        }
        let bytes = data
            .iter()
            .map(|op| {
                let Operand::Const(c) = op else { return None };
                let ConstantKind::Integer(IntegerConstant::Unsigned(width, val)) = &c.get().kind
                else {
                    return None;
                };
                (width == "U8").then(|| val.parse::<u8>().ok()).flatten()
            })
            .collect::<Option<Vec<_>>>()?;
        let mut array_ref = |src: &Place| {
            let (a, p) = shared(steps.next()?.1)?;
            let (b, q) = shared(steps.next()?.1)?;
            (local(p)? == local(src)? && local(deref(q)?)? == a).then_some(b)
        };
        let t = array_ref(template)?;
        let a = array_ref(args)?;
        let new = self.fmt_step(
            steps.next()?.1,
            &[Some("core"), Some("fmt"), None, Some("new")],
        )?;
        let [template_arg, args_arg] = new.call.args.as_slice() else {
            return None;
        };
        if moved(template_arg)? != t || moved(args_arg)? != a {
            return None;
        }
        let (end, step) = steps.next()?;
        let format = self.fmt_step(step, &[Some("alloc"), Some("fmt"), Some("format")])?;
        let [input] = format.call.args.as_slice() else {
            return None;
        };
        if moved(input)? != local(&new.dest)? || !self.module.is_string(format.dest.ty.get()) {
            return None;
        }
        let result = indices
            .into_iter()
            .map(|i| self.operand(&fields[i]))
            .collect::<Result<Vec<_>>>()
            .and_then(|values| interpolate(&bytes, &values));
        Some((&format.dest, end + 1, result))
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn adjacent_display_fields_concatenate_instead_of_adding() {
        assert_eq!(
            interpolate(&[192, 192, 0], &["x".into(), "y".into()]).unwrap(),
            r#""" + x + y"#
        );
    }

    #[test]
    fn malformed_and_non_default_templates_are_refused() {
        for bytes in [
            &[192][..],
            &[192, 0, 0],
            &[3, 97],
            &[1, 255, 192, 0],
            &[195, 32, 0, 0, 105, 4, 0, 0],
            &[192, 192, 0],
            &[0],
        ] {
            assert!(interpolate(bytes, &["x".into()]).is_err(), "{bytes:?}");
        }
    }
}
