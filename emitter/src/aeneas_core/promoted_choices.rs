//! The certificate supplies the program. Cross-check the two literal byte
//! sequences against their original promoted globals and pointer metadata.
//! The Charon witness never supplies a replacement body or dispatch target.
use super::*;
use crate::{llbc as l, scalar_core};
use serde_json::json;

const INVALID: &str = "expected a bound promoted text choice and scalar consumer";
pub(super) const PREFIX: &[u8] = br#"{"aeneas_promoted_choices":"#;

fn selected<'a, T>(mut items: impl Iterator<Item = &'a T>) -> Result<&'a T> {
    match (items.next(), items.next()) {
        (Some(item), None) => Ok(item),
        _ => Err(INVALID.into()),
    }
}

// Check both paths of the typed Charon witness. Looking only for one
// Switch, a literal per arm and a call misses rewired selectors, call
// operands and constant-returning callees that happen to agree at this word.
#[derive(Clone, Copy, PartialEq, Eq)]
enum Origin<'a> {
    Flag,
    Text(&'a str),
    Word(u32),
    Returned,
}

fn branch(function: &c::Function, flag: bool) -> Option<(&str, u32)> {
    use Origin::*;
    let mut block = c::BlockId(0);
    let mut args = vec![Flag];
    let mut selected = false;
    let mut call = None;
    for _ in 0..function.blocks.len() {
        let body = function.blocks.get(block.0)?;
        if args.len() != body.parameters.len() {
            return None;
        }
        let mut values: BTreeMap<_, _> = body.parameters.iter().map(|p| p.0).zip(args).collect();
        for step in &body.instructions {
            let origin = match &step.operation {
                c::Operation::Copy(from) => *values.get(from)?,
                c::Operation::Literal(c::Value::Str(s)) if selected => Text(s),
                c::Operation::Literal(c::Value::UInt {
                    ty: c::UInt::U32,
                    value,
                }) => Word(u32::try_from(*value).ok()?),
                c::Operation::Call {
                    function: c::FunctionId(1),
                    arguments,
                } if selected && call.is_none() => {
                    let [s, x] = arguments.as_slice() else {
                        return None;
                    };
                    let (Text(t), Word(w)) = (*values.get(s)?, *values.get(x)?) else {
                        return None;
                    };
                    call = Some((t, w));
                    Returned
                }
                _ => return None,
            };
            if values.insert(step.result, origin).is_some() {
                return None;
            }
        }
        let edge = match &body.terminator {
            c::Terminator::Branch { condition, yes, no }
                if !selected && values.get(condition) == Some(&Flag) =>
            {
                selected = true;
                if flag { yes } else { no }
            }
            c::Terminator::Jump(edge) => edge,
            c::Terminator::Return(ret) if values.get(ret) == Some(&Returned) => return call,
            _ => return None,
        };
        args = edge
            .arguments
            .iter()
            .map(|id| values.get(id).copied())
            .collect::<Option<_>>()?;
        block = edge.target;
    }
    None
}

// The private projection must copy its second parameter on every call,
// including at values other than the literal used in this module.
fn projects_word(f: &c::Function) -> bool {
    let [block] = f.blocks.as_slice() else {
        return false;
    };
    let [(_, c::Type::Str), (arg, c::Type::UInt(c::UInt::U32))] = block.parameters.as_slice()
    else {
        return false;
    };
    let mut copies = BTreeSet::from([*arg]);
    for step in &block.instructions {
        let c::Operation::Copy(from) = step.operation else {
            return false;
        };
        if !copies.contains(&from) || !copies.insert(step.result) {
            return false;
        }
    }
    matches!(block.terminator, c::Terminator::Return(x) if copies.contains(&x))
}

fn check(source: &l::Source, caller: &Declaration, consumer: &Declaration) -> Result<()> {
    let (ns, name) = caller.name.split_once('.').ok_or(INVALID)?;
    let decl = |name: &str| {
        selected(source.translated.fun_decls.iter().flatten().filter(|f| {
            f.item_meta.is_local
                && !f.item_meta.is_extern
                && f.item_meta.name.first().and_then(l::PathPart::ident)
                    == Some(source.translated.crate_name.as_str())
                && f.src == "Normal"
                && qualified_rust_declaration(ns, source, f.def_id).as_deref() == Some(name)
        }))
    };
    let root = decl(&caller.name)?;
    let callee = decl(&consumer.name)?;
    let l::Body::Structured(body) =
        serde_json::from_value(root.body.clone()).map_err(|_| INVALID)?
    else {
        return Err(INVALID.into());
    };
    let call = selected(body.body.statements.iter().filter_map(|s| match &s.kind {
        l::StatementKind::Call(call) => Some(call),
        _ => None,
    }))?;
    if !root.item_meta.attr_info.public
        || callee.item_meta.attr_info.public
        || scalar_core::direct_call(call, false)? != callee.def_id
        || name.contains('.')
    {
        return Err(INVALID.into());
    }
    let witness =
        crate::llbc_unit::lower_unit(source, &[name.to_owned()], c::PointerWidth::Bits64)?;
    let [entry, project] = witness.functions.as_slice() else {
        return Err(INVALID.into());
    };
    let word = c::Type::UInt(c::UInt::U32);
    if entry.parameters != [c::Type::Bool]
        || entry.result != word
        || project.result != word
        || !projects_word(project)
    {
        return Err(INVALID.into());
    }
    let (yes, left) = branch(entry, true).ok_or(INVALID)?;
    let (no, right) = branch(entry, false).ok_or(INVALID)?;
    if left != right
        || caller.body
            != json!([
                "bind",
                "str",
                [
                    "branch",
                    ["param", 0],
                    ["ret", ["str_literal", yes.as_bytes()]],
                    ["ret", ["str_literal", no.as_bytes()]]
                ],
                ["call", consumer.name, [["local", 0], ["literal", left]]]
            ])
    {
        return Err(INVALID.into());
    }
    Ok(())
}

pub(super) fn lower(
    input: &[u8],
    roots: &[String],
    artifacts: Option<&SourceArtifacts>,
) -> Result<crate::compilation::Program> {
    let bytes = input
        .strip_prefix(PREFIX)
        .and_then(|s| s.strip_suffix(b"}"))
        .ok_or(INVALID)?;
    let doc = document(bytes)?;
    let [caller, consumer] = doc.functions.as_slice() else {
        return Err(INVALID.into());
    };
    let u32_ty = c::Type::UInt(c::UInt::U32);
    if !matches!(roots, [root] if root == &caller.name)
        || caller.name == consumer.name
        || !doc.records.is_empty()
        || !doc.enums.is_empty()
        || !doc.hosts.is_empty()
        || caller.result.core() != u32_ty
        || consumer.result.core() != u32_ty
        || !matches!(caller.parameters.as_slice(), [p] if p.core() == c::Type::Bool)
        || !matches!(consumer.parameters.as_slice(), [s,p] if s.core() == c::Type::Str && p.core() == u32_ty)
        || consumer.body != json!(["ret", ["param", 1]])
    {
        return Err(INVALID.into());
    }
    let source = source_provenance::bound_source(doc.source_target.as_ref(), artifacts)?;
    check(&source, caller, consumer)?;
    lower_scalar_document(doc, roots, Features::PromotedText)
}
