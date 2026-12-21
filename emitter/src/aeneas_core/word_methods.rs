//! Closed groups of wrapping methods, checked operations and the signed
//! remainder whose missing Rust guard must still be witnessed by Charon.
//! Each declaration reuses its own reader. The public order and private
//! call IDs belong to the whole functional document.
use super::*;

const BAD: &str = "expected ordered word methods and one guarded checked remainder";
const SOURCE: &str = "word method disagrees with its original Rust declaration";

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct Group {
    guarded_word_methods: Document<Declaration<Value, Value>>,
}

pub(super) fn profile(d: &Declaration) -> Features<'static> {
    if d.body.pointer("/2/0").and_then(Value::as_str) == Some("try_signed_rem") {
        Features::GuardedRemainder
    } else if d.body.pointer("/0").and_then(Value::as_str) == Some("ret") {
        Features::WordBits
    } else {
        Features::CheckedWords
    }
}

// Compare the two independently lowered bodies up to local copies,
// block parameters and jumps. These closed operations have at most one
// Option split per body. Require both paths and all original blocks.
// Operand numbers below are positions in the trace, not frontend IDs.
#[derive(PartialEq, Eq)]
enum Step {
    Literal(c::Value),
    Cast(usize, c::Type),
    Wrapping(c::Arithmetic, usize, usize),
    ShiftBits(c::WordOp, usize, usize),
    SignedBits(c::WordOp, usize, usize),
    CheckedU(c::Arithmetic, usize, usize),
    CheckedI(c::Arithmetic, usize, usize),
    Call(c::FunctionId, usize),
    Match(usize),
    Return(usize),
}

fn path(f: &c::Function, present: bool, seen: &mut BTreeSet<usize>) -> Option<Vec<Step>> {
    use c::{Numeric as N, Operation as O, Terminator as T};
    let mut trace = Vec::new();
    let mut block = 0;
    let mut arguments = (0..f.parameters.len()).collect::<Vec<_>>();
    let mut matched = false;
    let mut visited = BTreeSet::new();
    while visited.insert(block) {
        seen.insert(block);
        let body = f.blocks.get(block)?;
        if body.parameters.len() != arguments.len() {
            return None;
        }
        let mut values = body
            .parameters
            .iter()
            .map(|(id, _)| *id)
            .zip(arguments)
            .collect::<BTreeMap<_, _>>();
        for insn in &body.instructions {
            let get = |id| values.get(&id).copied();
            let step = match &insn.operation {
                O::Copy(value) => {
                    let source = get(*value)?;
                    if values.insert(insn.result, source).is_some() {
                        return None;
                    }
                    continue;
                }
                O::Literal(v) => Step::Literal(v.clone()),
                O::Numeric(N::Cast { target, value }) => Step::Cast(get(*value)?, *target),
                O::Binary {
                    ty: c::UInt::U32,
                    op,
                    left,
                    right,
                    overflow: c::Overflow::Wrapping,
                } => Step::Wrapping(*op, get(*left)?, get(*right)?),
                O::Word32 { op, left, right } => Step::ShiftBits(*op, get(*left)?, get(*right)?),
                O::Numeric(N::SignedWord { op, left, right }) => {
                    Step::SignedBits(*op, get(*left)?, get(*right)?)
                }
                O::CheckedU32 { op, left, right } => Step::CheckedU(*op, get(*left)?, get(*right)?),
                O::Numeric(N::TryI32 { op, left, right }) => {
                    Step::CheckedI(*op, get(*left)?, get(*right)?)
                }
                O::Call {
                    function,
                    arguments,
                } if arguments.len() == 1 => Step::Call(*function, get(arguments[0])?),
                _ => return None,
            };
            if values
                .insert(insn.result, f.parameters.len() + trace.len())
                .is_some()
            {
                return None;
            }
            trace.push(step);
        }
        let mut next = vec![];
        let edge = match &body.terminator {
            T::Return(ret) => {
                trace.push(Step::Return(*values.get(ret)?));
                return Some(trace);
            }
            T::Jump(edge) => edge,
            T::MatchOptionalRecord { option, some, none } if !matched => {
                matched = true;
                let payload = f.parameters.len() + trace.len();
                trace.push(Step::Match(*values.get(option)?));
                if present {
                    next.push(payload);
                    some
                } else {
                    none
                }
            }
            _ => return None,
        };
        for id in &edge.arguments {
            next.push(*values.get(id)?)
        }
        arguments = next;
        block = edge.target.0;
    }
    None
}

fn agrees(f: &c::Function, w: &c::Function) -> bool {
    let mut left = BTreeSet::new();
    let mut right = BTreeSet::new();
    f.parameters == w.parameters
        && f.result == w.result
        && [false, true].into_iter().all(|present| {
            path(f, present, &mut left)
                .is_some_and(|trace| Some(trace) == path(w, present, &mut right))
        })
        && left.len() == f.blocks.len()
        && right.len() == w.blocks.len()
}

pub(crate) fn lower(
    input: &[u8],
    roots: &[String],
    files: &SourceArtifacts,
) -> Result<crate::compilation::Program> {
    let Group {
        guarded_word_methods: doc,
    } = serde_json::from_slice(input).map_err(|_| BAD)?;
    if doc.version != 1
        || roots.is_empty()
        || doc.functions.len() > 256
        || doc
            .functions
            .iter()
            .take(roots.len())
            .map(|f| &f.name)
            .ne(roots)
        || !doc.hosts.is_empty()
        || !doc.records.is_empty()
        || !doc.enums.is_empty()
    {
        return Err(BAD.into());
    }
    let source = source_provenance::bound_source(doc.source_target.as_ref(), Some(files))?;
    let namespace = roots[0].split_once('.').ok_or(BAD)?.0;
    let prefix = format!("{namespace}.");
    let keys = roots
        .iter()
        .map(|x| {
            x.strip_prefix(&prefix)
                .filter(|k| !k.is_empty() && !k.contains('.'))
                .map(str::to_owned)
                .ok_or(BAD)
        })
        .collect::<std::result::Result<Vec<_>, _>>()?;
    if namespace.is_empty()
        || !files.lean_module.starts_with(&format!(
            "-- THIS FILE WAS AUTOMATICALLY GENERATED BY AENEAS\n-- [{}]\n",
            source.translated.crate_name
        ))
        || !files
            .lean_module
            .lines()
            .any(|line| line == format!("namespace {namespace}"))
    {
        return Err(SOURCE.into());
    }
    let functions = doc
        .functions
        .into_iter()
        .map(|f| {
            Ok(Declaration {
                name: f.name,
                parameters: f
                    .parameters
                    .iter()
                    .map(checked_words::ty)
                    .collect::<Result<_>>()?,
                result: checked_words::ty(&f.result)?,
                body: f.body,
            })
        })
        .collect::<Result<Vec<_>>>()?;
    let (public, private) = functions.split_at(roots.len());
    if !private.iter().all(checked_words::handler) {
        return Err(BAD.into());
    }
    let mut used = vec![];
    let mut wrap = false;
    let mut checked = false;
    let mut guard = None;
    for (i, f) in public.iter().enumerate() {
        match profile(f) {
            Features::GuardedRemainder => {
                let n = guarded_remainder::fallback(&f.body)?.ok_or(BAD)?;
                if guard.replace((i, n)).is_some() {
                    return Err(BAD.into());
                }
            }
            Features::WordBits => {
                let op = f.body.pointer("/1/0").and_then(Value::as_str).ok_or(BAD)?;
                if !op.starts_with("wrapping_") {
                    return Err(BAD.into());
                }
                word_bits::direct(f)?;
                wrap = true;
            }
            Features::CheckedWords => {
                checked_words::root(f, private, &mut used)?;
                checked = true;
            }
            _ => return Err(BAD.into()),
        };
    }
    // Keep the exact Charon identity of private Option handlers too.
    // A consistent rename of both a helper and its call sites is not a witness.
    let mut declarations = vec![];
    for (i, f) in functions.iter().enumerate() {
        let mut candidates = source.translated.fun_decls.iter().flatten().filter(|d| {
            d.item_meta.is_local
                && qualified_rust_declaration(namespace, &source, d.def_id).as_ref()
                    == Some(&f.name)
        });
        let d = candidates.next().ok_or(SOURCE)?;
        if candidates.next().is_some()
            || d.item_meta.is_extern
            || d.item_meta.attr_info.public != (i < public.len())
            || d.src != "Normal"
        {
            return Err(SOURCE.into());
        }
        declarations.push(d.def_id);
    }
    let (i, n) = guard.ok_or(BAD)?;
    if !wrap || !checked || private.iter().map(|f| &f.name).ne(&used) {
        return Err(BAD.into());
    }
    let witness = crate::llbc_unit::lower_with_declarations(
        &source,
        &keys,
        c::PointerWidth::Bits64,
        &declarations,
    )?;
    if !witness
        .functions
        .get(i)
        .is_some_and(|f| guarded_remainder::matches_operation(f, Some(n)))
    {
        return Err(SOURCE.into());
    }
    let program = lower_scalar_document(
        Document {
            version: doc.version,
            functions,
            records: vec![],
            enums: vec![],
            hosts: vec![],
            source_target: doc.source_target,
        },
        roots,
        Features::WordMethods,
    )?;
    if program.functions.len() != witness.functions.len()
        || program
            .functions
            .iter()
            .zip(&witness.functions)
            .any(|(f, w)| !agrees(f, w))
        || !program
            .functions
            .get(i)
            .is_some_and(|f| guarded_remainder::matches_operation(f, Some(n)))
    {
        return Err(SOURCE.into());
    }
    Ok(program)
}
