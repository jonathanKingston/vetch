//! A functional record result describes values, but does not identify a
//! writable JS borrow or order its effects. Require the original Charon
//! declaration as an independent witness before lowering a live write.
use super::*;
use crate::{compilation::Program, llbc as l};
use serde_json::json;

pub(crate) mod boolean_map;
pub(crate) mod dispatch;
mod flat;
pub(crate) mod indexed;
pub(crate) mod live_copy;
mod traversal;
pub(crate) use flat::Change;
mod pair;
pub(crate) mod projections;

const BODY: &str = "expected one nested word update or a sibling copy and replacement";
const ROOT: &str = "expected a unique mutable product in the selected extraction namespace";
const SCHEMA: &str = "functional product does not match the original Rust record";

#[derive(Debug, PartialEq)]
pub(crate) enum Update {
    Flat(Change),
    SignedReplacement,
    TextReplacement,
    Consume,
    Transfer(u32),
    CheckedWrites(u32, u32),
    BoolReload(usize),
    CheckedReload(usize, u32),
    Nested(Vec<usize>),
    CopyThenSet { from: usize, to: usize },
}

const WORD: c::Type = c::Type::UInt(c::UInt::U32);

// A pure unit result cannot justify ignoring a Rust destructor. Restrict
// this role to an owned record of plain words and standard strings. Check
// the actual drop and its two cleanup paths against the source below.
fn consumed(decl: &Declaration, records: &[Record]) -> bool {
    matches!(decl.parameters.as_slice(), [Scalar::Record { record: 0 }])
        && decl.result.core() == c::Type::Unit
        && decl.body == json!(["ret", ["unit"]])
        && matches!(records, [row] if row.fields.iter().any(|f| f.ty.core() == c::Type::String)
            && row.fields.iter().all(|f| matches!(f.ty.core(), WORD | c::Type::String)))
}

fn schedule(decl: &Declaration, records: &[Record]) -> Result<(c::RecordId, Update)> {
    let [Scalar::Record { record: root }, arg] = decl.parameters.as_slice() else {
        return Err(BODY.into());
    };
    let root = c::RecordId(*root);
    if decl.result.core() != c::Type::Record(root) {
        return Err(BODY.into());
    }
    if arg.core() == c::Type::Str {
        let [field] = records.get(root.0).ok_or(BODY)?.fields.as_slice() else {
            return Err(BODY.into());
        };
        if field.ty.core() != c::Type::String
            || decl.body
                != json!([
                    "bind",
                    "string",
                    ["string_from_str", ["param", 1]],
                    ["ret", ["record", root.0, [["local", 0]]]]
                ])
        {
            return Err("expected a single owned string replacement from borrowed text".into());
        }
        return Ok((root, Update::TextReplacement));
    }
    let ("ret", [mut_value]) = parts(&decl.body)? else {
        return Err(BODY.into());
    };
    if arg.core() == c::Type::I32 {
        let [field] = records.get(root.0).ok_or(BODY)?.fields.as_slice() else {
            return Err(BODY.into());
        };
        if field.ty.core() != c::Type::I32
            || *mut_value != json!(["record", root.0, [["param", 1]]])
        {
            return Err(BODY.into());
        }
        return Ok((root, Update::SignedReplacement));
    }
    if arg.core() != WORD {
        return Err(BODY.into());
    }
    let (mut value, mut id) = (mut_value, root.0);
    let mut path = vec![];
    let mut parent = json!(["param", 0]);
    loop {
        let ("record", [nominal, fields]) = parts(value)? else {
            return Err(BODY.into());
        };
        let layout = records.get(id).ok_or(BODY)?;
        let fields = fields.as_array().ok_or(BODY)?;
        if *nominal != id || fields.len() != layout.fields.len() || path.len() >= records.len() {
            return Err(BODY.into());
        }
        // Unchanged projections are structural evidence. Reading them again
        // from a live object would add observable getter calls.
        let mut changes = fields
            .iter()
            .enumerate()
            .filter(|(i, x)| **x != json!(["field", id, i, parent]));
        let (i, first) = changes.next().ok_or(BODY)?;
        if let Some((j, second)) = changes.next() {
            if !path.is_empty()
                || changes.next().is_some()
                || layout.fields[i].ty.core() != WORD
                || layout.fields[j].ty.core() != WORD
            {
                return Err(BODY.into());
            }
            for (to, copy, from, replace) in [(i, first, j, second), (j, second, i, first)] {
                if *replace == json!(["param", 1]) && *copy == json!(["field", id, from, parent]) {
                    return Ok((root, Update::CopyThenSet { from, to }));
                }
            }
            return Err(BODY.into());
        }
        path.push(i);
        match layout.fields[i].ty.core() {
            WORD if path.len() >= 2 && *first == json!(["param", 1]) => {
                return Ok((root, Update::Nested(path)));
            }
            c::Type::Record(child) => {
                parent = json!(["field", id, i, parent]);
                id = child.0;
                value = first;
            }
            _ => return Err(BODY.into()),
        }
    }
}

fn local_nominal<'a>(
    source: &'a l::Source,
    id: l::Id,
    ns: &str,
    name: &str,
    error: &str,
) -> Result<&'a l::TypeDeclaration> {
    let t = source
        .translated
        .type_decls
        .get(id)
        .and_then(Option::as_ref)
        .ok_or(error)?;
    let own = local_name(source, &t.item_meta).ok_or(error)?;
    if t.def_id != id
        || !t.item_meta.is_local
        || t.item_meta.is_extern
        || t.item_meta.opacity != "Transparent"
        || name != format!("{ns}.{own}")
        || source
            .translated
            .type_decls
            .iter()
            .flatten()
            .filter(|v| local_name(source, &v.item_meta) == Some(own))
            .count()
            != 1
    {
        return Err(error.into());
    }
    Ok(t)
}

fn public_root<'s, 'r>(
    source: &'s l::Source,
    root: &'r str,
    artifacts: Option<&SourceArtifacts>,
    error: &str,
) -> Result<(&'r str, &'s l::Declaration)> {
    use crate::scalar_core::dispatch_prefix::nominals;
    let (ns, name) = root.split_once('.').ok_or(error)?;
    let artifacts = artifacts.ok_or(error)?;
    let declarations = source.translated.fun_decls.iter().flatten();
    if declarations.clone().any(|d| d.item_meta.is_extern)
        || artifacts
            .lean_module
            .lines()
            .filter_map(|s| s.strip_prefix("namespace "))
            .ne([ns])
    {
        return Err(error.into());
    }
    let mut roots = declarations.filter(|d| local_name(source, &d.item_meta) == Some(name));
    let d = roots.next().ok_or(error)?;
    if roots.next().is_some()
        || !std::ptr::eq(nominals::function(source, d.def_id)?, d)
        || !nominals::closed_local(d)
        || !d.item_meta.attr_info.public
    {
        return Err(error.into());
    }
    Ok((ns, d))
}

fn local_name<'a>(source: &l::Source, meta: &'a l::ItemMeta) -> Option<&'a str> {
    let [
        l::PathPart::Ident { ident: (krate, a) },
        l::PathPart::Ident { ident: (name, b) },
    ] = meta.name.as_slice()
    else {
        return None;
    };
    (krate == &source.translated.crate_name && *a == 0 && *b == 0 && !name.is_empty())
        .then_some(name)
}

struct Layouts<'a> {
    source: &'a l::Source,
    namespace: &'a str,
    records: &'a [Record],
    flat: bool,
    consume: bool,
    linked: BTreeMap<usize, l::Id>,
    text: Option<&'a crate::scalar_core::owned_text::Intrinsics>,
}

impl Layouts<'_> {
    fn link(&mut self, id: usize, ty: &Value) -> Result<()> {
        let (rust, fields) =
            crate::scalar_core::dispatch_prefix::nominals::product(self.source, ty)?;
        if let Some(previous) = self.linked.get(&id) {
            return if *previous == rust.def_id {
                Ok(())
            } else {
                Err(SCHEMA.into())
            };
        }
        let layout = self.records.get(id).ok_or(SCHEMA)?;
        let name = local_name(self.source, &rust.item_meta).ok_or(SCHEMA)?;
        if layout.name != format!("{}.{name}", self.namespace)
            || rust.item_meta.opacity != "Transparent"
            || !rust.item_meta.attr_info.public
            || !std::ptr::eq(
                self.source
                    .translated
                    .type_decls
                    .get(rust.def_id)
                    .and_then(Option::as_ref)
                    .ok_or(SCHEMA)?,
                rust,
            )
            || self
                .source
                .translated
                .type_decls
                .iter()
                .flatten()
                .filter(|t| local_name(self.source, &t.item_meta) == Some(name))
                .count()
                != 1
            || layout.fields.len() != fields.len()
            || fields.is_empty()
        {
            return Err(SCHEMA.into());
        }
        self.linked.insert(id, rust.def_id);
        for (field, actual) in layout.fields.iter().zip(fields) {
            if actual["name"] != field.name
                || actual["is_positional"] != false
                || actual["attr_info"]["public"] != true
            {
                return Err(SCHEMA.into());
            }
            match field.ty.core() {
                c::Type::Bool
                    if self.flat && actual["ty"] == json!({"Untagged":{"Scalar":"Bool"}}) => {}
                WORD if actual["ty"]
                    == json!({"Untagged":{"Scalar":{"Integer":{"Unsigned":"U32"}}}}) => {}
                c::Type::I32
                    if fields.len() == 1
                        && actual["ty"]
                            == json!({"Untagged":{"Scalar":{"Integer":{"Signed":"I32"}}}}) => {}
                c::Type::String if fields.len() == 1 || self.consume => {
                    let ty: l::Untagged<l::Type> =
                        serde_json::from_value(actual["ty"].clone()).map_err(|_| SCHEMA)?;
                    if !self.text.as_ref().is_some_and(|m| m.is_string(ty.get())) {
                        return Err(SCHEMA.into());
                    }
                }
                c::Type::Record(child) => self.link(child.0, &actual["ty"])?,
                _ => return Err(SCHEMA.into()),
            }
        }
        Ok(())
    }
}

// Only this exchange admits signed fields with a bound Rust source.
fn store_document(input: &[u8]) -> Result<Document> {
    use signed_signature::SignedType;
    let raw: Document<Declaration<Scalar, SignedType>, Record<SignedType>> =
        serde_json::from_slice(input).map_err(|e| format!("Aeneas scalar JSON: {e}"))?;
    if raw.version != 1 {
        return Err("unsupported Aeneas scalar version".into());
    }
    Ok(Document {
        version: raw.version,
        functions: raw
            .functions
            .into_iter()
            .map(|f| Declaration {
                name: f.name,
                parameters: f.parameters.into_iter().map(SignedType::scalar).collect(),
                result: f.result,
                body: f.body,
            })
            .collect(),
        records: raw
            .records
            .into_iter()
            .map(|r| Record {
                name: r.name,
                fields: r
                    .fields
                    .into_iter()
                    .map(|f| Field {
                        name: f.name,
                        ty: f.ty.scalar(),
                    })
                    .collect(),
            })
            .collect(),
        enums: raw.enums,
        hosts: raw.hosts,
        source_target: raw.source_target,
    })
}

pub(super) fn is_field_copy(decl: &Declaration, records: &[Record]) -> bool {
    matches!(
        flat::schedule(decl, records),
        Ok((c::RecordId(0), Update::Flat(Change::Copy { .. })))
    )
}

pub(crate) type CheckedUpdates = (Program, Vec<c::HostCapability>, c::ExternalAbi);

pub(crate) fn lower(
    input: &[u8],
    roots: &[String],
    artifacts: Option<&SourceArtifacts>,
    text: bool,
    paired: bool,
) -> Result<CheckedUpdates> {
    let doc = if paired {
        if text {
            return Err("state pairs require a scalar boundary".into());
        }
        pair::read(input)?
    } else {
        store_document(input)?
    };
    if roots.is_empty()
        || roots.len() > 256
        || doc.records.len() > 256
        || !doc.enums.is_empty()
        || !doc.hosts.is_empty()
        || doc.functions.iter().map(|d| &d.name).ne(roots)
    {
        return Err(ROOT.into());
    }
    let source = source_provenance::bound_source(doc.source_target.as_ref(), artifacts)?;
    bound_updates(doc, roots, &source, text, paired)
}

pub(super) fn bound_updates(
    doc: Document,
    roots: &[String],
    source: &l::Source,
    text: bool,
    paired: bool,
) -> Result<CheckedUpdates> {
    if source
        .translated
        .fun_decls
        .iter()
        .flatten()
        .any(|d| d.item_meta.is_extern)
    {
        return Err("standalone updates require an unhosted source".into());
    }
    let consume = text && !paired && doc.functions.iter().all(|d| consumed(d, &doc.records));
    let string_args = |d: &Declaration| {
        consume || matches!(d.parameters.as_slice(), [_,arg] if arg.core()==c::Type::Str)
    };
    if doc.functions.iter().any(|d| string_args(d) != text) {
        return Err("expected one scalar-boundary export per mutable product root".into());
    }
    let (namespace, _) = roots[0]
        .split_once('.')
        .filter(|(n, _)| !n.is_empty())
        .ok_or(ROOT)?;
    let text_context = if text {
        Some(crate::scalar_core::RecordContext {
            owned_text: crate::scalar_core::owned_text::Intrinsics::identify(source)?,
            ..Default::default()
        })
    } else {
        None
    };
    let flat = !paired
        && !text
        && !doc.records.is_empty()
        && doc.records.iter().all(|r| {
            r.fields
                .iter()
                .all(|field| matches!(field.ty.core(), WORD | c::Type::Bool))
        });
    let mut schemas = Layouts {
        flat: flat || paired,
        consume,
        source,
        namespace,
        records: &doc.records,
        linked: BTreeMap::new(),
        text: text_context.as_ref().map(|ctx| &ctx.owned_text),
    };
    let mut selected = vec![];
    for decl in &doc.functions {
        let (ns, name) = decl.name.split_once('.').ok_or(ROOT)?;
        if namespace != ns || name.contains('.') {
            return Err(ROOT.into());
        }
        let mut matches = source
            .translated
            .fun_decls
            .iter()
            .flatten()
            .filter(|d| local_name(source, &d.item_meta) == Some(name));
        let d = matches.next().ok_or(ROOT)?;
        if matches.next().is_some()
            || !std::ptr::eq(
                source
                    .translated
                    .fun_decls
                    .get(d.def_id)
                    .and_then(Option::as_ref)
                    .ok_or(ROOT)?,
                d,
            )
        {
            return Err(ROOT.into());
        }
        if (flat || paired)
            && matches!(decl.parameters.as_slice(),[arg] if arg.core()==WORD)
            && decl.result.core() == WORD
        {
            selected.push((d, None));
            continue;
        }
        let (root, update) = if consume {
            (c::RecordId(0), Update::Consume)
        } else if flat {
            flat::schedule(decl, &doc.records)?
        } else if paired {
            pair::schedule(decl, &doc.records)?
        } else {
            schedule(decl, &doc.records)?
        };
        let param = &d.body["Structured"]["locals"]["locals"][1]["ty"];
        let arg = match &update {
            Update::Flat(Change::OwnedReload) | Update::Consume => param,
            _ => &param["Untagged"]["Ref"][1],
        };
        schemas.link(root.0, arg)?;
        selected.push((d, Some((root, update))));
    }
    if schemas.linked.len() + usize::from(paired) != doc.records.len() {
        return Err(SCHEMA.into());
    }
    // Keep signed layouts out of the word paths, including unchanged
    // sibling records which are not inspected by the functional schedule.
    if doc
        .records
        .iter()
        .any(|r| r.fields.iter().any(|f| f.ty.core() == c::Type::I32))
        && selected
            .iter()
            .any(|(_, entry)| !matches!(entry, Some((_, Update::SignedReplacement))))
    {
        return Err(BODY.into());
    }
    // Only an authenticated wrapping field update can opt a record document
    // into word expressions. An independent scalar sibling stays checked.
    let wrapping = |entry: &Option<(c::RecordId, Update)>| {
        matches!(entry, Some((_, Update::Flat(Change::WrappingAdd { .. }))))
    };
    let features = if selected.iter().any(|(_, entry)| wrapping(entry)) {
        if doc.records.len() != 1
            || selected.iter().zip(&doc.functions).any(|((_, entry), f)| {
                !(wrapping(entry) || entry.is_none() && offset::companion(f))
            })
        {
            return Err(BODY.into());
        }
        Features::WordBits
    } else {
        Features::BoundScalar
    };
    let pure = lower_scalar_document(doc, roots, features)?;
    let mut records = pure.records;
    let checked = c::CompilationUnit::validate_with_records(
        pure.functions,
        roots
            .iter()
            .enumerate()
            .map(|(i, name)| c::Export {
                name: name.clone(),
                function: c::FunctionId(i),
            })
            .collect(),
        if text {
            c::Boundary::CheckedRustStrings
        } else {
            c::Boundary::CheckedRustScalars
        },
        c::PointerWidth::Bits64,
        records.clone(),
    )
    .map_err(|e| format!("functional record update: {e}"))?;
    // The validated product is structural evidence. Only its receiver
    // layout can be observed by the JS ABI.
    if paired {
        records.truncate(1);
    }
    let mut functions = vec![];
    let mut capabilities = vec![];
    let mut abi = c::ExternalAbi {
        roots: vec![],
        capabilities: vec![],
    };
    for ((decl, entry), functional) in selected.into_iter().zip(checked.functions()) {
        let Some((root, update)) = entry else {
            flat::offset(source, decl, functional.ir())?;
            functions.push(functional.ir().clone());
            continue;
        };
        let function = c::FunctionId(functions.len());
        abi.roots.push(function);
        let mut effects = crate::external_core::Effects {
            function,
            capabilities: &mut capabilities,
            abi: &mut abi,
        };
        functions.push(crate::llbc_unit::witness_record_update(
            source,
            decl,
            root,
            &records,
            update,
            text_context.as_ref(),
            &mut effects,
        )?);
    }
    Ok((
        Program {
            functions,
            records,
            enums: vec![],
        },
        capabilities,
        abi,
    ))
}

#[cfg(test)]
mod tests {
    use super::*;

    fn parsed(body: Value) -> Result<Update> {
        let records: Vec<Record> = serde_json::from_value(json!([
            {"name":"View","fields":[{"name":"child","ty":{"record":1}},{"name":"tag","ty":"u32"}]},
            {"name":"Point","fields":[{"name":"x","ty":"u32"},{"name":"y","ty":"u32"}]}
        ]))
        .unwrap();
        let ty = json!({"record":body[1]});
        let decl = serde_json::from_value(
            json!({"name":"selected","parameters":[ty,"u32"],"result":ty,"body":["ret",body]}),
        )
        .unwrap();
        schedule(&decl, &records).map(|(_, op)| op)
    }

    #[test]
    fn text_copy_is_sequenced_before_replacing_the_field() {
        let records: Vec<Record> = serde_json::from_value(json!([
            {"name":"N.R","fields":[{"name":"label","ty":"string"}]}
        ]))
        .unwrap();
        let mut decl: Declaration=serde_json::from_value(json!({
            "name":"N.store","parameters":[{"record":0},"str"],"result":{"record":0},
            "body":["bind","string",["string_from_str",["param",1]],["ret",["record",0,[["local",0]]]]]
        })).unwrap();
        assert_eq!(
            schedule(&decl, &records).unwrap().1,
            Update::TextReplacement
        );
        for altered in [
            json!(["ret", ["record", 0, [["param", 1]]]]),
            json!([
                "bind",
                "string",
                ["string_from_str", ["param", 0]],
                ["ret", ["record", 0, [["local", 0]]]]
            ]),
            json!([
                "bind",
                "string",
                ["string_from_str", ["param", 1]],
                ["ret", ["record", 0, [["local", 1]]]]
            ]),
            json!([
                "bind",
                "string",
                ["string_from_str", ["param", 1]],
                ["ret", ["param", 0]]
            ]),
        ] {
            decl.body = altered;
            assert!(schedule(&decl, &records).is_err());
        }
    }

    #[test]
    fn signed_store_requires_the_exact_input_and_field_type() {
        let mut raw = json!({"version":1,
            "records":[{"name":"N.R","fields":[{"name":"x","ty":"i32"}]}],
            "functions":[{"name":"N.store","parameters":[{"record":0},"i32"],"result":{"record":0},
                "body":["ret",["record",0,[["param",1]]]]}]});
        let check = |raw: &Value| {
            let data = serde_json::to_vec(raw).unwrap();
            let d = store_document(&data)?;
            schedule(&d.functions[0], &d.records).map(|(_, op)| op)
        };
        assert!(document(&serde_json::to_vec(&raw).unwrap()).is_err());
        assert_eq!(check(&raw).unwrap(), Update::SignedReplacement);
        for other in [json!("u32"), json!("bool"), json!({"vector":"i32"})] {
            let mut wrong = raw.clone();
            wrong["functions"][0]["parameters"][1] = other.clone();
            assert!(check(&wrong).is_err());
            let mut wrong = raw.clone();
            wrong["records"][0]["fields"][0]["ty"] = other;
            assert!(check(&wrong).is_err());
        }
        raw["functions"][0]["body"][1][2][0] = json!(["field", 0, 0, ["param", 0]]);
        assert!(check(&raw).is_err());
    }

    #[test]
    fn unchanged_siblings_are_projections_of_the_original_parent() {
        let path = json!(["field", 0, 0, ["param", 0]]);
        let updated = json!([
            "record",
            0,
            [
                ["record", 1, [["param", 1], ["field", 1, 1, path]]],
                ["field", 0, 1, ["param", 0]]
            ]
        ]);
        assert_eq!(parsed(updated.clone()).unwrap(), Update::Nested(vec![0, 0]));
        let mut wrong = updated.clone();
        wrong[2][0][2][1][3][2] = json!(1);
        assert!(parsed(wrong).is_err());
        let mut extra = updated;
        extra[2][1] = json!(["param", 1]);
        assert!(parsed(extra).is_err());
    }

    #[test]
    fn old_sibling_must_be_the_one_being_replaced() {
        let old = json!(["field", 1, 1, ["param", 0]]);
        let replace = json!(["param", 1]);
        assert_eq!(
            parsed(json!(["record", 1, [old, replace]])).unwrap(),
            Update::CopyThenSet { from: 1, to: 0 }
        );
        assert!(parsed(json!(["record", 1, [replace, old]])).is_err());
        assert!(parsed(json!(["record", 1, [replace, replace]])).is_err());
        assert!(
            parsed(json!([
                "record",
                1,
                [["field", 1, 0, ["param", 0]], replace]
            ]))
            .is_err()
        );
    }
}
