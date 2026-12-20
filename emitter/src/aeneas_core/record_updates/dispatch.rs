//! A private returned record is a value, not a writable place. Recover a
//! partial map from codes to single-field assignments and require the same
//! map, original calls and no-write default from the Charon loan witness.
use super::*;
use crate::scalar_core::dispatch_prefix::{
    direct_arms, nominals,
    writes::{self, Input},
};
use std::collections::BTreeSet;

const SOURCE: &str = "scalar dispatch requires the original local receiver and event";
const FLOW: &str = "expected a closed functional dispatch with one word write per tag";
const MISMATCH: &str = "functional dispatch disagrees with the original Rust write";

type Function = Declaration<Value, Value>;
#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct Envelope {
    private_aeneas_result: Document<Function>,
}

fn field(
    source: &l::Source,
    id: l::Id,
    layout: &Record,
    ns: &str,
    public: bool,
) -> Result<c::RecordField> {
    let t = local_nominal(source, id, ns, &layout.name, SOURCE)?;
    let [word] = layout.fields.as_slice() else {
        return Err(SOURCE.into());
    };
    let [rust] = nominals::plain_fields(source, id)? else {
        return Err(SOURCE.into());
    };
    if word.ty.core() != WORD
        || word.name.is_empty()
        || rust["name"] != word.name
        || rust["ty"] != json!({"Untagged":{"Scalar":{"Integer":{"Unsigned":"U32"}}}})
        || rust["is_positional"] != false
        || public && (!t.item_meta.attr_info.public || rust["attr_info"]["public"] != true)
    {
        return Err(SOURCE.into());
    }
    Ok(c::RecordField {
        name: word.name.clone(),
        ty: WORD,
    })
}

// The conversion must return the constructor associated with the tested
// integer, with no remapping and no effects in the residual arm.
fn conversion(f: &Function, ty: &Enumeration) -> Result<()> {
    if f.name != format!("{}.Insts.CoreConvertTryFromU32Tuple.try_from", ty.name)
        || f.parameters != [json!("u32")]
        || f.result != json!({"enum_result":0})
    {
        return Err(FLOW.into());
    }
    let mut tree = &f.body;
    for tag in &ty.discriminants {
        let ("branch", [test, yes, no]) = parts(tree)? else {
            return Err(FLOW.into());
        };
        if *test != json!(["equal", ["param", 0], ["literal", tag]])
            || *yes != json!(["ret", ["enum_result_ok", 0, ["enum_literal", 0, tag]]])
        {
            return Err(FLOW.into());
        }
        tree = no;
    }
    if *tree != json!(["ret", ["enum_result_err", 0]]) {
        return Err(FLOW.into());
    }
    Ok(())
}

fn arms<'a>(
    root: &'a Function,
    constructor: &Function,
    convert: &Function,
    tags: &[u32],
) -> Result<Vec<(u32, &'a Value)>> {
    let ("bind", [event, make, next]) = parts(&root.body)? else {
        return Err(FLOW.into());
    };
    let ("bind", [result, decode, next]) = parts(next)? else {
        return Err(FLOW.into());
    };
    let ("match_enum_result", [id, choices, value, ok, miss]) = parts(next)? else {
        return Err(FLOW.into());
    };
    let ("match_enum", [which, choice, branches]) = parts(ok)? else {
        return Err(FLOW.into());
    };
    if root.parameters != [json!({"record":0}), json!("u32"), json!("u32")]
        || root.result != json!({"record":0})
        || *event != json!({"record":1})
        || constructor.result != *event
        || constructor.parameters != [json!("u32")]
        || constructor.body != json!(["ret", ["record", 1, [["param", 0]]]])
        || *make != json!(["call", constructor.name, [["param", 2]]])
        || *result != convert.result
        || *decode != json!(["call", convert.name, [["param", 1]]])
        || *id != 0
        || *choices != json!(tags)
        || *value != json!(["local", 1])
        || *which != 0
        || *choice != json!(["local", 2])
        || *miss != json!(["ret", ["param", 0]])
    {
        return Err(FLOW.into());
    }
    let branches = enum_match_arms(branches)?;
    if branches.iter().map(|(tag, _)| tag).ne(tags) {
        return Err(FLOW.into());
    }
    Ok(branches)
}

fn inline(body: &Value) -> Result<Input> {
    let ("ret", [record]) = parts(body)? else {
        return Err(FLOW.into());
    };
    let ("record", [id, fields]) = parts(record)? else {
        return Err(FLOW.into());
    };
    let Some([arg]) = fields.as_array().map(Vec::as_slice) else {
        return Err(FLOW.into());
    };
    if *id != 0 {
        return Err(FLOW.into());
    }
    if *arg == json!(["field", 1, 0, ["local", 0]]) {
        return Ok(Input::Handle);
    }
    let ("literal", [n]) = parts(arg)? else {
        return Err(FLOW.into());
    };
    Ok(Input::Literal(
        u32::try_from(n.as_u64().ok_or(FLOW)?).map_err(|_| FLOW)?,
    ))
}

fn actions(
    source: &l::Source,
    ns: &str,
    dispatch: &direct_arms::Dispatch,
    branches: Vec<(u32, &Value)>,
    helpers: &[Function],
) -> Result<BTreeMap<u32, Input>> {
    let mut used = BTreeSet::new();
    let mut result = BTreeMap::new();
    for (tag, body) in branches {
        let input = if let Some(site) = dispatch.direct.get(&tag) {
            let helper = nominals::function(source, site.declaration)?;
            let key = format!(
                "{ns}.{}",
                local_name(source, &helper.item_meta).ok_or(SOURCE)?
            );
            if *body != json!(["call", key, [["param", 0], ["local", 0]]]) {
                return Err(MISMATCH.into());
            }
            let f = helpers.iter().find(|f| f.name == key).ok_or(FLOW)?;
            if f.parameters != [json!({"record":0}), json!({"record":1})]
                || f.result != json!({"record":0})
                || f.body != json!(["ret", ["record", 0, [["field", 1, 0, ["param", 1]]]]])
            {
                return Err(FLOW.into());
            }
            used.insert(key);
            Input::Handle
        } else {
            inline(body)?
        };
        if result.insert(tag, input).is_some() {
            return Err(FLOW.into());
        }
    }
    if used.len() != helpers.len() {
        return Err(FLOW.into());
    }
    Ok(result)
}

pub(crate) fn lower(
    input: &[u8],
    root: &str,
    artifacts: Option<&SourceArtifacts>,
) -> Result<CheckedUpdates> {
    let doc = serde_json::from_slice::<Envelope>(input)
        .map_err(|e| format!("Aeneas scalar dispatch: {e}"))?
        .private_aeneas_result;
    let [caller, constructor, convert, helpers @ ..] = doc.functions.as_slice() else {
        return Err(FLOW.into());
    };
    let [receiver, event] = doc.records.as_slice() else {
        return Err(SOURCE.into());
    };
    let [choice] = doc.enums.as_slice() else {
        return Err(FLOW.into());
    };
    if doc.version != 1
        || !doc.hosts.is_empty()
        || caller.name != root
        || doc.functions.len() > 256
        || doc
            .functions
            .iter()
            .map(|f| &f.name)
            .collect::<BTreeSet<_>>()
            .len()
            != doc.functions.len()
        || !(1..=256).contains(&choice.discriminants.len())
    {
        return Err(FLOW.into());
    }
    let source = source_provenance::bound_source(doc.source_target.as_ref(), artifacts)?;
    let (ns, d) = public_root(&source, root, artifacts, SOURCE)?;
    let ctx = crate::llbc_unit::source_records(&source, c::PointerWidth::Bits64, &[], false)?;
    let (mut writes, dispatch) = writes::check_with_dispatch(&source, d, &ctx)?;
    let p = &dispatch.prefix;
    let field0 = field(&source, p.record, receiver, ns, true)?;
    field(&source, p.event_nominal, event, ns, false)?;
    let action = local_nominal(&source, p.action_nominal, ns, &choice.name, SOURCE)?;
    let variants = action.kind["Enum"].as_array().ok_or(SOURCE)?;
    if variants.len() != choice.discriminants.len()
        || variants
            .iter()
            .zip(&choice.discriminants)
            .enumerate()
            .any(|(i, (v, tag))| {
                v["id"] != i || v["discriminant"] != json!({"Unsigned":["U32",tag.to_string()]})
            })
        || source_provenance::qualified_rust_declaration(ns, &source, p.constructor).as_ref()
            != Some(&constructor.name)
    {
        return Err(SOURCE.into());
    }
    conversion(convert, choice)?;
    let branches = arms(caller, constructor, convert, &choice.discriminants)?;
    let mut inputs = actions(&source, ns, &dispatch, branches, helpers)?;
    // Keep the witnessed Rust dispatch order. The functional branch must
    // select exactly the value allowed by the corresponding original loan.
    for (tag, field, expected) in &mut writes.arms {
        let actual = inputs.remove(tag).ok_or(MISMATCH)?;
        if *field != 0 || actual != *expected {
            return Err(MISMATCH.into());
        }
        *expected = actual;
    }
    if !inputs.is_empty() {
        return Err(MISMATCH.into());
    }
    let id = c::FunctionId(0);
    let mut abi = c::ExternalAbi {
        roots: vec![id],
        capabilities: vec![],
    };
    let mut capabilities = vec![];
    let mut effects = crate::external_core::Effects {
        function: id,
        capabilities: &mut capabilities,
        abi: &mut abi,
    };
    let function = crate::llbc_unit::lower_scalar_dispatch(&writes, c::RecordId(0), &mut effects);
    Ok((
        Program {
            functions: vec![function],
            records: vec![c::RecordLayout {
                fields: vec![field0],
            }],
            enums: vec![],
        },
        capabilities,
        abi,
    ))
}
