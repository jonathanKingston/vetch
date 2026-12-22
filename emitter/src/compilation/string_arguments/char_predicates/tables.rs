//! Authenticate the immutable operands of a two-level byte lookup. This
//! module never follows a pointer or grants permission for an unsafe call.
//! The caller must separately validate each use and the exact index formula.
use super::*;

pub(super) struct Tables {
    pub(super) trie: Vec<u8>,
    pub(super) leaf: Vec<u8>,
    pub(super) width: u32,
    pub(super) base: u32,
    pub(super) fallback: u32,
}

impl Tables {
    fn bounded(&self) -> Result<()> {
        // Rust evaluates the fallback before unwrap_or, even on a hit.
        // Either selected byte belongs to this same immutable array.
        let rows = u32::try_from(self.trie.len()).map_err(|_| BAD)?;
        let len = u32::try_from(self.leaf.len()).map_err(|_| BAD)?;
        check(self.width != 0 && self.fallback < rows)?;
        let high = u32::from(*self.trie.iter().max().ok_or(BAD)?);
        // Preserve the order of the source operations. In particular,
        // reducing the width before multiplying would hide overflow.
        let product = high.checked_mul(self.width).ok_or(BAD)?;
        let last = self
            .base
            .checked_add(product / 2)
            .and_then(|start| start.checked_add(self.width - 1))
            .ok_or(BAD)?;
        check(last < len)
    }
}

pub(super) fn validate(
    source: &l::Source,
    trie: &Value,
    leaf: &Value,
    width: &Value,
    base: &Value,
    fallback: &Value,
) -> Result<Tables> {
    let tables = Tables {
        trie: bytes(source, trie)?,
        leaf: bytes(source, leaf)?,
        width: word(source, width)?,
        base: word(source, base)?,
        fallback: word(source, fallback)?,
    };
    tables.bounded()?;
    Ok(tables)
}

fn literal(width: &str, n: u32) -> Value {
    let ty = json!({"Untagged":{"Scalar":{"Integer":{"Unsigned":width}}}});
    json!({"Untagged":{"kind":{"Integer":{"Unsigned":[width,n.to_string()]}},"ty":ty}})
}

fn number(v: &Value) -> Result<u32> {
    v["Untagged"]["kind"]["Integer"]["Unsigned"][1]
        .as_str()
        .and_then(|s| s.parse().ok())
        .ok_or_else(|| BAD.into())
}

fn local_path(t: &l::Translated, meta: &l::ItemMeta) -> Result<Value> {
    check(
        meta.has_errors == Some(false)
            && meta.name.len() >= 2
            && meta.name[0].ident() == Some(t.crate_name.as_str()),
    )?;
    let mut path = Vec::new();
    for part in &meta.name {
        let l::PathPart::Ident {
            ident: (name, index),
        } = part
        else {
            return Err(BAD.into());
        };
        check(!name.is_empty() && index == 0)?;
        path.push(json!({"Ident":[name,0]}));
    }
    Ok(Value::Array(path))
}

struct Init<'a> {
    locals: &'a [Value],
    steps: Vec<&'a Value>,
}

fn initializer<'a>(
    source: &'a l::Source,
    place: &Value,
    kind: Value,
    slots: usize,
    count: usize,
) -> Result<Init<'a>> {
    let t = &source.translated;
    let n = id(&place["kind"]["Global"]["id"])?;
    let g = t.global_decls.get(n).and_then(Option::as_ref).ok_or(BAD)?;
    check(
        g.def_id == n
            && g.global_kind == kind
            && t.global_decls
                .iter()
                .flatten()
                .filter(|d| d.def_id == n)
                .count()
                == 1
            && *place == json!({"kind":{"Global":evidence::reference(n,&[])},"ty":g.ty}),
    )?;
    let f = scalar_core::const_items::initializer(t, g).map_err(|_| BAD)?;
    check(
        nominals::closed_local(f)
            && std::ptr::eq(nominals::function(source, f.def_id).map_err(|_| BAD)?, f),
    )?;
    local_path(t, &f.item_meta)?;
    nominals::unit(source, &g.ptr_metadata["Untagged"]["ty"]).map_err(|_| BAD)?;
    for (layout, op) in [(&g.size, "SizeOf"), (&g.align, "AlignOf")] {
        let value = json!({"Untagged":{"kind":{(op):g.ty},"ty":evidence::usize_type()}});
        check(*layout == json!({"chosen":{"Untagged":{"Constant":value}},"guarantee":null}))?;
    }
    let b = &f.body["Structured"];
    let locals = b["locals"]["locals"].as_array().ok_or(BAD)?;
    check(
        f.body.as_object().is_some_and(|m| m.len() == 1)
            && b["bound_body_regions"] == 0
            && b["locals"]["arg_count"] == 0
            && locals.len() == slots
            && locals[0]["ty"] == g.ty
            && locals.iter().enumerate().all(|(i, p)| {
                p["index"] == i
                    && p["mutable"] == true
                    && p["borrowck_constraints"] == json!([])
                    && p.get("drop_flag_for") == Some(&Value::Null)
            }),
    )?;
    Ok(Init {
        locals,
        steps: bitmap::Seen::default().kinds(&b["body"], count)?,
    })
}

fn word(source: &l::Source, place: &Value) -> Result<u32> {
    let Init { locals, steps } = initializer(source, place, json!("NamedConst"), 1, 3)?;
    let value = &steps[1]["Assign"][1]["Use"][0]["Const"];
    let n = number(value)?;
    check(
        place["ty"] == evidence::usize_type()
            && steps
                == [
                    &json!({"StorageLive":0}),
                    &json!({"Assign":[slot(0,&locals[0]),{"Use":[{"Const":literal("Usize",n)},"Yes"]}]}),
                    &json!("Return"),
                ],
    )?;
    Ok(n)
}

/// Check the nominal single-field wrapper, not the spelling of its name.
/// Only the logical array length is visible, never alignment padding.
fn wrapper(t: &l::Translated, ty: &Value, array: &Value) -> Result<()> {
    let n = id(&ty["Untagged"]["Adt"]["id"])?;
    let d = t.type_decls.get(n).and_then(Option::as_ref).ok_or(BAD)?;
    let meta = &d.item_meta;
    check(
        *ty == evidence::nominal(n, array)
            && d.def_id == n
            && t.type_decls
                .iter()
                .flatten()
                .filter(|d| d.def_id == n)
                .count()
                == 1
            && meta.is_local
            && !meta.is_extern
            && meta.opacity == "Transparent"
            && meta.lang_item.is_none()
            && meta.diagnostic_item.is_null()
            && d.src == "Normal"
            && d.ptr_metadata == "None",
    )?;
    evidence::indexed(t, json!({"Type":n}), &local_path(t, meta)?).ok_or(BAD)?;
    let [param] = d.generics.get("types").ok_or(BAD)?.as_slice() else {
        return Err(BAD.into());
    };
    let mut params = nominals::binders(false);
    params["types"] = json!([{"index":0,"name":param["name"],"variance":"Covariant"}]);
    let [field] = d.kind["Struct"].as_array().ok_or(BAD)?.as_slice() else {
        return Err(BAD.into());
    };
    check(
        param["name"].is_string()
            && json!(d.generics) == params
            && d.kind.as_object().is_some_and(|m| m.len() == 1)
            && field["is_positional"] == true
            && field["name"] == "_0"
            && field["ty"] == evidence::variable(0),
    )?;
    let [target] = t.target_information.as_slice() else {
        return Err(BAD.into());
    };
    let [layout] = d.layout.as_array().ok_or(BAD)?.as_slice() else {
        return Err(BAD.into());
    };
    let value = &layout["value"];
    let align = id(&value["repr"]["align_modif"]["Align"])?;
    check(
        layout["key"] == target.key
            && align.is_power_of_two()
            && align <= 1 << 29
            && value["repr"]
                == json!({"repr_algo":"C","align_modif":{"Align":align},
                                   "transparent":false,"explicit_discr_type":null})
            && value["discriminator"].is_null()
            && value["union_chunks"].is_null()
            && value["variant_layouts"]
                .as_array()
                .is_some_and(|v| v.len() == 1)
            && value["variant_layouts"][0]["field_offsets"]
                == json!([{"chosen":null,
            "guarantee":{"AtOffset":{"Untagged":{"Constant":literal("Usize",0)}}}}]),
    )
}

fn pair<'a>(expr: &'a Value, tag: &str) -> Result<(&'a Value, &'a Value)> {
    check(expr.as_object().is_some_and(|m| m.len() == 1))?;
    let [a, b] = expr[tag].as_array().ok_or(BAD)?.as_slice() else {
        return Err(BAD.into());
    };
    Ok((a, b))
}

fn bytes(source: &l::Source, place: &Value) -> Result<Vec<u8>> {
    let kind = json!({"Static":{"is_mut":false,"is_safe":true,"is_thread_local":false}});
    let Init { locals, steps } = initializer(source, place, kind, 2, 6)?;
    let (dest, aggregate) = pair(steps[2], "Assign")?;
    let (shape, parts) = pair(aggregate, "Aggregate")?;
    let parts = parts.as_array().ok_or(BAD)?;
    // Never reserve a buffer using an untrusted extent from the array type.
    let len = u32::try_from(parts.len()).map_err(|_| BAD)?;
    let byte = json!({"Untagged":{"Scalar":{"Integer":{"Unsigned":"U8"}}}});
    let array = json!({"Untagged":{"Array":[byte,literal("Usize",len),null]}});
    wrapper(&source.translated, &place["ty"], &array)?;
    let adt = &place["ty"]["Untagged"]["Adt"];
    let data = slot(1, &locals[1]);
    check(
        *shape == array["Untagged"]
            && locals[1]["ty"] == array
            && *dest == data
            && steps[0] == &json!({"StorageLive":0})
            && steps[1] == &json!({"StorageLive":1})
            && steps[3]
                == &json!({"Assign":[slot(0,&locals[0]),{"Aggregate":[
            {"Adt":[adt,null,null]},[{"Move":data}]]}]})
            && steps[4] == &json!({"StorageDead":1})
            && steps[5] == &json!("Return"),
    )?;
    // Reuse each canonical typed operand instead of allocating a fresh
    // JSON tree for every byte in a potentially large static.
    let literals = (0..=u8::MAX)
        .map(|n| json!({"Const":literal("U8",u32::from(n))}))
        .collect::<Vec<_>>();
    parts
        .iter()
        .map(|op| {
            let n = u8::try_from(number(&op["Const"])?).map_err(|_| BAD)?;
            check(*op == literals[usize::from(n)])?;
            Ok(n)
        })
        .collect()
}

#[cfg(test)]
mod tests {
    use super::Tables;

    #[test]
    fn eager_fallback_and_last_byte() {
        // Odd widths distinguish k * width / 2 from k * (width / 2).
        let mut t = Tables {
            trie: vec![0, 3],
            leaf: vec![0; 8],
            width: 3,
            base: 1,
            fallback: 1,
        };
        assert!(t.bounded().is_ok());
        t.fallback = 2;
        assert!(t.bounded().is_err());
        t.fallback = 0;
        t.leaf.truncate(7);
        assert!(t.bounded().is_err());
        t.width = 0;
        assert!(t.bounded().is_err());
    }

    #[test]
    fn checked_before_narrowing() {
        let mut t = Tables {
            trie: vec![2],
            leaf: vec![0],
            width: 1,
            base: u32::MAX,
            fallback: 0,
        };
        assert!(t.bounded().is_err());
        t.trie[0] = 0;
        t.width = 2;
        assert!(t.bounded().is_err());
        t.trie[0] = 2;
        t.width = 1 << 31;
        assert!(t.bounded().is_err());
    }
}
