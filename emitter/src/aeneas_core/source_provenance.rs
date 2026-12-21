//! Operational source/target binding only. Hashes are not extraction preservation
//! and the reported Lean width does not discharge a kernel numBits hypothesis.
use super::{Document, Primitive, Scalar};
use crate::llbc;
use crate::sha256_hex;
use core_ir::PointerWidth;
use serde::Deserialize;
use serde_json::Value;

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
pub(crate) struct SourceArtifacts {
    pub(crate) module_name: String,
    pub(crate) llbc: String,
    pub(crate) lean_module: String,
}

#[derive(Deserialize, Clone)]
#[serde(deny_unknown_fields)]
pub(super) struct SourceTarget {
    version: u32,
    pub(super) module_name: String,
    target_key: String,
    pointer_bytes: u8,
    lean_pointer_bits: u8,
    llbc_sha256: String,
    llbc_bytes: u64,
    lean_sha256: String,
    lean_bytes: u64,
}

fn pointer_type(ty: Scalar) -> bool {
    matches!(ty, Scalar::Named(Primitive::Usize | Primitive::ByteSlice))
}
fn pointer_body(body: &Value) -> bool {
    let Some(values) = body.as_array() else {
        return false;
    };
    match values.first().and_then(Value::as_str) {
        Some("byte_slice_len" | "byte_slice_get" | "word_array_get") => return true,
        Some("cast" | "bind") if values.get(1).and_then(Value::as_str) == Some("usize") => {
            return true;
        }
        Some("loop")
            if values.get(1).and_then(Value::as_str) == Some("usize")
                || values
                    .get(2)
                    .and_then(Value::as_array)
                    .is_some_and(|types| types.iter().any(|ty| ty.as_str() == Some("usize"))) =>
        {
            return true;
        }
        _ => {}
    }
    values.iter().any(pointer_body)
}
fn module_name(name: &str) -> bool {
    !name.is_empty()
        && name.split('.').all(|part| {
            let mut chars = part.chars();
            chars
                .next()
                .is_some_and(|c| c == '_' || c.is_ascii_alphabetic())
                && chars.all(|c| c == '_' || c.is_ascii_alphanumeric())
        })
}
fn binding(bytes: &[u8], expected_bytes: u64, expected_sha: &str) -> bool {
    u64::try_from(bytes.len()).ok() == Some(expected_bytes)
        && expected_sha.len() == 64
        && expected_sha
            .bytes()
            .all(|c| c.is_ascii_digit() || (b'a'..=b'f').contains(&c))
        && sha256_hex(bytes) == expected_sha
}

pub(crate) fn source_profile(
    input: &[u8],
    artifacts: Option<&SourceArtifacts>,
) -> Result<PointerWidth, String> {
    let doc: Document =
        serde_json::from_slice(input).map_err(|e| format!("Aeneas scalar JSON: {e}"))?;
    if doc.version != 1 {
        return Err("unsupported Aeneas scalar version".into());
    }
    let uses_pointer = doc.functions.iter().any(|function| {
        function.parameters.iter().copied().any(pointer_type)
            || pointer_type(function.result)
            || pointer_body(&function.body)
    }) || doc
        .records
        .iter()
        .any(|record| record.fields.iter().any(|field| pointer_type(field.ty)));
    let raw: Value =
        serde_json::from_slice(input).map_err(|e| format!("Aeneas scalar JSON: {e}"))?;
    if raw.get("source_target").is_some() && doc.source_target.is_none() {
        return Err("malformed Aeneas source_target".into());
    }
    if !uses_pointer && doc.hosts.is_empty() {
        if doc.source_target.is_some() || artifacts.is_some() {
            return Err("unused Aeneas source_target/source_artifacts".into());
        }
        // Historical fixed-width units do not depend on this profile.
        return Ok(PointerWidth::Bits64);
    }
    bound_source(doc.source_target.as_ref(), artifacts)?;
    Ok(PointerWidth::Bits64)
}

// Effect-sensitive entry points require the same source binding even
// when the erased functional expression has no explicit usize operand.
pub(super) fn bound_source(
    target: Option<&SourceTarget>,
    artifacts: Option<&SourceArtifacts>,
) -> Result<llbc::Source, String> {
    bound_width(target, artifacts, PointerWidth::Bits64)
}

pub(super) fn bound_width(
    target: Option<&SourceTarget>,
    artifacts: Option<&SourceArtifacts>,
    width: PointerWidth,
) -> Result<llbc::Source, String> {
    let target = target.ok_or("pointer-aware Aeneas requires source_target")?;
    let artifacts = artifacts.ok_or("pointer-aware Aeneas requires source_artifacts")?;
    let expected = match width {
        PointerWidth::Bits32 => 4,
        PointerWidth::Bits64 => 8,
    };
    if target.version != 1 || target.pointer_bytes != expected || target.lean_pointer_bits != 64 {
        if width == PointerWidth::Bits32 {
            return Err("bounded byte slices require a 32-bit source and 64-bit Lean".into());
        }
        return Err(
            "Aeneas pointer admission requires explicit matching 64-bit source and Lean widths"
                .into(),
        );
    }
    if !module_name(&target.module_name) || target.module_name != artifacts.module_name {
        return Err("Aeneas source module identity mismatch".into());
    }
    if !binding(
        artifacts.llbc.as_bytes(),
        target.llbc_bytes,
        &target.llbc_sha256,
    ) || !binding(
        artifacts.lean_module.as_bytes(),
        target.lean_bytes,
        &target.lean_sha256,
    ) {
        return Err("Aeneas source artifact byte binding mismatch".into());
    }
    let source_json: Value = serde_json::from_str(&artifacts.llbc)
        .map_err(|e| format!("Aeneas source artifact LLBC: {e}"))?;
    if source_json.get("has_errors").and_then(Value::as_bool) != Some(false) {
        return Err("unexpected Aeneas source artifact Charon format".into());
    }
    let source: llbc::Source = serde_json::from_value(source_json)
        .map_err(|e| format!("Aeneas source artifact LLBC: {e}"))?;
    if source.charon_version != "0.1.343"
        || source.has_errors
        || source.translated.preset != "Aeneas"
    {
        return Err("unexpected Aeneas source artifact Charon format".into());
    }
    if source.translated.pointer_width()? != width
        || source.translated.target_information[0].key != target.target_key
    {
        return Err("Aeneas source target identity/width mismatch".into());
    }
    Ok(source)
}

// Aeneas replaces the source crate name with the selected Lean namespace.
// Paths from dependency crates retain their own crate segment.
pub(crate) fn qualified_rust_path(
    namespace: &str,
    source_crate: &str,
    rust: &[crate::llbc::PathPart],
) -> Option<String> {
    let first = rust.first()?.ident()?;
    let skip = usize::from(first == source_crate);
    let parts = rust
        .iter()
        .skip(skip)
        .map(crate::llbc::PathPart::ident)
        .collect::<Option<Vec<_>>>()?;
    (!source_crate.is_empty() && !parts.is_empty())
        .then(|| format!("{namespace}.{}", parts.join(".")))
}

/// Inherent method names in Lean retain the checked Rust receiver path.
pub(crate) fn qualified_rust_declaration(
    namespace: &str,
    source: &llbc::Source,
    id: llbc::Id,
) -> Option<String> {
    let decl = source.translated.fun_decls.get(id)?.as_ref()?;
    if decl.def_id != id {
        return None;
    }
    let path = &decl.item_meta.name;
    let crate_name = &source.translated.crate_name;
    if !decl
        .src
        .as_object()
        .is_some_and(|src| src.contains_key("InherentImpl"))
    {
        return qualified_rust_path(namespace, crate_name, path);
    }
    let receiver_id = usize::try_from(
        decl.src
            .pointer("/InherentImpl/self_ty/Untagged/Adt/id")?
            .as_u64()?,
    )
    .ok()?;
    let receiver = source.translated.type_decls.get(receiver_id)?.as_ref()?;
    let [module @ .., llbc::PathPart::Other(_), method] = path.as_slice() else {
        return None;
    };
    let [receiver_module @ .., _] = receiver.item_meta.name.as_slice() else {
        return None;
    };
    if receiver.def_id != receiver_id
        || !module
            .iter()
            .map(llbc::PathPart::ident)
            .eq(receiver_module.iter().map(llbc::PathPart::ident))
        || module.iter().any(|part| part.ident().is_none())
    {
        return None;
    }
    let receiver = qualified_rust_path(namespace, crate_name, &receiver.item_meta.name)?;
    Some(format!("{receiver}.{}", method.ident()?))
}

#[cfg(test)]
mod tests {
    use super::*;
    use serde_json::json;

    fn fixture(pointer_bytes: u8) -> (Value, SourceArtifacts) {
        // Synthetic schema fixture, not an extracted Rust/source-proof claim.
        let llbc = json!({"charon_version":"0.1.343","has_errors":false,"translated":{
            "preset":"Aeneas","target_information":[{"key":"recorded-target","value":{"target_pointer_size":pointer_bytes}}],
            "trait_impls":[],"fun_decls":[],"type_decls":[],"global_decls":[]
        }}).to_string();
        let lean_module = "-- synthetic profile-binding fixture\nimport Aeneas\n".to_owned();
        let header = json!({"version":1,"module_name":"Scanner","target_key":"recorded-target",
            "pointer_bytes":8,"lean_pointer_bits":64,"llbc_sha256":sha256_hex(llbc.as_bytes()),
            "llbc_bytes":llbc.len(),"lean_sha256":sha256_hex(lean_module.as_bytes()),"lean_bytes":lean_module.len()});
        (
            json!({"version":1,"functions":[{"name":"Source.scan","parameters":["byte_slice"],"result":"u32","body":["ret",["literal",0]]}],"source_target":header}),
            SourceArtifacts {
                module_name: "Scanner".into(),
                llbc,
                lean_module,
            },
        )
    }
    fn profile(doc: &Value, artifacts: Option<&SourceArtifacts>) -> Result<PointerWidth, String> {
        source_profile(doc.to_string().as_bytes(), artifacts)
    }
    #[test]
    fn mixed_receivers_keep_original_indices_and_require_both_families() {
        use crate::aeneas_core::result_inputs::mixed::lower;
        let (mut doc, artifacts) = fixture(8);
        let roots = ["M.first", "M.pick", "M.second", "M.other"].map(str::to_owned);
        let vector = |i: usize| {
            json!({"name":roots[i],"parameters":[{"vector":"u32"},"u32"],
            "result":"u32","body":["bind","usize",["ret",["cast","usize",["param",1]]],
                ["vector_index","u32",["param",0],["local",0]]]})
        };
        let observe = |i: usize| {
            json!({"name":roots[i],"parameters":[{"result":["u32","bool"]},"u32"],
            "result":"u32","body":["match_result",["param",0],["add",["local",0],["param",1]],["ret",["param",1]]]})
        };
        doc["functions"] = json!([vector(0), observe(1), vector(2), observe(3)]);
        let encode =
            |d: &Value| serde_json::to_vec(&json!({"mixed_aeneas_result_index":d})).unwrap();
        let bytes = encode(&doc);
        let split = lower(&bytes, &roots, Some(&artifacts)).unwrap();
        assert_eq!(split.indices, [0, 2]);
        assert_eq!(split.vectors.len(), 2);
        assert_eq!(split.receivers.len(), 2);
        assert!(lower(&bytes, &roots, None).is_err());
        assert!(lower(&bytes, &roots[..3], Some(&artifacts)).is_err());
        for (field, value) in [
            (
                "/functions/2/parameters/0",
                json!({"vector":"u32","result":["u32","bool"]}),
            ),
            ("/functions/0/body/2/1/2/1", json!(0)),
            ("/functions/3/body/2/1/1", json!(1)),
            ("/functions/1/result", json!("bool")),
            ("/functions/2/body", json!(["call", "M.first", []])),
        ] {
            let mut bad = doc.clone();
            *bad.pointer_mut(field).unwrap() = value;
            assert!(
                lower(&encode(&bad), &roots, Some(&artifacts)).is_err(),
                "{field}"
            );
        }
        for single in [vector(0), observe(0)] {
            doc["functions"] = json!([single]);
            assert!(lower(&encode(&doc), &roots[..1], Some(&artifacts)).is_err());
        }
    }

    #[test]
    fn private_arrays_use_the_full_bound_index_and_require_a_verified_profile() {
        use crate::aeneas_core::{lower_unit, lower_with_profile};
        use core_ir::{ExecutionError, Trap, UInt, Value};
        let (mut doc, artifacts) = fixture(8);
        let roots = ["Source.scan".to_owned()];
        doc["functions"][0]["parameters"] = json!(["usize"]);
        doc["functions"][0]["body"] = json!([
            "word_array_get",
            [["literal", 7], ["literal", 9]],
            ["param", 0]
        ]);
        // The public ABI still refuses usize. Inspect the private helper
        // behind a public wrapper that widens a u32 before calling it.
        assert!(matches!(
            lower_with_profile(doc.to_string().as_bytes(), &roots, Some(&artifacts)),
            Err(message) if message.contains("public Aeneas usize")
        ));
        let mut helper = doc["functions"][0].clone();
        helper["name"] = json!("Source.lookup");
        doc["functions"][0]["parameters"] = json!(["u32"]);
        doc["functions"][0]["body"] =
            json!(["call", "Source.lookup", [["cast", "usize", ["param", 0]]]]);
        doc["functions"].as_array_mut().unwrap().push(helper);
        let input = doc.to_string();
        assert!(lower_unit(input.as_bytes(), &roots).is_err());
        assert!(lower_with_profile(input.as_bytes(), &roots, None).is_err());
        let (mut program, width) =
            lower_with_profile(input.as_bytes(), &roots, Some(&artifacts)).unwrap();
        assert_eq!(program.functions.len(), 2);
        let checked = program.functions.pop().unwrap().validate(width).unwrap();
        let call = |value| {
            checked.execute(&[Value::UInt {
                ty: UInt::Usize,
                value,
            }])
        };
        for (index, value) in [(0, 7), (1, 9)] {
            assert_eq!(
                call(index),
                Ok(Value::UInt {
                    ty: UInt::U32,
                    value
                })
            );
        }
        for i in [2, 1u64 << 32, (1u64 << 53) + 1, u64::MAX] {
            assert_eq!(call(i), Err(ExecutionError::Trap(Trap::IndexOutOfBounds)));
        }
        doc["source_target"]["target_key"] = json!("different");
        assert!(lower_with_profile(doc.to_string().as_bytes(), &roots, Some(&artifacts)).is_err());
    }

    #[test]
    fn exact_artifacts_and_explicit_64_target_are_required() {
        let (doc, mut artifacts) = fixture(8);
        assert_eq!(
            profile(&doc, Some(&artifacts)).unwrap(),
            PointerWidth::Bits64
        );
        assert!(
            profile(&doc, None)
                .unwrap_err()
                .contains("requires source_artifacts")
        );
        artifacts.lean_module.push(' ');
        assert!(
            profile(&doc, Some(&artifacts))
                .unwrap_err()
                .contains("byte binding mismatch")
        );
    }
    #[test]
    fn width_module_and_header_mismatches_refuse() {
        let (doc, artifacts) = fixture(8);
        for (key, value) in [
            ("version", json!(2)),
            ("pointer_bytes", json!(4)),
            ("lean_pointer_bits", json!(32)),
            ("module_name", json!("Other")),
            ("target_key", json!("Other")),
            ("llbc_sha256", json!("0".repeat(64))),
            ("llbc_bytes", json!(0)),
            ("lean_bytes", json!(0)),
        ] {
            let mut changed = doc.clone();
            changed["source_target"][key] = value;
            assert!(profile(&changed, Some(&artifacts)).is_err(), "{key}");
        }
        let (doc, artifacts) = fixture(4);
        assert!(
            profile(&doc, Some(&artifacts))
                .unwrap_err()
                .contains("target identity/width mismatch")
        );
    }
    #[test]
    fn absent_null_partial_unused_and_unknown_metadata_refuse() {
        let (mut doc, artifacts) = fixture(8);
        doc.as_object_mut().unwrap().remove("source_target");
        assert!(
            profile(&doc, Some(&artifacts))
                .unwrap_err()
                .contains("requires source_target")
        );
        doc["source_target"] = Value::Null;
        assert!(
            profile(&doc, Some(&artifacts))
                .unwrap_err()
                .contains("malformed")
        );
        doc["source_target"] = json!({"version":1});
        assert!(profile(&doc, Some(&artifacts)).is_err());
        let fixed = json!({"version":1,"functions":[{"name":"f","parameters":["u32"],"result":"u32","body":["ret",["param",0]]}]});
        assert_eq!(profile(&fixed, None).unwrap(), PointerWidth::Bits64);
        assert!(
            profile(&fixed, Some(&artifacts))
                .unwrap_err()
                .contains("unused")
        );
        let (mut doc, artifacts) = fixture(8);
        doc["source_target"]["unknown"] = json!(true);
        assert!(profile(&doc, Some(&artifacts)).is_err());
    }
    #[test]
    fn pointer_source_requires_explicit_error_free_extraction() {
        for value in [None, Some(Value::Null), Some(json!(true))] {
            let (mut doc, mut artifacts) = fixture(8);
            let mut llbc: Value = serde_json::from_str(&artifacts.llbc).unwrap();
            match value {
                Some(value) => llbc["has_errors"] = value,
                None => {
                    llbc.as_object_mut().unwrap().remove("has_errors");
                }
            }
            artifacts.llbc = llbc.to_string();
            doc["source_target"]["llbc_bytes"] = json!(artifacts.llbc.len());
            doc["source_target"]["llbc_sha256"] = json!(sha256_hex(artifacts.llbc.as_bytes()));
            assert_eq!(
                profile(&doc, Some(&artifacts)).unwrap_err(),
                "unexpected Aeneas source artifact Charon format"
            );
        }
    }
    #[test]
    fn malformed_target_tables_cannot_be_relabelled_by_hashes() {
        for targets in [
            json!([]),
            json!([{"key":"a","value":{"target_pointer_size":8}},{"key":"b","value":{"target_pointer_size":8}}]),
            json!([{"key":"","value":{"target_pointer_size":8}}]),
            json!([{"key":"recorded-target","value":{"target_pointer_size":16}}]),
        ] {
            let (mut doc, mut artifacts) = fixture(8);
            let mut llbc: Value = serde_json::from_str(&artifacts.llbc).unwrap();
            llbc["translated"]["target_information"] = targets;
            artifacts.llbc = llbc.to_string();
            doc["source_target"]["llbc_bytes"] = json!(artifacts.llbc.len());
            doc["source_target"]["llbc_sha256"] = json!(sha256_hex(artifacts.llbc.as_bytes()));
            assert!(profile(&doc, Some(&artifacts)).is_err());
        }
    }
}
