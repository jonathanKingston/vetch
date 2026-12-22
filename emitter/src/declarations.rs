//! Declaration text for an admitted shared unit. Runtime JS remains Oxc built.
use core_ir::{Boundary, CompilationUnit, ExternalType, Type, UInt};
use std::collections::BTreeSet;
pub fn emit(unit: &CompilationUnit) -> Result<String, String> {
    declarations(unit, false, "$Record", None)
}

/// Mixed units share a TypeScript module. Use the original selection's
/// export positions so private aliases from two sections cannot overlap.
pub(crate) fn mixed_section(unit: &CompilationUnit, positions: &[usize]) -> Result<String, String> {
    if positions.len() != unit.exports().len() || positions.windows(2).any(|w| w[0] >= w[1]) {
        return Err("invalid mixed export positions".into());
    }
    declarations(unit, false, "$Record", Some(positions))
}

pub fn record_options(checked: &core_ir::record_options::Checked<'_>) -> Result<String, String> {
    declarations(checked.unit(), true, "$Record", None)
}

pub(crate) fn external_section(unit: &CompilationUnit) -> Result<String, String> {
    declarations(unit, false, "$External", None)
}

pub(crate) fn external_partition(unit: &CompilationUnit, ordinal: usize) -> Result<String, String> {
    declarations(unit, false, &format!("$External{ordinal}_"), None)
}

fn declarations(
    unit: &CompilationUnit,
    record_options: bool,
    prefix: &str,
    positions: Option<&[usize]>,
) -> Result<String, String> {
    for export in unit.exports() {
        backend_js::validate_export_name(&export.name).map_err(|e| e.to_string())?;
    }
    let mut used: BTreeSet<String> = unit.exports().iter().map(|e| e.name.clone()).collect();
    let aliases: Vec<_> = unit
        .records()
        .iter()
        .enumerate()
        .map(|(id, _)| {
            let mut name = format!("{prefix}{id}");
            while used.contains(&name) {
                name.push('$');
            }
            used.insert(name.clone());
            name
        })
        .collect();
    let ty = |ty| match ty {
        Type::OptionalRecord(record) if record_options => Ok(format!(
            "null | {{ value: {} }}",
            type_text(Type::Record(record), &aliases, unit)?
        )),
        _ => type_text(ty, &aliases, unit),
    };
    let mut output = String::new();
    for (index, layout) in unit.records().iter().enumerate() {
        // A payload enum is the default emitter's `{ $tag: "Variant", key: value }`.
        if let Some(view) = unit.payload_view(core_ir::RecordId(index)) {
            let variants = view
                .variants
                .iter()
                .map(|(variant, keys)| {
                    let mut fields = vec![format!(
                        "\"$tag\": {}",
                        serde_json::to_string(variant).map_err(|e| e.to_string())?
                    )];
                    for (key, slot) in keys {
                        let field = layout
                            .fields
                            .get(*slot)
                            .ok_or("payload slot out of range")?;
                        fields.push(format!(
                            "{}: {}",
                            serde_json::to_string(key).map_err(|e| e.to_string())?,
                            ty(field.ty)?
                        ));
                    }
                    Ok(format!("{{ {} }}", fields.join("; ")))
                })
                .collect::<Result<Vec<_>, String>>()?
                .join(" | ");
            output.push_str(&format!("type {} = {variants};\n", aliases[index]));
            continue;
        }
        let fields = layout
            .fields
            .iter()
            .map(|f| {
                Ok(format!(
                    "{}: {}",
                    serde_json::to_string(&f.name).map_err(|e| e.to_string())?,
                    ty(f.ty)?
                ))
            })
            .collect::<Result<Vec<_>, String>>()?
            .join("; ");
        output.push_str(&format!("type {} = {{ {fields} }};\n", aliases[index]));
    }
    let text_transfers = backend_js::text_vector_transfers(unit);
    for (index, export) in unit.exports().iter().enumerate() {
        let function = unit.functions()[export.function.0].ir();
        let external = unit
            .external_abi()
            .is_some_and(|abi| abi.roots.contains(&export.function));
        let params = function
            .parameters
            .iter()
            .enumerate()
            .map(|(index, t)| {
                if matches!(t, Type::Array { .. }) {
                    return Err("array declarations require separate backend admission".into());
                }
                if record_options && matches!(t, Type::OptionalRecord(_)) {
                    return Ok(format!("p{index}: {}", ty(*t)?));
                }
                if unit.boundary() == Boundary::CheckedRustOptions
                    && matches!(
                        *t,
                        Type::Option(
                            core_ir::OptionPayload::String
                                | core_ir::OptionPayload::Bool
                                | core_ir::OptionPayload::I32
                                | core_ir::OptionPayload::F64
                                | core_ir::OptionPayload::UInt(UInt::U32)
                        )
                    )
                {
                    return Ok(format!("p{index}: {}", ty(*t)?));
                }
                // Record parameters cross as objects of their named fields, and
                // payload enums as `{ $tag, … }` (the compact checker's boundary).
                if matches!(t, Type::Record(_))
                    && backend_js::COMPACT_CONTROL
                    && unit.boundary() == Boundary::CheckedRustScalars
                {
                    return Ok(format!("p{index}: {}", ty(*t)?));
                }
                if external && let Type::External(ExternalType::Record { record, .. }) = t {
                    return Ok(format!("p{index}: {}", ty(Type::Record(*record))?));
                }
                if matches!(t, Type::Vector(core_ir::VectorElement::String))
                    && text_transfers.contains(&export.function.0)
                {
                    return Ok(format!("p{index}: {}", ty(*t)?));
                }
                if matches!(t, Type::Str | Type::String)
                    && unit.boundary() == Boundary::CheckedRustStrings
                    && unit.external_abi().is_none()
                    && unit.host_capabilities().is_empty()
                {
                    return Ok(format!("p{index}: string"));
                }
                if *t == Type::Str && (external || unit.boundary() == Boundary::CheckedRustText) {
                    return Ok(format!("p{index}: string"));
                }
                if !matches!(
                    t,
                    Type::I32 | Type::F64 | Type::UInt(_) | Type::Bool | Type::ByteSlice
                ) {
                    return Err("public declaration requires admitted scalar parameters".into());
                }
                Ok(format!(
                    "p{index}: {}",
                    if *t == Type::ByteSlice {
                        "Uint8Array".into()
                    } else {
                        ty(*t)?
                    }
                ))
            })
            .collect::<Result<Vec<_>, String>>()?
            .join(", ");
        if function.result == Type::ByteSlice {
            return Err("public byte slice results are refused".into());
        }
        // ModuleExportName allows keywords; BindingIdentifier does not. Keep
        // existing declaration bytes for binding-safe names. Other exports use
        // a fresh private declaration and a named export alias, matching JS.
        if backend_js::is_binding_name(&export.name) {
            output.push_str(&format!(
                "export function {}({params}): {};\n",
                export.name,
                ty(function.result)?
            ));
        } else {
            let position = positions.map_or(index, |ids| ids[index]);
            let mut local = format!("$Export{position}");
            while used.contains(&local) {
                local.push('$');
            }
            used.insert(local.clone());
            output.push_str(&format!(
                "declare function {local}({params}): {};\nexport {{ {local} as {} }};\n",
                ty(function.result)?,
                export.name
            ));
        }
    }
    Ok(output)
}

fn type_text(ty: Type, aliases: &[String], unit: &CompilationUnit) -> Result<String, String> {
    Ok(match ty {
        Type::I32 | Type::F64 | Type::UInt(UInt::U8 | UInt::U32) => "number".into(),
        Type::UInt(UInt::U64) => "bigint".into(),
        Type::UInt(UInt::Usize) => match unit.profile() {
            core_ir::PointerWidth::Bits32 => "number",
            core_ir::PointerWidth::Bits64 => "number | bigint",
        }
        .into(),
        Type::Bool => "boolean".into(),
        Type::ByteSlice => {
            return Err("public byte slice results/record fields are refused".into());
        }
        Type::Str => {
            return Err("public borrowed string results/record fields are refused".into());
        }
        Type::String => "string".into(),
        Type::Vector(element) => format!("Array<{}>", type_text(element.ty(), aliases, unit)?),
        Type::Enum(id) => unit
            .enums()
            .get(id.0)
            .ok_or("unknown enum declaration")?
            .discriminants
            .iter()
            .map(u32::to_string)
            .collect::<Vec<_>>()
            .join(" | "),
        Type::Result(_) => return Err("public Result declarations are refused".into()),
        Type::OptionalRecord(_) => {
            return Err("public optional record declarations are refused".into());
        }
        // The default emitter's Option declaration and layout.
        Type::Option(payload) => format!(
            "null | {{ value: {} }}",
            match payload.ty() {
                Type::Unit => "undefined".into(),
                inner => type_text(inner, aliases, unit)?,
            }
        ),
        Type::Unit => "void".into(),
        Type::Array { .. } => {
            return Err("array declarations require separate backend admission".into());
        }
        Type::WireRecord(_) | Type::OptionalWireRecord(_) | Type::WireVector(_) => {
            return Err("public declaration does not support host wire records".into());
        }
        Type::RecordRef { .. } | Type::External(_) => {
            return Err("public declaration does not support storage references".into());
        }
        Type::Record(id) => aliases
            .get(id.0)
            .ok_or("unknown record declaration")?
            .clone(),
    })
}
