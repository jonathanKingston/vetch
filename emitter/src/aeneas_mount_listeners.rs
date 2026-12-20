//! Checked owned mount tail. The browser frame, not Rust's returned record,
//! owns listener cleanup when an earlier registration succeeds and a later
//! call fails.
use crate::sha256_hex;
use crate::{
    aeneas_drain::{LayoutTables, SourceFiles},
    compilation::{HostMapping, compile_hosted_llbc_wire},
};
use core_ir as c;
use serde::Deserialize;
use serde_json::json;

const WORD: c::Type = c::Type::UInt(c::UInt::U32);
const MAX_STEPS: usize = 256;

#[derive(Deserialize)]
#[serde(deny_unknown_fields, rename_all = "camelCase")]
struct Tail {
    format: String,
    artifacts: Artifacts,
    root: String,
    app: String,
    model: String,
    element: String,
    listener: String,
    host: String,
    listeners_field: usize,
    model_field: usize,
    editing_field: usize,
    raw_element_field: usize,
    focus_selector: String,
    root_selector: String,
    steps: Vec<Registration>,
}

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct Registration {
    event: String,
    action: u32,
    window: bool,
}

#[derive(Deserialize)]
#[serde(deny_unknown_fields, rename_all = "camelCase")]
struct Artifacts {
    lean: Stamp,
    lean_object: Stamp,
    llbc: Stamp,
    bindings: Stamp,
}

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct Stamp {
    sha256: String,
    bytes: usize,
}

impl Stamp {
    fn check(&self, actual: &[u8]) -> bool {
        actual.len() == self.bytes && sha256_hex(actual) == self.sha256
    }
}

pub struct CheckedMountListeners {
    tail: Tail,
    host: c::HostCapability,
    binding: HostMapping,
}

/// `trusted_replay` must come from the compiler-owned Lean replay of the
/// imported source, with the already checked Required/Focus/Apply declarations.
/// The independently checked LLBC mount supplies private allocation/cleanup
/// provenance that the functional return cannot express.
pub fn prepare_mount_listeners(
    witness: &[u8],
    trusted_replay: &[u8],
    files: SourceFiles<'_>,
) -> Result<CheckedMountListeners, String> {
    if witness != trusted_replay {
        return Err("mount listeners require the exact trusted Aeneas replay".into());
    }
    let tail: Tail = serde_json::from_slice(witness).map_err(|err| err.to_string())?;
    let stamps = &tail.artifacts;
    if tail.format != "aeneas-mount-listener-tail-v1"
        || tail.steps.is_empty()
        || tail.steps.len() > MAX_STEPS
        || tail.root_selector.is_empty()
        || tail.focus_selector.is_empty()
        || !stamps.lean.check(files.lean)
        || !stamps.lean_object.check(files.lean_object)
        || !stamps.llbc.check(files.llbc)
        || !stamps.bindings.check(files.bindings)
    {
        return Err("mount listener witness differs from its checked source and host bytes".into());
    }

    let root = short(&tail.root);
    let manifest = json!({"roots":[root],"exports":[{"name":root,"function":0}],"boundary":"checked_rust_scalars"});
    let (unit, targets) =
        compile_hosted_llbc_wire(files.llbc, manifest.to_string().as_bytes(), files.bindings)?;
    if unit.profile() != c::PointerWidth::Bits64
        || !matches!(
            unit.signature(c::FunctionId(0)),
            Some(([], c::Type::Record(_)))
        )
    {
        return Err("mount needs the original checked LLBC owned root".into());
    }
    let mut bindings = targets.imports.into_iter().filter(|import| {
        unit.host_capabilities()
            .get(import.capability.0)
            .is_some_and(|cap| cap.name == short(&tail.host))
    });
    let binding = bindings
        .next()
        .ok_or("mount requires the authorized registration host")?;
    let host = unit.host_capabilities()[binding.capability.0].clone();
    if bindings.next().is_some()
        || host.parameters != [WORD, c::Type::Str, WORD]
        || host.result != WORD
        || binding.exported_name != host.name
    {
        return Err("mount registration host differs from its checked ABI".into());
    }
    Ok(CheckedMountListeners {
        tail,
        host,
        binding,
    })
}

fn short(name: &str) -> &str {
    name.rsplit('.').next().unwrap_or(name)
}

impl CheckedMountListeners {
    pub fn declaration(&self) -> &str {
        &self.tail.root
    }

    pub(crate) fn app_nominal(&self) -> &str {
        &self.tail.app
    }

    pub(crate) fn checked_host(&self) -> (&HostMapping, &c::HostCapability) {
        (&self.binding, &self.host)
    }

    pub fn selectors(&self) -> (&str, &str) {
        (&self.tail.focus_selector, &self.tail.root_selector)
    }

    /// Lower the tail after the independently checked prefix. The routed
    /// Model and queried Element are caller-supplied private owned Core values.
    /// The same actual App nominal must be enrolled in the public unit.
    pub fn lower(
        &self,
        layouts: &LayoutTables<'_>,
        host: &HostMapping,
        caps: &[c::HostCapability],
    ) -> Result<c::Function, String> {
        let record = |nominal| {
            layouts
                .record_ids
                .get(nominal)
                .copied()
                .ok_or("mount listener tail lacks an original nominal layout")
        };
        let definition = |id: c::RecordId| {
            layouts
                .records
                .get(id.0)
                .ok_or("mount listener tail lacks an enrolled Core layout")
        };
        let app = record(&self.tail.app)?;
        let model = record(&self.tail.model)?;
        let element = record(&self.tail.element)?;
        let listener = record(&self.tail.listener)?;
        let row = c::VectorElement::Record(listener);
        let app_fields = &definition(app)?.fields;
        let listener_fields = &definition(listener)?.fields;
        let element_fields = &definition(element)?.fields;
        if app_fields.len() != 3
            || listener_fields.len() != 1
            || listener_fields[0].ty != WORD
            || app_fields.get(self.tail.model_field).map(|field| field.ty)
                != Some(c::Type::Record(model))
            || app_fields
                .get(self.tail.editing_field)
                .map(|field| field.ty)
                != Some(c::Type::Option(c::OptionPayload::UInt(c::UInt::U32)))
            || app_fields
                .get(self.tail.listeners_field)
                .map(|field| field.ty)
                != Some(c::Type::Vector(row))
            || element_fields
                .get(self.tail.raw_element_field)
                .map(|field| field.ty)
                != Some(WORD)
        {
            return Err("mount listener tail layout differs from the checked source".into());
        }
        if host.specifier != self.binding.specifier
            || host.exported_name != self.binding.exported_name
            || caps.get(host.capability.0) != Some(&self.host)
        {
            return Err(
                "mount listener tail requires the original authorized registration host".into(),
            );
        }

        let parameters = [c::Type::Record(model), c::Type::Record(element)];
        let mut ops = vec![];
        let mut emit = |operation| {
            let result = c::ValueId(ops.len() + parameters.len());
            ops.push(c::Instruction { result, operation });
            result
        };
        let mut listeners = emit(c::Operation::VectorEmpty(row));
        for step in &self.tail.steps {
            let target = if step.window {
                emit(c::Operation::Literal(c::Value::UInt {
                    ty: c::UInt::U32,
                    value: 0,
                }))
            } else {
                emit(c::Operation::RecordField {
                    record: c::ValueId(1),
                    field: self.tail.raw_element_field,
                })
            };
            let event = emit(c::Operation::Literal(c::Value::Str(
                step.event.as_str().into(),
            )));
            let action = emit(c::Operation::Literal(c::Value::UInt {
                ty: c::UInt::U32,
                value: step.action.into(),
            }));
            let handle = emit(c::Operation::HostCall {
                capability: host.capability,
                arguments: vec![target, event, action],
            });
            let row = emit(c::Operation::Record {
                record: listener,
                fields: vec![handle],
            });
            listeners = emit(c::Operation::VectorAppend {
                vector: listeners,
                value: row,
            });
        }
        let editing = emit(c::Operation::OptionNone(c::OptionPayload::UInt(
            c::UInt::U32,
        )));
        let mut fields = vec![c::ValueId(0); 3];
        fields[self.tail.model_field] = c::ValueId(0);
        fields[self.tail.editing_field] = editing;
        fields[self.tail.listeners_field] = listeners;
        let result = emit(c::Operation::Record {
            record: app,
            fields,
        });
        Ok(c::Function {
            parameters: parameters.to_vec(),
            result: c::Type::Record(app),
            blocks: vec![c::Block {
                parameters: parameters
                    .into_iter()
                    .enumerate()
                    .map(|(i, ty)| (c::ValueId(i), ty))
                    .collect(),
                instructions: ops,
                terminator: c::Terminator::Return(result),
            }],
        })
    }
}

#[cfg(test)]
mod tests;
