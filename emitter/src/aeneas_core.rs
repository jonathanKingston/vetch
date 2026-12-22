//! Closed functional interchange from elaborated Aeneas declarations.
//! Parameters use typed signature positions, never application-specific slots.
use core_ir as c;
use serde::Deserialize;
use serde_json::Value;
mod text_values;
pub(crate) use text_values::{
    lower as lower_text_values, mixed as mixed_text_reads, moves as bound_text_values,
};
pub(crate) mod checked_words;
mod fresh_records;
pub(crate) mod generic_module;
pub(crate) use fresh_records::lower as lower_fresh_records;
pub(crate) mod enum_results;
mod fresh_vectors;
pub(crate) mod front_removal;
mod guarded_remainder;
pub(crate) mod live_index;
pub(crate) mod offset;
pub(crate) mod option_inputs;
pub(crate) mod option_results;
mod option_values;
mod owned_literals;
mod promoted_choices;
pub(crate) mod record_options;
pub(crate) mod result_inputs;
pub(crate) mod scalar_results;
pub(crate) mod tagged_results;
pub(crate) use guarded_remainder::lower as lower_guarded_remainder;
mod signed_casts;
mod signed_signature;
pub(crate) use signed_signature::copy_record as lower_signed_copy_record;
pub(crate) mod nested_outputs;
pub(crate) mod text_results;
mod word_bits;
pub(crate) mod word_methods;
pub(crate) mod word_outputs;
pub(crate) use option_values::lower as lower_option_values;
pub(crate) use signed_casts::lower as lower_signed_casts;
pub(crate) use word_bits::lower as lower_word_bits;
pub(crate) mod live_updates;
pub(crate) mod record_updates;
pub(crate) use fresh_vectors::{
    bound_words as bound_word_vectors, lower as lower_fresh_vectors, text_copies,
};
mod host_calls;
pub(crate) use host_calls::static_text::lower as lower_static_text;
pub(crate) use host_calls::values::{Profile as HostProfile, lower as lower_hosted_values};
pub(crate) mod products;
pub(crate) mod render_replay;
/// Bind a typed functional description to its original pointer-aware source pair.
pub(crate) fn functional_source<T: serde::de::DeserializeOwned>(
    bytes: &[u8],
    artifacts: &SourceArtifacts,
) -> Result<(crate::llbc::Source, T)> {
    #[derive(Deserialize)]
    #[serde(deny_unknown_fields)]
    struct Unit<T> {
        version: u32,
        source_target: source_provenance::SourceTarget,
        program: T,
    }
    let doc: Unit<T> =
        serde_json::from_slice(bytes).map_err(|e| format!("bound functional JSON: {e}"))?;
    if doc.version != 1 {
        return Err("unsupported bound functional version".into());
    }
    let source = source_provenance::bound_source(Some(&doc.source_target), Some(artifacts))?;
    Ok((source, doc.program))
}

mod source_provenance;
mod wire_shapes;
pub(crate) use source_provenance::{
    SourceArtifacts, qualified_rust_declaration, qualified_rust_path, source_profile,
};
use std::collections::{BTreeMap, BTreeSet};
type Result<T> = std::result::Result<T, String>;

pub(crate) enum LiveReceiver {
    Direct,
    Field(String),
    Optional(c::word_vectors::Absent),
    Row {
        nominal: String,
        row: c::word_vectors::Row,
    },
}

pub(crate) struct LiveVector {
    pub element: c::word_vectors::Element,
    pub action: c::word_vectors::Action,
    pub receiver: LiveReceiver,
}

#[derive(Deserialize, Clone, Copy)]
#[serde(rename_all = "lowercase")]
enum Primitive {
    #[serde(skip)]
    I32,
    #[serde(skip)]
    F64,
    Unit,
    U32,
    U8,
    Usize,
    #[serde(rename = "byte_slice")]
    ByteSlice,
    Bool,
    Str,
    String,
    #[serde(rename = "optional_u32")]
    OptionalU32,
}
impl Primitive {
    fn core(self) -> c::Type {
        match self {
            Self::Unit => c::Type::Unit,
            Self::I32 => c::Type::I32,
            Self::F64 => c::Type::F64,
            Self::U32 => c::Type::UInt(c::UInt::U32),
            Self::U8 => c::Type::UInt(c::UInt::U8),
            Self::Usize => c::Type::UInt(c::UInt::Usize),
            Self::ByteSlice => c::Type::ByteSlice,
            Self::Bool => c::Type::Bool,
            Self::Str => c::Type::Str,
            Self::String => c::Type::String,
            Self::OptionalU32 => c::Type::Option(c::OptionPayload::UInt(c::UInt::U32)),
        }
    }
}
#[derive(Deserialize, Clone, Copy)]
#[serde(rename_all = "lowercase")]
enum ElementPrimitive {
    #[serde(skip)]
    I32,
    #[serde(skip)]
    F64,
    U32,
    U8,
    Bool,
    String,
}
#[derive(Deserialize, Clone, Copy)]
#[serde(untagged, deny_unknown_fields)]
enum Element {
    Named(ElementPrimitive),
    Record { record: usize },
}
impl Element {
    fn core(self) -> c::VectorElement {
        match self {
            Self::Named(ElementPrimitive::I32) => c::VectorElement::I32,
            Self::Named(ElementPrimitive::F64) => c::VectorElement::F64,
            Self::Named(ElementPrimitive::U32) => c::VectorElement::UInt(c::UInt::U32),
            Self::Named(ElementPrimitive::U8) => c::VectorElement::UInt(c::UInt::U8),
            Self::Named(ElementPrimitive::Bool) => c::VectorElement::Bool,
            Self::Named(ElementPrimitive::String) => c::VectorElement::String,
            Self::Record { record } => c::VectorElement::Record(c::RecordId(record)),
        }
    }
}
/// Concrete option payloads admitted by the Lean exporter.
#[derive(Deserialize, Clone, Copy)]
#[serde(rename_all = "lowercase")]
enum OptionPayload {
    #[serde(skip)]
    Record(usize),
    #[serde(skip)]
    I32,
    #[serde(skip)]
    String,
    #[serde(skip)]
    OptionalString,
    U32,
    U8,
    Bool,
}
impl OptionPayload {
    fn core(self) -> c::OptionPayload {
        match self {
            Self::I32 => c::OptionPayload::I32,
            Self::String => c::OptionPayload::String,
            Self::OptionalString => c::OptionPayload::OptionalString,
            Self::Record(id) => c::OptionPayload::Record(c::RecordId(id)),
            Self::U32 => c::OptionPayload::UInt(c::UInt::U32),
            Self::U8 => c::OptionPayload::UInt(c::UInt::U8),
            Self::Bool => c::OptionPayload::Bool,
        }
    }
}
#[derive(Deserialize, Clone, Copy)]
#[serde(untagged, deny_unknown_fields)]
enum Scalar {
    Named(Primitive),
    Record {
        record: usize,
    },
    Vector {
        vector: Element,
    },
    OptionalRecord {
        optional_record: usize,
    },
    Enumeration {
        r#enum: usize,
    },
    #[serde(skip)]
    EnumResult(usize),
    Option {
        option: OptionPayload,
    },
    #[serde(skip)]
    DataResult(c::ResultType),
    Result {
        result: [ResultSide; 2],
    },
}
/// A payload of one arm of a `Result`: a scalar, unit or a field-less enum.
#[derive(Deserialize, Clone, Copy)]
#[serde(untagged, deny_unknown_fields)]
enum ResultSide {
    Named(ResultPrimitive),
    Enumeration {
        #[serde(rename = "enum")]
        r#enum: usize,
    },
}
#[derive(Deserialize, Clone, Copy)]
#[serde(rename_all = "lowercase")]
enum ResultPrimitive {
    U32,
    U8,
    Bool,
    Unit,
}
impl ResultSide {
    fn core(self) -> c::OptionPayload {
        match self {
            Self::Named(ResultPrimitive::U32) => c::OptionPayload::UInt(c::UInt::U32),
            Self::Named(ResultPrimitive::U8) => c::OptionPayload::UInt(c::UInt::U8),
            Self::Named(ResultPrimitive::Bool) => c::OptionPayload::Bool,
            Self::Named(ResultPrimitive::Unit) => c::OptionPayload::Unit,
            Self::Enumeration { r#enum } => c::OptionPayload::Enum(c::EnumId(r#enum)),
        }
    }
}
fn result_layout([ok, err]: [ResultSide; 2]) -> c::ResultType {
    c::ResultType::new(
        c::ResultPayload::Value(ok.core()),
        c::ResultPayload::Value(err.core()),
    )
}
impl Scalar {
    fn is_private_optional_word(self) -> bool {
        matches!(self, Self::Named(Primitive::OptionalU32))
    }

    fn core(self) -> c::Type {
        match self {
            Self::Named(ty) => ty.core(),
            Self::Record { record } => c::Type::Record(c::RecordId(record)),
            Self::Vector { vector } => c::Type::Vector(vector.core()),
            Self::OptionalRecord { optional_record } => {
                c::Type::OptionalRecord(c::RecordId(optional_record))
            }
            Self::Enumeration { r#enum } => c::Type::Enum(c::EnumId(r#enum)),
            Self::EnumResult(id) => c::Type::Result(enum_results::layout(c::EnumId(id))),
            Self::Option { option } => c::Type::Option(option.core()),
            Self::DataResult(layout) => c::Type::Result(layout),
            Self::Result { result } => c::Type::Result(result_layout(result)),
        }
    }
}
#[derive(Deserialize, Clone)]
#[serde(deny_unknown_fields)]
struct Field<T = Scalar> {
    name: String,
    ty: T,
}
#[derive(Deserialize, Clone)]
#[serde(deny_unknown_fields)]
struct Record<T = Scalar> {
    name: String,
    fields: Vec<Field<T>>,
}
impl Record {
    fn live_fields(&self) -> Option<Vec<(String, c::word_vectors::Element)>> {
        use c::word_vectors::Element as Item;
        self.fields
            .iter()
            .map(|field| {
                let ty = match field.ty {
                    Scalar::Named(Primitive::U32) => Item::U32,
                    Scalar::Named(Primitive::Bool) => Item::Bool,
                    _ => return None,
                };
                Some((field.name.clone(), ty))
            })
            .collect()
    }
}
#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct Enumeration {
    name: String,
    discriminants: Vec<u32>,
}
#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct Declaration<T = Scalar, P = Scalar> {
    name: String,
    parameters: Vec<P>,
    result: T,
    body: Value,
}
#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct Document<D = Declaration, R = Record> {
    version: u32,
    functions: Vec<D>,
    #[serde(default = "Vec::new")]
    records: Vec<R>,
    #[serde(default)]
    enums: Vec<Enumeration>,
    #[serde(default)]
    hosts: Vec<host_calls::Declaration>,
    #[serde(default)]
    source_target: Option<source_provenance::SourceTarget>,
}
fn str_literal(bytes: &Value) -> Result<String> {
    let bytes = bytes
        .as_array()
        .ok_or("expected UTF-8 byte array for Str literal")?;
    u32::try_from(bytes.len()).map_err(|_| "functional Str literal exceeds u32 byte length")?;
    let bytes = bytes
        .iter()
        .map(|byte| {
            let value = byte.as_u64().ok_or("expected u8 byte in Str literal")?;
            u8::try_from(value).map_err(|_| "Str literal byte out of u8 range")
        })
        .collect::<std::result::Result<Vec<_>, _>>()?;
    let literal =
        String::from_utf8(bytes).map_err(|_| "functional Str literal requires valid UTF-8")?;
    Ok(literal)
}

fn parts(v: &Value) -> Result<(&str, &[Value])> {
    let a = v.as_array().ok_or("expected tagged array")?;
    let (tag, args) = a.split_first().ok_or("empty scalar node")?;
    Ok((tag.as_str().ok_or("expected scalar tag")?, args))
}
fn enum_match_arms(value: &Value) -> Result<Vec<(u32, &Value)>> {
    value
        .as_array()
        .ok_or("expected Aeneas enum match arms")?
        .iter()
        .map(|arm| {
            let Some([tag, body]) = arm.as_array().map(Vec::as_slice) else {
                return Err("expected Aeneas enum tag and arm body".into());
            };
            let tag = u32::try_from(tag.as_u64().ok_or("expected Aeneas enum match u32 tag")?)
                .map_err(|_| "Aeneas enum match tag exceeds u32")?;
            Ok((tag, body))
        })
        .collect()
}

#[derive(Clone, Copy)]
enum Exit {
    Return,
    Join { slot: usize, captured: usize },
}
#[derive(Clone, Copy)]
enum Mode {
    Value(Exit),
    Step(usize),
}
struct LoopInfo {
    header: usize,
    captured: usize,
    state_types: Vec<c::Type>,
    result: c::Type,
    done: Exit,
}
impl Mode {
    fn value(self) -> Result<Exit> {
        match self {
            Self::Value(exit) => Ok(exit),
            Self::Step(_) => Err("loop step requires done/continue".into()),
        }
    }
}
type WireFields = BTreeMap<(c::RecordId, usize), c::HostCapabilityId>;

#[derive(Clone, Copy)]
enum Features<'a> {
    Scalar,
    BoundScalar,
    PromotedText,
    BoundText,
    FreshVectors,
    LiveReads,
    SignedCasts,
    WordBits,
    WordMethods,
    CheckedWords,
    EnumResults,
    ScalarResults(Option<scalar_results::InnerPack>),
    WordOutputs,
    TaggedResults,
    GuardedRemainder,
    OptionValues,
    RecordOptions,
    HostedValues,
    StaticText,
    LiveUpdates,
    Hosted,
    ScopedOptionalResult(&'a str),
    #[cfg(test)]
    PrivateHostHelpers,
    RenderReplay,
}

impl Features<'_> {
    fn for_declaration(self, declaration: &Declaration) -> Self {
        if matches!(self, Self::WordMethods) {
            word_methods::profile(declaration)
        } else {
            self
        }
    }

    fn is_scalar(self) -> bool {
        matches!(
            self,
            Self::Scalar
                | Self::BoundScalar
                | Self::PromotedText
                | Self::BoundText
                | Self::SignedCasts
                | Self::WordBits
                | Self::CheckedWords
                | Self::OptionValues
                | Self::RecordOptions
                | Self::EnumResults
                | Self::ScalarResults(_)
                | Self::WordOutputs
                | Self::TaggedResults
        )
    }

    fn hosted(self) -> bool {
        !matches!(
            self,
            Self::Scalar
                | Self::BoundScalar
                | Self::PromotedText
                | Self::BoundText
                | Self::FreshVectors
                | Self::LiveReads
                | Self::SignedCasts
                | Self::WordBits
                | Self::CheckedWords
                | Self::GuardedRemainder
                | Self::OptionValues
                | Self::RecordOptions
                | Self::EnumResults
                | Self::ScalarResults(_)
                | Self::WordOutputs
                | Self::TaggedResults
                | Self::LiveUpdates
        )
    }
}

struct Lower<'a> {
    calls: &'a BTreeMap<String, (c::FunctionId, c::Type)>,
    hosts: &'a BTreeMap<String, host_calls::Binding>,
    wire_fields: &'a WireFields,
    records: &'a [c::RecordLayout],
    enums: &'a [c::EnumLayout],
    next: usize,
    blocks: Vec<Option<c::Block>>,
    joins: Vec<Vec<usize>>,
    wire_results: BTreeMap<usize, c::Type>,
    loops: Vec<LoopInfo>,
    signature: Vec<c::Type>,
    budget: usize,
    expression_budget: usize,
    features: Features<'a>,
}
impl Lower<'_> {
    fn fresh(&mut self) -> c::ValueId {
        let v = c::ValueId(self.next);
        self.next += 1;
        v
    }
    fn push(&mut self, out: &mut Vec<c::Instruction>, operation: c::Operation) -> c::ValueId {
        let result = self.fresh();
        out.push(c::Instruction { result, operation });
        result
    }
    fn expression(
        &mut self,
        v: &Value,
        frame: &[(c::ValueId, c::Type)],
        out: &mut Vec<c::Instruction>,
    ) -> Result<(c::ValueId, c::Type)> {
        self.expression_budget = self
            .expression_budget
            .checked_sub(1)
            .ok_or("scalar expression budget exceeded")?;
        match parts(v)? {
            ("enum_result_ok", [id, value]) if matches!(self.features, Features::EnumResults) => {
                self.enum_result(id, Some(value), frame, out)
            }
            ("enum_result_err", [id]) if matches!(self.features, Features::EnumResults) => {
                self.enum_result(id, None, frame, out)
            }
            ("enum_literal", [id, tag]) => {
                let id = usize::try_from(id.as_u64().ok_or("expected enum identity")?)
                    .map_err(|_| "enum identity overflow")?;
                let tag = u32::try_from(tag.as_u64().ok_or("expected enum tag")?)
                    .map_err(|_| "enum tag out of range")?;
                Ok((
                    self.push(
                        out,
                        c::Operation::EnumConstruct {
                            layout: c::EnumId(id),
                            discriminant: tag,
                        },
                    ),
                    c::Type::Enum(c::EnumId(id)),
                ))
            }
            ("optional_record_none", [id]) => {
                let id = usize::try_from(id.as_u64().ok_or("expected optional record ID")?)
                    .map_err(|_| "optional record ID overflow")?;
                if id >= self.records.len() {
                    return Err("unknown optional record layout".into());
                }
                let id = c::RecordId(id);
                Ok((
                    self.push(out, c::Operation::OptionalRecordNone(id)),
                    c::Type::OptionalRecord(id),
                ))
            }
            ("optional_record_some", [id, field_types, payload]) => {
                let id = usize::try_from(id.as_u64().ok_or("expected optional record ID")?)
                    .map_err(|_| "optional record ID overflow")?;
                let id = c::RecordId(id);
                if !wire_shapes::optional_fields(field_types, id, self.records, 8) {
                    return Err("functional optional record layout mismatch".into());
                }
                let (value, payload_type) = self.expression(payload, frame, out)?;
                if payload_type != c::Type::Record(id) {
                    return Err("functional optional record nominal type mismatch".into());
                }
                Ok((
                    self.push(out, c::Operation::OptionalRecordSome(value)),
                    c::Type::OptionalRecord(id),
                ))
            }
            ("enum_tag", [id, operand]) => {
                let id = usize::try_from(id.as_u64().ok_or("expected enum identity")?)
                    .map_err(|_| "enum identity overflow")?;
                let (value, ty) = self.expression(operand, frame, out)?;
                if ty != c::Type::Enum(c::EnumId(id)) {
                    return Err("functional enum discriminant nominal type mismatch".into());
                }
                Ok((
                    self.push(out, c::Operation::EnumDiscriminant(value)),
                    c::Type::UInt(c::UInt::U32),
                ))
            }
            ("vector_empty", [element]) => {
                let element: Element = serde_json::from_value(element.clone())
                    .map_err(|_| "unsupported vector element type")?;
                let element = element.core();
                Ok((
                    self.push(out, c::Operation::VectorEmpty(element)),
                    c::Type::Vector(element),
                ))
            }
            ("unit", []) => Ok((
                self.push(out, c::Operation::Literal(c::Value::Unit)),
                c::Type::Unit,
            )),
            (tag @ ("param" | "local"), [index]) => {
                let index = usize::try_from(index.as_u64().ok_or("expected value index")?)
                    .map_err(|_| "value index overflow")?;
                let index = if tag == "param" {
                    if index >= self.signature.len() {
                        return Err("unknown parameter".into());
                    }
                    index
                } else {
                    self.signature
                        .len()
                        .checked_add(index)
                        .ok_or("local index overflow")?
                };
                frame
                    .get(index)
                    .copied()
                    .ok_or_else(|| "out-of-scope scalar value".into())
            }
            ("signed_literal", [n]) if matches!(self.features, Features::GuardedRemainder) => {
                let value = n
                    .as_i64()
                    .and_then(|i| i32::try_from(i).ok())
                    .ok_or("expected signed i32 literal")?;
                Ok((
                    self.push(out, c::Operation::Literal(c::Value::I32(value))),
                    c::Type::I32,
                ))
            }
            ("signed_literal", [n])
                if matches!(self.features, Features::WordBits | Features::CheckedWords) =>
            {
                let value = n
                    .as_i64()
                    .and_then(|n| i32::try_from(n).ok())
                    .ok_or("expected i32 word literal")?;
                Ok((
                    self.push(out, c::Operation::Literal(c::Value::I32(value))),
                    c::Type::I32,
                ))
            }
            ("literal", [n]) => {
                let value = u32::try_from(n.as_u64().ok_or("expected u32 literal")?)
                    .map_err(|_| "u32 literal out of range")?;
                Ok((
                    self.push(
                        out,
                        c::Operation::Literal(c::Value::UInt {
                            ty: c::UInt::U32,
                            value: value.into(),
                        }),
                    ),
                    c::Type::UInt(c::UInt::U32),
                ))
            }
            ("byte_literal", [n]) => {
                let value = u8::try_from(n.as_u64().ok_or("expected u8 literal")?)
                    .map_err(|_| "u8 literal out of range")?;
                Ok((
                    self.push(
                        out,
                        c::Operation::Literal(c::Value::UInt {
                            ty: c::UInt::U8,
                            value: value.into(),
                        }),
                    ),
                    c::Type::UInt(c::UInt::U8),
                ))
            }
            ("str_literal", [bytes])
                if self.features.hosted() || matches!(self.features, Features::PromotedText) =>
            {
                let literal = str_literal(bytes)?;
                Ok((
                    self.push(out, c::Operation::Literal(c::Value::Str(literal.into()))),
                    c::Type::Str,
                ))
            }
            ("optional_u32_none", []) if self.features.hosted() => Ok((
                self.push(
                    out,
                    c::Operation::OptionNone(c::OptionPayload::UInt(c::UInt::U32)),
                ),
                c::Type::Option(c::OptionPayload::UInt(c::UInt::U32)),
            )),
            ("optional_u32_some", [payload]) if self.features.hosted() => {
                let (value, ty) = self.expression(payload, frame, out)?;
                if ty != c::Type::UInt(c::UInt::U32) {
                    return Err("functional optional u32 payload requires u32".into());
                }
                Ok((
                    self.push(out, c::Operation::OptionSome(value)),
                    c::Type::Option(c::OptionPayload::UInt(c::UInt::U32)),
                ))
            }
            ("byte_slice_len", [slice]) => {
                let (slice, ty) = self.expression(slice, frame, out)?;
                if ty != c::Type::ByteSlice {
                    return Err("byte slice length requires a byte slice".into());
                }
                Ok((
                    self.push(out, c::Operation::ByteSliceLength(slice)),
                    c::Type::UInt(c::UInt::Usize),
                ))
            }
            (op, [left, right])
                if matches!(self.features, Features::CheckedWords)
                    && crate::scalar_core::word_methods::Method::checked_binary(op).is_some() =>
            {
                self.checked_word(op, left, right, frame, out)
            }
            (
                op @ ("wrapping_add" | "wrapping_sub" | "wrapping_shl" | "wrapping_shr"),
                [left, right],
            ) => self.wrapping_word(op, left, right, frame, out),
            (op @ "wrapping_mul", [left, right]) if matches!(self.features, Features::WordBits) => {
                self.wrapping_word(op, left, right, frame, out)
            }
            (op @ ("bit_and" | "bit_or" | "bit_xor"), args @ [_, _])
            | (op @ "bit_not", args @ [_]) => self.word_bits(op, args, frame, out),
            ("cast", [target, value]) if matches!(self.features, Features::SignedCasts) => {
                let (value, source) = self.expression(value, frame, out)?;
                let target = signed_casts::target(source, target)?;
                let op = c::Numeric::Cast { value, target };
                Ok((self.push(out, c::Operation::Numeric(op)), target))
            }
            ("cast", [target, value]) => {
                let target = match target.as_str() {
                    Some("u8") => c::UInt::U8,
                    Some("u32") => c::UInt::U32,
                    Some("usize") => c::UInt::Usize,
                    _ => return Err("unsupported fixed unsigned cast target".into()),
                };
                let (value, source) = self.expression(value, frame, out)?;
                if target == c::UInt::Usize && source != c::Type::UInt(c::UInt::U32) {
                    return Err("Aeneas usize cast admission requires a u32 source".into());
                }
                if !matches!(source, c::Type::UInt(c::UInt::U8 | c::UInt::U32)) {
                    return Err("unsupported fixed unsigned cast source".into());
                }
                Ok((
                    self.push(out, c::Operation::Cast { value, target }),
                    c::Type::UInt(target),
                ))
            }
            ("boolean", [b]) => Ok((
                self.push(
                    out,
                    c::Operation::Literal(c::Value::Bool(b.as_bool().ok_or("expected Boolean")?)),
                ),
                c::Type::Bool,
            )),
            ("record", [id, fields]) => {
                let id = usize::try_from(id.as_u64().ok_or("expected record ID")?)
                    .map_err(|_| "record ID overflow")?;
                let layout = self.records.get(id).ok_or("unknown functional record")?;
                let fields = fields.as_array().ok_or("expected record fields")?;
                if fields.len() != layout.fields.len() {
                    return Err("functional record field count mismatch".into());
                }
                let fields = fields
                    .iter()
                    .map(|field| self.expression(field, frame, out).map(|v| v.0))
                    .collect::<Result<Vec<_>>>()?;
                let record = c::RecordId(id);
                Ok((
                    self.push(out, c::Operation::Record { record, fields }),
                    c::Type::Record(record),
                ))
            }
            ("field", [id, field, base]) => {
                let id = usize::try_from(id.as_u64().ok_or("expected record ID")?)
                    .map_err(|_| "record ID overflow")?;
                let field = usize::try_from(field.as_u64().ok_or("expected field index")?)
                    .map_err(|_| "field index overflow")?;
                let ty = self
                    .records
                    .get(id)
                    .and_then(|layout| layout.fields.get(field))
                    .ok_or("unknown functional record field")?
                    .ty;
                let (record, base_type) = self.expression(base, frame, out)?;
                let id = c::RecordId(id);
                let (operation, result) = match base_type {
                    c::Type::Record(actual) if actual == id => {
                        (c::Operation::RecordField { record, field }, ty)
                    }
                    c::Type::WireRecord(actual) if actual == id => {
                        let capability = *self
                            .wire_fields
                            .get(&(id, field))
                            .ok_or("unapproved functional wire record projection")?;
                        let result = crate::scalar_core::wire_field_type(ty)
                            .ok_or("unsupported functional wire record field")?;
                        (
                            c::Operation::HostCall {
                                capability,
                                arguments: vec![record],
                            },
                            result,
                        )
                    }
                    _ => return Err("functional projection nominal type mismatch".into()),
                };
                Ok((self.push(out, operation), result))
            }
            ("vector_length", [element, vector]) => {
                let element: Element = serde_json::from_value(element.clone())
                    .map_err(|_| "unsupported vector length element type")?;
                let (vector, actual) = self.expression(vector, frame, out)?;
                let operation = match (element.core(), actual) {
                    (expected, c::Type::Vector(actual)) if expected == actual => {
                        c::Operation::VectorLength(vector)
                    }
                    (c::VectorElement::Record(expected), c::Type::WireVector(actual))
                        if expected == actual =>
                    {
                        c::Operation::WireVectorLength(vector)
                    }
                    _ => return Err("functional vector length element type mismatch".into()),
                };
                Ok((self.push(out, operation), c::Type::UInt(c::UInt::Usize)))
            }
            ("none", [payload])
                if matches!(self.features, Features::HostedValues)
                    && payload == &serde_json::json!({"option":"string"}) =>
            {
                let ty = c::OptionPayload::OptionalString;
                Ok((
                    self.push(out, c::Operation::OptionNone(ty)),
                    c::Type::Option(ty),
                ))
            }
            ("some", [value]) if matches!(self.features, Features::HostedValues) => {
                let (value, ty) = self.expression(value, frame, out)?;
                if ty != c::Type::Option(c::OptionPayload::String) {
                    return Err("optional query requires original text reply".into());
                }
                Ok((
                    self.push(out, c::Operation::OptionSome(value)),
                    c::Type::Option(c::OptionPayload::OptionalString),
                ))
            }
            ("none", [payload]) if self.features.is_scalar() => {
                let payload = match (self.features, payload.as_str()) {
                    (Features::OptionValues, Some("string")) => OptionPayload::String,
                    (Features::OptionValues, Some("i32")) => OptionPayload::I32,
                    (Features::WordOutputs | Features::TaggedResults, _) => {
                        let Scalar::Record { record } = serde_json::from_value(payload.clone())
                            .map_err(|_| "expected absent payload slot")?
                        else {
                            return Err("expected absent payload slot".into());
                        };
                        OptionPayload::Record(record)
                    }
                    _ => serde_json::from_value(payload.clone())
                        .map_err(|_| "unsupported option payload")?,
                }
                .core();
                Ok((
                    self.push(out, c::Operation::OptionNone(payload)),
                    c::Type::Option(payload),
                ))
            }
            ("some", [value]) if self.features.is_scalar() => {
                let (value, ty) = self.expression(value, frame, out)?;
                let payload = match ty {
                    c::Type::Record(id)
                        if matches!(
                            self.features,
                            Features::WordOutputs | Features::TaggedResults
                        ) =>
                    {
                        c::OptionPayload::Record(id)
                    }
                    c::Type::I32 | c::Type::String
                        if matches!(self.features, Features::OptionValues) =>
                    {
                        c::OptionPayload::of(ty).ok_or("unsupported option payload")?
                    }
                    c::Type::UInt(c::UInt::U32 | c::UInt::U8) | c::Type::Bool => {
                        c::OptionPayload::of(ty).ok_or("unsupported option payload")?
                    }
                    _ => return Err("unsupported option payload".into()),
                };
                Ok((
                    self.push(out, c::Operation::OptionSome(value)),
                    c::Type::Option(payload),
                ))
            }
            (tag @ ("result_ok" | "result_err"), [other, value])
                if matches!(
                    self.features,
                    Features::ScalarResults(_) | Features::TaggedResults
                ) =>
            {
                let (payload, ty) = self.expression(value, frame, out)?;
                let (layout, arm, packed) = if let Features::ScalarResults(pack) = self.features {
                    scalar_results::constructor(tag, other, ty, pack)?
                } else {
                    let (layout, arm) = tagged_results::constructor(tag, other, ty)?;
                    (layout, arm, None)
                };
                let payload = if let Some(function) = packed {
                    self.push(
                        out,
                        c::Operation::Call {
                            function,
                            arguments: vec![payload],
                        },
                    )
                } else {
                    payload
                };
                Ok((
                    self.push(
                        out,
                        c::Operation::Result {
                            layout,
                            arm,
                            payload,
                        },
                    ),
                    c::Type::Result(layout),
                ))
            }
            (tag @ ("result_ok" | "result_err"), [other, value])
                if matches!(self.features, Features::Scalar) =>
            {
                let other: ResultSide = serde_json::from_value(other.clone())
                    .map_err(|_| "unsupported result payload")?;
                let (value, ty) = self.expression(value, frame, out)?;
                let payload = match ty {
                    c::Type::UInt(c::UInt::U32 | c::UInt::U8) | c::Type::Bool => {
                        c::OptionPayload::of(ty).ok_or("unsupported result payload")?
                    }
                    c::Type::Unit => c::OptionPayload::Unit,
                    c::Type::Enum(id) => c::OptionPayload::Enum(id),
                    _ => return Err("unsupported result payload".into()),
                };
                let (arm, ok, err) = if tag == "result_ok" {
                    (c::ResultArm::Ok, payload, other.core())
                } else {
                    (c::ResultArm::Err, other.core(), payload)
                };
                let layout =
                    c::ResultType::new(c::ResultPayload::Value(ok), c::ResultPayload::Value(err));
                Ok((
                    self.push(
                        out,
                        c::Operation::Result {
                            layout,
                            arm,
                            payload: value,
                        },
                    ),
                    c::Type::Result(layout),
                ))
            }
            ("not", [a]) => {
                let (value, _) = self.expression(a, frame, out)?;
                Ok((self.push(out, c::Operation::Not(value)), c::Type::Bool))
            }
            (
                tag @ ("equal" | "different" | "less" | "greater" | "less_equal" | "greater_equal"),
                [a, b],
            ) => {
                let (left, left_type) = self.expression(a, frame, out)?;
                let (right, _) = self.expression(b, frame, out)?;
                let op = match tag {
                    "equal" => c::Comparison::Equal,
                    "different" => c::Comparison::NotEqual,
                    "less" => c::Comparison::Less,
                    "greater" => c::Comparison::Greater,
                    "less_equal" => c::Comparison::LessEqual,
                    _ => c::Comparison::GreaterEqual,
                };
                let ty = left_type;
                Ok((
                    self.push(
                        out,
                        c::Operation::Compare {
                            ty,
                            op,
                            left,
                            right,
                        },
                    ),
                    c::Type::Bool,
                ))
            }
            _ => Err("unsupported scalar expression".into()),
        }
    }
    fn reserve_block(&mut self, types: &[c::Type]) -> Result<(usize, Vec<(c::ValueId, c::Type)>)> {
        self.budget = self
            .budget
            .checked_sub(1)
            .ok_or("functional block budget exceeded")?;
        let index = self.blocks.len();
        self.blocks.push(None);
        let frame = types.iter().map(|ty| (self.fresh(), *ty)).collect();
        Ok((index, frame))
    }
    fn block(&mut self, t: &Value, types: &[c::Type], mode: Mode) -> Result<usize> {
        let (index, frame) = self.reserve_block(types)?;
        self.fill(index, t, frame, mode)?;
        Ok(index)
    }
    fn enum_match_chain(
        &mut self,
        discriminant: c::ValueId,
        arms: &[(u32, &Value)],
        frame: &[(c::ValueId, c::Type)],
        mode: Mode,
        out: &mut Vec<c::Instruction>,
    ) -> Result<c::Terminator> {
        let (&(tag, body), remaining) = arms
            .split_first()
            .ok_or("expected nonempty Aeneas enum match")?;
        let arguments: Vec<_> = frame.iter().map(|value| value.0).collect();
        let mut types: Vec<_> = frame.iter().map(|value| value.1).collect();
        let yes = c::Edge {
            target: c::BlockId(self.block(body, &types, mode)?),
            arguments,
        };
        // The inventory already covers every inhabitant of this exact enum.
        if remaining.is_empty() {
            return Ok(c::Terminator::Jump(yes));
        }
        let word = c::Type::UInt(c::UInt::U32);
        let expected = self.push(
            out,
            c::Operation::Literal(c::Value::UInt {
                ty: c::UInt::U32,
                value: tag.into(),
            }),
        );
        let condition = self.push(
            out,
            c::Operation::Compare {
                ty: word,
                op: c::Comparison::Equal,
                left: discriminant,
                right: expected,
            },
        );
        types.push(word);
        let (next, next_frame) = self.reserve_block(&types)?;
        let (next_discriminant, lexical_frame) = next_frame
            .split_last()
            .ok_or("missing enum match discriminator")?;
        let mut instructions = vec![];
        let terminator = self.enum_match_chain(
            next_discriminant.0,
            remaining,
            lexical_frame,
            mode,
            &mut instructions,
        )?;
        self.blocks[next] = Some(c::Block {
            parameters: next_frame,
            instructions,
            terminator,
        });
        let mut arguments = yes.arguments.clone();
        arguments.push(discriminant);
        let no = c::Edge {
            target: c::BlockId(next),
            arguments,
        };
        Ok(c::Terminator::Branch { condition, yes, no })
    }
    fn finish_value(
        &mut self,
        index: usize,
        value: c::ValueId,
        frame: &[(c::ValueId, c::Type)],
        exit: Exit,
    ) -> c::Terminator {
        match exit {
            Exit::Return => c::Terminator::Return(value),
            Exit::Join { slot, captured } => {
                self.joins[slot].push(index);
                let mut arguments: Vec<_> = frame[..captured].iter().map(|v| v.0).collect();
                arguments.push(value);
                c::Terminator::Jump(c::Edge {
                    target: c::BlockId(usize::MAX),
                    arguments,
                })
            }
        }
    }
    fn finish_wire_value(
        &mut self,
        index: usize,
        value: c::ValueId,
        frame: &[(c::ValueId, c::Type)],
        exit: Exit,
        ty: c::Type,
    ) -> Result<c::Terminator> {
        let Exit::Join { slot, .. } = exit else {
            return Err("functional wire values cannot leave their producing function".into());
        };
        if self
            .wire_results
            .insert(slot, ty)
            .is_some_and(|old| old != ty)
        {
            return Err("functional wire join layout mismatch".into());
        }
        Ok(self.finish_value(index, value, frame, exit))
    }

    fn payload_edge(
        &mut self,
        frame: &[(c::ValueId, c::Type)],
        payload: c::Type,
        arm: &Value,
        mode: Mode,
    ) -> Result<c::Edge> {
        let mut types: Vec<_> = frame.iter().map(|v| v.1).collect();
        types.push(payload);
        let target = self.block(arm, &types, mode)?;
        // Aeneas adds the payload after the captured locals. Core sends it first.
        self.blocks[target]
            .as_mut()
            .ok_or("unfinished payload branch")?
            .parameters
            .rotate_right(1);
        Ok(c::Edge {
            target: c::BlockId(target),
            arguments: frame.iter().map(|v| v.0).collect(),
        })
    }

    fn optional_edges(
        &mut self,
        frame: &[(c::ValueId, c::Type)],
        payload: c::Type,
        present: &Value,
        absent: &Value,
        mode: Mode,
    ) -> Result<(c::Edge, c::Edge)> {
        let types: Vec<_> = frame.iter().map(|v| v.1).collect();
        let none = c::Edge {
            target: c::BlockId(self.block(absent, &types, mode)?),
            arguments: frame.iter().map(|v| v.0).collect(),
        };
        let some = self.payload_edge(frame, payload, present, mode)?;
        Ok((some, none))
    }

    fn fill(
        &mut self,
        index: usize,
        t: &Value,
        frame: Vec<(c::ValueId, c::Type)>,
        mode: Mode,
    ) -> Result<()> {
        let mut out = vec![];
        let terminator = match parts(t)? {
            ("word_array_get", [items, subscript])
                if matches!(self.features, Features::BoundScalar | Features::StaticText) =>
            {
                let exit = mode.value()?;
                let items = items
                    .as_array()
                    .filter(|xs| (1..=256).contains(&xs.len()))
                    .ok_or("expected 1 to 256 private u32 array elements")?;
                let mut values = Vec::with_capacity(items.len());
                for item in items {
                    if !matches!(parts(item)?, ("literal" | "param" | "local", [_])) {
                        return Err("expected a literal, parameter or local array element".into());
                    }
                    let (value, ty) = self.expression(item, &frame, &mut out)?;
                    if ty != c::Type::UInt(c::UInt::U32) {
                        return Err("fixed array element must be u32".into());
                    }
                    values.push(value);
                }
                let array = self.push(
                    &mut out,
                    c::Operation::Array {
                        element: c::UInt::U32,
                        values,
                    },
                );
                let (subscript, ty) = self.expression(subscript, &frame, &mut out)?;
                if ty != c::Type::UInt(c::UInt::Usize) {
                    return Err("fixed array index must be usize".into());
                }
                let value = self.push(
                    &mut out,
                    c::Operation::ArrayGet {
                        array,
                        index: subscript,
                    },
                );
                self.finish_value(index, value, &frame, exit)
            }
            ("byte_slice_get", [slice, subscript]) => {
                let exit = mode.value()?;
                let (slice, slice_type) = self.expression(slice, &frame, &mut out)?;
                let (index_value, index_type) = self.expression(subscript, &frame, &mut out)?;
                if slice_type != c::Type::ByteSlice || index_type != c::Type::UInt(c::UInt::Usize) {
                    return Err("byte slice read requires byte slice and usize index".into());
                }
                let value = self.push(
                    &mut out,
                    c::Operation::ByteSliceGet {
                        slice,
                        index: index_value,
                    },
                );
                self.finish_value(index, value, &frame, exit)
            }
            ("vector_append", [element, vector, item])
                if matches!(
                    self.features,
                    Features::RenderReplay
                        | Features::FreshVectors
                        | Features::LiveUpdates
                        | Features::HostedValues
                ) =>
            {
                let exit = mode.value()?;
                let element = if matches!(self.features, Features::LiveUpdates) && element == "i32"
                {
                    c::VectorElement::I32
                } else {
                    render_replay::parse_element(element)?
                };
                let first_operand = out.len();
                let (vector, vector_type) = self.expression(vector, &frame, &mut out)?;
                let (value, value_type) = self.expression(item, &frame, &mut out)?;
                if out[first_operand..]
                    .iter()
                    .any(|instruction| !match self.features {
                        Features::LiveUpdates => {
                            matches!(element, c::VectorElement::Record(_))
                                && matches!(
                                    instruction.operation,
                                    c::Operation::Record { .. }
                                        | c::Operation::Literal(
                                            c::Value::UInt {
                                                ty: c::UInt::U32,
                                                ..
                                            } | c::Value::Bool(_)
                                        )
                                )
                        }
                        Features::HostedValues => matches!(
                            instruction.operation,
                            c::Operation::VectorEmpty(c::VectorElement::UInt(c::UInt::U32))
                        ),
                        Features::FreshVectors => matches!(
                            instruction.operation,
                            c::Operation::VectorEmpty(_) | c::Operation::Record { .. }
                        ),
                        _ => matches!(
                            instruction.operation,
                            c::Operation::Record { .. } | c::Operation::RecordField { .. }
                        ),
                    })
                {
                    return Err("functional render append operands require owned evaluation".into());
                }
                if vector_type != c::Type::Vector(element) || value_type != element.ty() {
                    return Err("functional vector append element type mismatch".into());
                }
                let result = self.push(&mut out, c::Operation::VectorAppend { vector, value });
                self.finish_value(index, result, &frame, exit)
            }
            ("vector_index", [element, vector, subscript]) => {
                let exit = mode.value()?;
                let element = if matches!(self.features, Features::LiveReads) && element == "i32" {
                    Element::Named(ElementPrimitive::I32)
                } else if matches!(self.features, Features::LiveReads) && element == "f64" {
                    Element::Named(ElementPrimitive::F64)
                } else {
                    serde_json::from_value(element.clone())
                        .map_err(|_| "unsupported vector index element type")?
                };
                let (vector, actual) = self.expression(vector, &frame, &mut out)?;
                let (index_value, index_type) = self.expression(subscript, &frame, &mut out)?;
                if index_type != c::Type::UInt(c::UInt::Usize) {
                    return Err("functional vector index requires usize".into());
                }
                match (element.core(), actual) {
                    (expected, c::Type::Vector(actual)) if expected == actual => {
                        let value = self.push(
                            &mut out,
                            c::Operation::VectorIndex {
                                vector,
                                index: index_value,
                            },
                        );
                        self.finish_value(index, value, &frame, exit)
                    }
                    (c::VectorElement::Record(expected), c::Type::WireVector(actual))
                        if expected == actual =>
                    {
                        let value = self.push(
                            &mut out,
                            c::Operation::WireVectorIndex {
                                vector,
                                index: index_value,
                            },
                        );
                        self.finish_wire_value(
                            index,
                            value,
                            &frame,
                            exit,
                            c::Type::WireRecord(actual),
                        )?
                    }
                    _ => return Err("functional vector index element type mismatch".into()),
                }
            }
            ("ret", [a]) => {
                let exit = mode.value()?;
                let (value, ty) = self.expression(a, &frame, &mut out)?;
                if matches!(
                    ty,
                    c::Type::WireRecord(_)
                        | c::Type::OptionalWireRecord(_)
                        | c::Type::WireVector(_)
                ) {
                    self.finish_wire_value(index, value, &frame, exit, ty)?
                } else {
                    self.finish_value(index, value, &frame, exit)
                }
            }
            ("done", [a]) => {
                let Mode::Step(id) = mode else {
                    return Err("done outside functional loop step".into());
                };
                let exit = self.loops[id].done;
                let expected = self.loops[id].result;
                let (value, actual) = self.expression(a, &frame, &mut out)?;
                if actual != expected {
                    return Err("functional loop result type mismatch".into());
                }
                self.finish_value(index, value, &frame, exit)
            }
            ("continue", [values]) => {
                let Mode::Step(id) = mode else {
                    return Err("continue outside functional loop step".into());
                };
                let LoopInfo {
                    header,
                    captured,
                    state_types,
                    ..
                } = &self.loops[id];
                let (header, captured, state_types) = (*header, *captured, state_types.clone());
                let values = values.as_array().ok_or("expected continuation operands")?;
                if values.len() != state_types.len() {
                    return Err("functional continuation arity mismatch".into());
                }
                let mut arguments: Vec<_> = frame[..captured].iter().map(|v| v.0).collect();
                for (value, expected) in values.iter().zip(state_types) {
                    let (value, actual) = self.expression(value, &frame, &mut out)?;
                    if actual != expected {
                        return Err("functional continuation type mismatch".into());
                    }
                    arguments.push(value);
                }
                c::Terminator::Jump(c::Edge {
                    target: c::BlockId(header),
                    arguments,
                })
            }
            (kind @ ("signed_rem" | "try_signed_rem"), [a, b])
                if matches!(self.features, Features::GuardedRemainder) =>
            {
                let exit = mode.value()?;
                let (left, _) = self.expression(a, &frame, &mut out)?;
                let (right, _) = self.expression(b, &frame, &mut out)?;
                let op = c::Arithmetic::Rem;
                let numeric = if kind == "try_signed_rem" {
                    c::Numeric::TryI32 { op, left, right }
                } else {
                    c::Numeric::CheckedI32 { op, left, right }
                };
                let result = self.push(&mut out, c::Operation::Numeric(numeric));
                self.finish_value(index, result, &frame, exit)
            }
            ("negate", [a]) if matches!(self.features, Features::WordBits) => {
                let exit = mode.value()?;
                let (right, ty) = self.expression(a, &frame, &mut out)?;
                if ty != c::Type::I32 {
                    return Err("checked negation requires i32".into());
                }
                // Match LLBC's fallible zero subtraction. On MIN the
                // current block traps before a following shift can run.
                let left = self.push(&mut out, c::Operation::Literal(c::Value::I32(0)));
                let op = c::Numeric::CheckedI32 {
                    op: c::Arithmetic::Sub,
                    left,
                    right,
                };
                let result = self.push(&mut out, c::Operation::Numeric(op));
                self.finish_value(index, result, &frame, exit)
            }
            (tag @ ("u8_add" | "u8_sub" | "u8_mul" | "u8_div" | "u8_rem"), [a, b])
                if matches!(self.features, Features::Scalar | Features::BoundScalar) =>
            {
                let exit = mode.value()?;
                let (left, lhs) = self.expression(a, &frame, &mut out)?;
                let (right, rhs) = self.expression(b, &frame, &mut out)?;
                // The witness distinguishes ByteOp from ordinary word arithmetic.
                if lhs != c::Type::UInt(c::UInt::U8) || rhs != lhs {
                    return Err("expected two u8 operands for checked byte arithmetic".into());
                }
                let result = self.push(
                    &mut out,
                    c::Operation::Binary {
                        ty: c::UInt::U8,
                        op: match tag {
                            "u8_add" => c::Arithmetic::Add,
                            "u8_sub" => c::Arithmetic::Sub,
                            "u8_mul" => c::Arithmetic::Mul,
                            "u8_div" => c::Arithmetic::Div,
                            "u8_rem" => c::Arithmetic::Rem,
                            _ => return Err("unknown byte arithmetic operator".into()),
                        },
                        overflow: c::Overflow::Checked,
                        left,
                        right,
                    },
                );
                self.finish_value(index, result, &frame, exit)
            }
            (tag @ ("shl" | "shr"), [a, b]) => {
                let exit = mode.value()?;
                let (left, ty) = self.expression(a, &frame, &mut out)?;
                let (right, count) = self.expression(b, &frame, &mut out)?;
                let shift = word_bits::shift(self.features, tag, left, ty, right, count)?;
                let result = self.push(&mut out, shift);
                self.finish_value(index, result, &frame, exit)
            }
            (tag @ ("add" | "sub" | "mul" | "div" | "rem"), [a, b])
                if matches!(tag, "add" | "sub") || matches!(self.features, Features::WordBits) =>
            {
                let exit = mode.value()?;
                let (left, left_type) = self.expression(a, &frame, &mut out)?;
                let (right, right_type) = self.expression(b, &frame, &mut out)?;
                let op = match tag {
                    "add" => c::Arithmetic::Add,
                    "sub" => c::Arithmetic::Sub,
                    "mul" => c::Arithmetic::Mul,
                    "div" => c::Arithmetic::Div,
                    "rem" => c::Arithmetic::Rem,
                    _ => return Err("unknown scalar arithmetic operator".into()),
                };
                let operation = match (left_type, right_type) {
                    (c::Type::I32, c::Type::I32)
                        if matches!(self.features, Features::WordBits) && tag != "rem" =>
                    {
                        c::Operation::Numeric(c::Numeric::CheckedI32 { op, left, right })
                    }
                    (c::Type::UInt(c::UInt::U32), c::Type::UInt(c::UInt::U32)) => {
                        c::Operation::Binary {
                            ty: c::UInt::U32,
                            op,
                            overflow: c::Overflow::Checked,
                            left,
                            right,
                        }
                    }
                    _ => return Err("incompatible checked arithmetic operands".into()),
                };
                let result = self.push(&mut out, operation);
                self.finish_value(index, result, &frame, exit)
            }
            ("str_replace", [pattern, replacement, receiver])
                if matches!(self.features, Features::BoundText) =>
            {
                let exit = mode.value()?;
                let (text, ty) = self.expression(receiver, &frame, &mut out)?;
                if ty != c::Type::Str {
                    return Err("expected a borrowed replacement receiver".into());
                }
                let literal = |node: &Value| -> Result<c::Operation> {
                    let ("str_literal", [bytes]) = parts(node)? else {
                        return Err("expected literal replacement operands".into());
                    };
                    Ok(c::Operation::Literal(c::Value::Str(
                        str_literal(bytes)?.into(),
                    )))
                };
                // Charon loads the replacement before the pattern. Keep the
                // operation in Rust argument order and preserve both values.
                let replacement = self.push(&mut out, literal(replacement)?);
                let pattern = self.push(&mut out, literal(pattern)?);
                let op = c::Operation::StrReplace {
                    text,
                    pattern,
                    replacement,
                };
                let result = self.push(&mut out, op);
                self.finish_value(index, result, &frame, exit)
            }
            (
                tag @ ("str_is_empty" | "string_from_str" | "str_trim" | "string_as_str"),
                [operand],
            ) => {
                let exit = mode.value()?;
                let (value, ty) = self.expression(operand, &frame, &mut out)?;
                let expected = if tag == "string_as_str" {
                    c::Type::String
                } else {
                    c::Type::Str
                };
                if ty != expected {
                    return Err(if tag == "string_as_str" {
                        "functional String view requires String".into()
                    } else {
                        "functional borrowed text operation requires Str".into()
                    });
                }
                let operation = match tag {
                    "string_as_str" => c::Operation::StringAsStr(value),
                    "str_is_empty" => c::Operation::StrIsEmpty(value),
                    "string_from_str" => c::Operation::StringFromStr(value),
                    _ => c::Operation::StrTrim(value),
                };
                let result = self.push(&mut out, operation);
                self.finish_value(index, result, &frame, exit)
            }
            ("call", [name, arguments]) => {
                let exit = mode.value()?;
                let name = name.as_str().ok_or("expected functional callee name")?;
                let arguments = arguments
                    .as_array()
                    .ok_or("expected functional call arguments")?
                    .iter()
                    .map(|argument| {
                        self.expression(argument, &frame, &mut out)
                            .map(|value| value.0)
                    })
                    .collect::<Result<Vec<_>>>()?;
                let operation = if let Some(host) = self.hosts.get(name) {
                    c::Operation::HostCall {
                        capability: host.capability,
                        arguments,
                    }
                } else {
                    let &(function, _) = self.calls.get(name).ok_or("unknown functional callee")?;
                    c::Operation::Call {
                        function,
                        arguments,
                    }
                };
                let raw = self.push(&mut out, operation);
                // A void import can return an arbitrary JS value. Keep the call
                // and any throw, then materialize Rust unit without observing
                // the reply. The static text ABI is the only new selection.
                let result = if matches!(self.features, Features::StaticText)
                    && self
                        .hosts
                        .get(name)
                        .is_some_and(|h| h.result == c::Type::Unit)
                {
                    self.push(&mut out, c::Operation::Literal(c::Value::Unit))
                } else {
                    raw
                };
                if let Some(host) = self.hosts.get(name)
                    && matches!(host.result, c::Type::OptionalWireRecord(_))
                {
                    self.finish_wire_value(index, result, &frame, exit, host.result)?
                } else {
                    self.finish_value(index, result, &frame, exit)
                }
            }
            ("panic" | "assert_fail", []) => c::Terminator::Trap(c::Trap::Explicit),
            ("match_option", [subject, no, yes])
                if self.features.is_scalar()
                    || matches!(
                        self.features,
                        Features::HostedValues | Features::GuardedRemainder
                    ) =>
            {
                let (option, ty) = self.expression(subject, &frame, &mut out)?;
                let c::Type::Option(payload) = ty else {
                    return Err("option match requires an option subject".into());
                };
                let mut types: Vec<_> = frame.iter().map(|v| v.1).collect();
                let arguments: Vec<_> = frame.iter().map(|v| v.0).collect();
                let none = c::Edge {
                    target: c::BlockId(self.block(no, &types, mode)?),
                    arguments: arguments.clone(),
                };
                // Core passes the payload first; the some arm sees it as its
                // next local, so a parameter-only block reorders the frame.
                types.push(payload.ty());
                let arm = self.block(yes, &types, mode)?;
                self.budget = self
                    .budget
                    .checked_sub(1)
                    .ok_or("functional block budget exceeded")?;
                let payload_value = self.fresh();
                let mut parameters = vec![(payload_value, payload.ty())];
                parameters.extend(frame.iter().map(|v| (self.fresh(), v.1)));
                let mut forwarded: Vec<_> = parameters[1..].iter().map(|v| v.0).collect();
                forwarded.push(payload_value);
                let reorder = self.blocks.len();
                self.blocks.push(Some(c::Block {
                    parameters,
                    instructions: vec![],
                    terminator: c::Terminator::Jump(c::Edge {
                        target: c::BlockId(arm),
                        arguments: forwarded,
                    }),
                }));
                let some = c::Edge {
                    target: c::BlockId(reorder),
                    arguments,
                };
                c::Terminator::MatchOptionalRecord { option, some, none }
            }
            ("match_result", [subject, yes, no])
                if matches!(self.features, Features::ScalarResults(_)) =>
            {
                let (result, ty) = self.expression(subject, &frame, &mut out)?;
                let layout = scalar_results::word_result();
                if ty != c::Type::Result(layout) {
                    return Err("expected word Result subject".into());
                }
                let ok = self.payload_edge(&frame, layout.payload(c::ResultArm::Ok), yes, mode)?;
                let err = self.payload_edge(&frame, layout.payload(c::ResultArm::Err), no, mode)?;
                c::Terminator::MatchResult { result, ok, err }
            }
            ("match_result", [subject, ok, err])
                if matches!(self.features, Features::Scalar | Features::TaggedResults) =>
            {
                let (result, ty) = self.expression(subject, &frame, &mut out)?;
                let c::Type::Result(layout) = ty else {
                    return Err("result match requires a result subject".into());
                };
                // Core passes the payload first; each arm sees it as its next
                // local, so a parameter-only block reorders the frame.
                let mut edges = Vec::with_capacity(2);
                for (arm, side) in [(ok, c::ResultArm::Ok), (err, c::ResultArm::Err)] {
                    let payload = layout.payload(side);
                    let mut types: Vec<_> = frame.iter().map(|v| v.1).collect();
                    types.push(payload);
                    let target = self.block(arm, &types, mode)?;
                    self.budget = self
                        .budget
                        .checked_sub(1)
                        .ok_or("functional block budget exceeded")?;
                    let payload_value = self.fresh();
                    let mut parameters = vec![(payload_value, payload)];
                    parameters.extend(frame.iter().map(|v| (self.fresh(), v.1)));
                    let mut forwarded: Vec<_> = parameters[1..].iter().map(|v| v.0).collect();
                    forwarded.push(payload_value);
                    let reorder = self.blocks.len();
                    self.blocks.push(Some(c::Block {
                        parameters,
                        instructions: vec![],
                        terminator: c::Terminator::Jump(c::Edge {
                            target: c::BlockId(target),
                            arguments: forwarded,
                        }),
                    }));
                    edges.push(c::Edge {
                        target: c::BlockId(reorder),
                        arguments: frame.iter().map(|v| v.0).collect(),
                    });
                }
                let err = edges.pop().expect("two result arms");
                let ok = edges.pop().expect("two result arms");
                c::Terminator::MatchResult { result, ok, err }
            }
            ("branch", [condition, y, n]) => {
                let (condition, _) = self.expression(condition, &frame, &mut out)?;
                let types: Vec<_> = frame.iter().map(|v| v.1).collect();
                let arguments: Vec<_> = frame.iter().map(|v| v.0).collect();
                let yes = c::Edge {
                    target: c::BlockId(self.block(y, &types, mode)?),
                    arguments: arguments.clone(),
                };
                let no = c::Edge {
                    target: c::BlockId(self.block(n, &types, mode)?),
                    arguments,
                };
                c::Terminator::Branch { condition, yes, no }
            }
            ("match_enum_result", [id, tags, subject, ok, err])
                if matches!(self.features, Features::EnumResults) =>
            {
                self.match_enum_result((id, tags, subject), (ok, err), &frame, &mut out, mode)?
            }
            ("match_enum", [layout, subject, arms])
                if self.features.hosted()
                    || backend_js::COMPACT_CONTROL
                    || matches!(self.features, Features::EnumResults) =>
            {
                let id = usize::try_from(layout.as_u64().ok_or("expected enum identity")?)
                    .map_err(|_| "enum identity overflow")?;
                let layout = self
                    .enums
                    .get(id)
                    .ok_or("unknown Aeneas enum match layout")?;
                let arms = enum_match_arms(arms)?;
                let declared: BTreeSet<_> = layout.discriminants.iter().copied().collect();
                if declared.is_empty() || declared.len() != layout.discriminants.len() {
                    return Err("invalid Aeneas enum match inventory".into());
                }
                let mut selected = BTreeSet::new();
                for (tag, _) in &arms {
                    if !declared.contains(tag) {
                        return Err("unknown Aeneas enum match tag".into());
                    }
                    if !selected.insert(*tag) {
                        return Err("duplicate Aeneas enum match tag".into());
                    }
                }
                if selected.len() != declared.len() {
                    return Err("nonexhaustive Aeneas enum match".into());
                }
                let (subject, ty) = self.expression(subject, &frame, &mut out)?;
                if ty != c::Type::Enum(c::EnumId(id)) {
                    return Err("Aeneas enum match nominal type mismatch".into());
                }
                let discriminant = self.push(&mut out, c::Operation::EnumDiscriminant(subject));
                self.enum_match_chain(discriminant, &arms, &frame, mode, &mut out)?
            }
            ("match_optional_record", [id, field_types, subject, present, absent]) => {
                let id = usize::try_from(id.as_u64().ok_or("expected optional record ID")?)
                    .map_err(|_| "optional record ID overflow")?;
                let id = c::RecordId(id);
                if !wire_shapes::optional_fields(field_types, id, self.records, 8) {
                    return Err("functional optional record layout mismatch".into());
                }
                let (option, option_type) = self.expression(subject, &frame, &mut out)?;
                let payload = match option_type {
                    c::Type::OptionalRecord(actual) if id == actual => c::Type::Record(id),
                    c::Type::OptionalWireRecord(actual) if id == actual => c::Type::WireRecord(id),
                    _ => return Err("functional optional record nominal type mismatch".into()),
                };
                let (some, none) = self.optional_edges(&frame, payload, present, absent, mode)?;
                c::Terminator::MatchOptionalRecord { option, some, none }
            }
            ("match_optional_u32", [subject, present, absent]) if self.features.hosted() => {
                let (option, ty) = self.expression(subject, &frame, &mut out)?;
                if ty != c::Type::Option(c::OptionPayload::UInt(c::UInt::U32)) {
                    return Err("functional optional u32 match requires Option<u32>".into());
                }
                let (some, none) = self.optional_edges(
                    &frame,
                    c::Type::UInt(c::UInt::U32),
                    present,
                    absent,
                    mode,
                )?;
                c::Terminator::MatchOptionalRecord { option, some, none }
            }
            ("bind", [ty, value, body]) => {
                let ty: Scalar = if matches!(self.features, Features::CheckedWords) {
                    checked_words::ty(ty)?
                } else if matches!(self.features, Features::EnumResults) {
                    enum_results::ty(ty)?
                } else if matches!(self.features, Features::TaggedResults)
                    && ty.get("result").is_some()
                {
                    Scalar::DataResult(tagged_results::result(ty)?)
                } else if matches!(self.features, Features::ScalarResults(_))
                    && *ty == serde_json::json!({"result":["u32","u32"]})
                {
                    Scalar::DataResult(scalar_results::word_result())
                } else if matches!(self.features, Features::WordBits) && ty == "i32" {
                    Scalar::Named(Primitive::I32)
                } else if matches!(self.features, Features::GuardedRemainder)
                    && ty == &serde_json::json!({"option":"i32"})
                {
                    Scalar::Option {
                        option: OptionPayload::I32,
                    }
                } else if matches!(self.features, Features::HostedValues)
                    && ty == &serde_json::json!({"option":"string"})
                {
                    Scalar::Option {
                        option: OptionPayload::String,
                    }
                } else {
                    serde_json::from_value(ty.clone()).map_err(|_| "unsupported bind type")?
                };
                if !self.features.hosted() && ty.is_private_optional_word() {
                    return Err("unsupported bind type".into());
                }
                let slot = self.joins.len();
                self.joins.push(vec![]);
                let captured = frame.len();
                let mut types: Vec<_> = frame.iter().map(|v| v.1).collect();
                self.fill(
                    index,
                    value,
                    frame,
                    Mode::Value(Exit::Join { slot, captured }),
                )?;
                let ty = ty.core();
                let carrier = match self.wire_results.remove(&slot) {
                    None => ty,
                    Some(wire) => {
                        let matches = match (ty, wire) {
                            (c::Type::Record(a), c::Type::WireRecord(b))
                            | (c::Type::OptionalRecord(a), c::Type::OptionalWireRecord(b)) => {
                                a == b
                            }
                            (
                                c::Type::Vector(c::VectorElement::Record(a)),
                                c::Type::WireVector(b),
                            ) => a == b,
                            _ => false,
                        };
                        if !matches {
                            return Err("functional wire bind layout mismatch".into());
                        }
                        wire
                    }
                };
                types.push(carrier);
                let target = self.block(body, &types, mode)?;
                for block in self.joins[slot].clone() {
                    let c::Terminator::Jump(edge) = &mut self.blocks[block]
                        .as_mut()
                        .ok_or("unfinished bind predecessor")?
                        .terminator
                    else {
                        return Err("invalid bind predecessor".into());
                    };
                    edge.target = c::BlockId(target);
                }
                return Ok(());
            }
            ("loop", [result, state_types, initial, body]) => {
                let exit = mode.value()?;
                let result: Scalar = serde_json::from_value(result.clone())
                    .map_err(|_| "unsupported functional loop result type")?;
                if !self.features.hosted() && result.is_private_optional_word() {
                    return Err("unsupported functional loop result type".into());
                }
                let result = result.core();
                if matches!(result, c::Type::Record(id) if id.0 >= self.records.len()) {
                    return Err("unknown functional loop result record".into());
                }
                let state_types: Vec<Scalar> = serde_json::from_value(state_types.clone())
                    .map_err(|_| "unsupported functional loop state types")?;
                if !self.features.hosted()
                    && state_types.iter().any(|ty| ty.is_private_optional_word())
                {
                    return Err("unsupported functional loop state types".into());
                }
                let state_types: Vec<_> = state_types.into_iter().map(Scalar::core).collect();
                let initial = initial
                    .as_array()
                    .ok_or("expected functional loop initial operands")?;
                if initial.len() != state_types.len() {
                    return Err("functional loop initial arity mismatch".into());
                }
                let mut arguments: Vec<_> = frame.iter().map(|v| v.0).collect();
                for (value, expected) in initial.iter().zip(&state_types) {
                    let (value, actual) = self.expression(value, &frame, &mut out)?;
                    if actual != *expected {
                        return Err("functional loop initial type mismatch".into());
                    }
                    arguments.push(value);
                }
                self.budget = self
                    .budget
                    .checked_sub(1)
                    .ok_or("functional block budget exceeded")?;
                let header = self.blocks.len();
                self.blocks.push(None);
                let header_types: Vec<_> = frame
                    .iter()
                    .map(|v| v.1)
                    .chain(state_types.iter().copied())
                    .collect();
                let header_frame = header_types
                    .into_iter()
                    .map(|ty| (self.fresh(), ty))
                    .collect();
                let id = self.loops.len();
                self.loops.push(LoopInfo {
                    header,
                    captured: frame.len(),
                    state_types,
                    result,
                    done: exit,
                });
                self.fill(header, body, header_frame, Mode::Step(id))?;
                c::Terminator::Jump(c::Edge {
                    target: c::BlockId(header),
                    arguments,
                })
            }
            _ => return Err("unsupported Aeneas result/effect node".into()),
        };
        self.blocks[index] = Some(c::Block {
            parameters: frame,
            instructions: out,
            terminator,
        });
        Ok(())
    }
}

// Closed-table validation is required for calls; this compatibility API keeps
// returning independently valid handles only for call-free programs.
pub fn lower(bytes: &[u8], roots: &[String]) -> Result<Vec<c::ValidatedFunction>> {
    lower_unit(bytes, roots)?
        .into_iter()
        .map(|function| {
            function
                .validate(c::PointerWidth::Bits64)
                .map_err(|e| format!("Core validation: {e}"))
        })
        .collect()
}

pub fn lower_unit(bytes: &[u8], roots: &[String]) -> Result<Vec<c::Function>> {
    let program = lower_program(bytes, roots)?;
    if program.functions.iter().any(|function| {
        function
            .parameters
            .iter()
            .chain(std::iter::once(&function.result))
            .any(|ty| matches!(ty, c::Type::ByteSlice | c::Type::UInt(c::UInt::Usize)))
    }) {
        return Err("pointer-aware Aeneas requires validated whole-unit source artifacts".into());
    }
    if !program.enums.is_empty() {
        return Err("functional enum functions require whole-unit layout validation".into());
    }
    if !program.records.is_empty() {
        return Err("functional record functions require whole-unit layout validation".into());
    }
    Ok(program.functions)
}

pub(crate) fn lower_program(bytes: &[u8], roots: &[String]) -> Result<crate::compilation::Program> {
    lower_scalars(bytes, roots, Features::Scalar)
}

/// Only whole-unit compilation with validated source artifacts may create
/// a private, pointer-indexed array. Keep standalone value readers closed.
pub(crate) fn lower_with_profile(
    bytes: &[u8],
    roots: &[String],
    artifacts: Option<&SourceArtifacts>,
) -> Result<(crate::compilation::Program, c::PointerWidth)> {
    if bytes.starts_with(owned_literals::PREFIX) {
        return Ok((
            owned_literals::lower(bytes, roots, artifacts)?,
            c::PointerWidth::Bits64,
        ));
    }
    if bytes.starts_with(promoted_choices::PREFIX) {
        return Ok((
            promoted_choices::lower(bytes, roots, artifacts)?,
            c::PointerWidth::Bits64,
        ));
    }
    let features = if artifacts.is_some() {
        Features::BoundScalar
    } else {
        Features::Scalar
    };
    Ok((
        lower_scalars(bytes, roots, features)?,
        source_profile(bytes, artifacts)?,
    ))
}

pub(crate) fn lower_bound_scalars(
    bytes: &[u8],
    roots: &[String],
    artifacts: Option<&SourceArtifacts>,
    profile: c::PointerWidth,
) -> Result<crate::compilation::Program> {
    let doc = document(bytes)?;
    source_provenance::bound_width(doc.source_target.as_ref(), artifacts, profile)?;
    lower_scalar_document(doc, roots, Features::BoundScalar)
}

// The only call in a public byte-control root may return a hoisted
// loop directly. The order of first use fixes the private suffix. Check
// this before lowering can prune unreachable declarations or rename IDs.
pub(crate) fn lower_byte_controls(
    bytes: &[u8],
    roots: &[String],
    artifacts: Option<&SourceArtifacts>,
    profile: c::PointerWidth,
) -> Result<crate::compilation::Program> {
    fn nested(v: &Value) -> bool {
        v.as_array().is_some_and(|items| {
            matches!(items.first().and_then(Value::as_str), Some("call" | "loop"))
                || items.iter().any(nested)
        })
    }

    let doc = document(bytes)?;
    source_provenance::bound_width(doc.source_target.as_ref(), artifacts, profile)?;
    let invalid = "expected only direct private byte-loop calls";
    let (public, helpers) = doc.functions.split_at_checked(roots.len()).ok_or(invalid)?;
    if public.iter().map(|f| &f.name).ne(roots) {
        return Err(invalid.into());
    }
    let mut targets = Vec::new();
    for f in public {
        match parts(&f.body)? {
            ("call", [name, args]) => {
                let name = name.as_str().ok_or(invalid)?;
                for arg in args.as_array().ok_or(invalid)? {
                    if !matches!(
                        parts(arg)?.0,
                        "param" | "literal" | "byte_literal" | "boolean"
                    ) {
                        return Err(invalid.into());
                    }
                }
                if !targets.contains(&name) {
                    targets.push(name);
                }
            }
            _ if nested(&f.body) => return Err(invalid.into()),
            _ => {}
        }
    }
    if helpers.iter().map(|f| f.name.as_str()).ne(targets)
        || helpers
            .iter()
            .any(|f| !matches!(parts(&f.body), Ok(("loop", args)) if !args.iter().any(nested)))
    {
        return Err(invalid.into());
    }
    lower_scalar_document(doc, roots, Features::BoundScalar)
}

fn lower_scalars(
    bytes: &[u8],
    roots: &[String],
    features: Features<'_>,
) -> Result<crate::compilation::Program> {
    lower_scalar_document(document(bytes)?, roots, features)
}

fn validate_live_vectors(
    doc: Document,
    roots: &[String],
    features: Features<'_>,
    what: &str,
) -> Result<()> {
    let program = lower_scalar_document(doc, roots, features)?;
    let exports = roots
        .iter()
        .enumerate()
        .map(|(id, name)| c::Export {
            name: name.clone(),
            function: c::FunctionId(id),
        })
        .collect();
    c::CompilationUnit::validate_with_records(
        program.functions,
        exports,
        c::Boundary::CheckedRustScalars,
        c::PointerWidth::Bits64,
        program.records,
    )
    .map_err(|e| format!("functional vector {what}: {e}"))?;
    Ok(())
}

fn lower_scalar_document(
    doc: Document,
    roots: &[String],
    features: Features<'_>,
) -> Result<crate::compilation::Program> {
    if !doc.hosts.is_empty() {
        return Err("functional hosts require explicit authorization".into());
    }
    // Retain the plain interchange's refusal of the private scalar types.
    let optional = |ty: &Scalar| ty.is_private_optional_word();
    if doc.functions.iter().any(|declaration| {
        declaration.parameters.iter().any(optional) || optional(&declaration.result)
    }) || doc
        .records
        .iter()
        .any(|record| record.fields.iter().any(|field| optional(&field.ty)))
    {
        return Err(
            "Aeneas scalar JSON: data did not match any variant of untagged enum Scalar".into(),
        );
    }
    lower_document(
        &doc,
        roots,
        &mut host_calls::Linked::default(),
        features,
        None,
    )
    .map(|(program, _)| program)
}

pub(crate) struct LinkedProgram {
    pub(crate) program: crate::compilation::Program,
    pub(crate) capabilities: Vec<c::HostCapability>,
    pub(crate) targets: crate::compilation::HostTargets,
    pub(crate) declarations: BTreeMap<String, c::FunctionId>,
}

impl LinkedProgram {
    fn ordinary(
        self,
    ) -> (
        crate::compilation::Program,
        Vec<c::HostCapability>,
        crate::compilation::HostTargets,
    ) {
        (self.program, self.capabilities, self.targets)
    }
}

pub(crate) fn lower_hosted_program(
    bytes: &[u8],
    roots: &[String],
    source: &crate::llbc::Source,
    authorized: &[u8],
) -> Result<(
    crate::compilation::Program,
    Vec<c::HostCapability>,
    crate::compilation::HostTargets,
)> {
    lower_linked_program(bytes, roots, source, authorized, Features::Hosted, None)
        .map(LinkedProgram::ordinary)
}

/// Lower the exact original private Change helper family. The general
/// hosted entry continues to reject this private document and result.
pub(crate) fn lower_change_helpers(
    bytes: &[u8],
    files: crate::aeneas_drain::SourceFiles<'_>,
    namespace: &str,
    declarations: &[String; 7],
    records: &[String; 2],
) -> Result<(
    crate::compilation::Program,
    Vec<c::HostCapability>,
    crate::compilation::HostTargets,
)> {
    #[derive(Deserialize)]
    #[serde(deny_unknown_fields)]
    struct Private {
        private_aeneas_result: serde_json::Value,
    }
    let envelope: Private = serde_json::from_slice(bytes).map_err(|error| error.to_string())?;
    let inner =
        serde_json::to_vec(&envelope.private_aeneas_result).map_err(|error| error.to_string())?;
    let (doc, source, lean) = scoped_host_source(&inner, files)?;
    if !doc.functions.iter().map(|f| &f.name).eq(declarations)
        || !doc.records.iter().map(|r| &r.name).eq(records)
        || !doc.enums.is_empty()
    {
        return Err("Aeneas Change helpers differ from the original declaration inventory".into());
    }
    let roots = &declarations[..4];
    host_calls::check_dependency_sources(&doc, &source, files.bindings, namespace, lean)?;
    let mut linked = host_calls::link(&doc, &source, files.bindings, roots)?;
    let (program, _) = lower_document(
        &doc,
        roots,
        &mut linked,
        Features::ScopedOptionalResult(&declarations[1]),
        None,
    )?;
    Ok((program, linked.capabilities, linked.targets))
}

/// Check named ordinary dependency definitions from a verified live caller.
pub(crate) fn lower_ordinary_event_hosts(
    bytes: &[u8],
    files: crate::aeneas_drain::SourceFiles<'_>,
    namespace: &str,
    declarations: &[String],
    records: &[String],
) -> Result<(Vec<c::HostCapability>, crate::compilation::HostTargets)> {
    let (doc, source, lean) = scoped_host_source(bytes, files)?;
    if !doc.functions.iter().map(|f| &f.name).eq(declarations)
        || !doc.records.iter().map(|r| &r.name).eq(records)
        || !doc.enums.is_empty()
    {
        return Err(
            "Aeneas event host helpers differ from the original declaration inventory".into(),
        );
    }
    host_calls::check_dependency_sources(&doc, &source, files.bindings, namespace, lean)?;
    let mut linked = host_calls::link(&doc, &source, files.bindings, declarations)?;
    lower_document(&doc, declarations, &mut linked, Features::Hosted, None)?;
    Ok((linked.capabilities, linked.targets))
}

fn scoped_host_source<'a>(
    bytes: &[u8],
    files: crate::aeneas_drain::SourceFiles<'a>,
) -> Result<(Document, crate::llbc::Source, &'a str)> {
    let lean = std::str::from_utf8(files.lean).map_err(|error| error.to_string())?;
    let llbc = std::str::from_utf8(files.llbc).map_err(|error| error.to_string())?;
    let doc = document(bytes)?;
    let target = doc
        .source_target
        .as_ref()
        .ok_or("missing checked event source profile")?;
    source_profile(
        bytes,
        Some(&SourceArtifacts {
            module_name: target.module_name.clone(),
            llbc: llbc.into(),
            lean_module: lean.into(),
        }),
    )?;
    let source: crate::llbc::Source =
        serde_json::from_str(llbc).map_err(|error| error.to_string())?;
    Ok((doc, source, lean))
}

// Check ordinary functional helpers used only inside a compiled test unit.
#[cfg(test)]
pub(crate) fn lower_private_host_helpers(
    bytes: &[u8],
    roots: &[String],
    source: &crate::llbc::Source,
    authorized: &[u8],
) -> Result<(
    crate::compilation::Program,
    Vec<c::HostCapability>,
    crate::compilation::HostTargets,
)> {
    lower_linked_program(
        bytes,
        roots,
        source,
        authorized,
        Features::PrivateHostHelpers,
        None,
    )
    .map(LinkedProgram::ordinary)
}

// The scoped caller must independently verify the reachability premises.
pub(crate) fn lower_private_render_program(
    bytes: &[u8],
    roots: &[String],
    source: &crate::llbc::Source,
    authorized: &[u8],
    replay: &render_replay::RenderReplay<'_>,
) -> Result<LinkedProgram> {
    replay.check_inputs(bytes, roots)?;
    lower_linked_program(
        bytes,
        roots,
        source,
        authorized,
        Features::RenderReplay,
        Some(replay),
    )
}

fn lower_linked_program(
    bytes: &[u8],
    roots: &[String],
    source: &crate::llbc::Source,
    authorized: &[u8],
    features: Features<'_>,
    replay: Option<&render_replay::RenderReplay<'_>>,
) -> Result<LinkedProgram> {
    let doc = document(bytes)?;
    let mut linked = host_calls::link(&doc, source, authorized, roots)?;
    let (program, declarations) = lower_document(&doc, roots, &mut linked, features, replay)?;
    Ok(LinkedProgram {
        program,
        declarations,
        capabilities: linked.capabilities,
        targets: linked.targets,
    })
}

fn document(bytes: &[u8]) -> Result<Document> {
    let doc: Document =
        serde_json::from_slice(bytes).map_err(|e| format!("Aeneas scalar JSON: {e}"))?;
    if doc.version != 1 {
        return Err("unsupported Aeneas scalar version".into());
    }
    Ok(doc)
}

fn lower_document(
    doc: &Document,
    roots: &[String],
    linked: &mut host_calls::Linked,
    features: Features<'_>,
    replay: Option<&render_replay::RenderReplay<'_>>,
) -> Result<(crate::compilation::Program, BTreeMap<String, c::FunctionId>)> {
    if doc.enums.len() > 256 {
        return Err("functional enum budget exceeded".into());
    }
    if doc.records.len() > 256 {
        return Err("functional record budget exceeded".into());
    }
    let mut names = std::collections::BTreeSet::new();
    let records = doc
        .records
        .iter()
        .map(|record| {
            if record.name.is_empty() || !names.insert(&record.name) {
                return Err("duplicate/empty functional record name".to_owned());
            }
            let fields = record
                .fields
                .iter()
                .map(|field| {
                    let mut chars = field.name.chars();
                    if field.name == "__proto__"
                        || !chars
                            .next()
                            .is_some_and(|c| c == '_' || c.is_ascii_alphabetic())
                        || !chars.all(|c| c == '_' || c.is_ascii_alphanumeric())
                        || matches!(field.ty.core(), c::Type::Unit)
                    {
                        return Err("unsupported functional record field".to_owned());
                    }
                    Ok(c::RecordField {
                        name: field.name.clone(),
                        ty: field.ty.core(),
                    })
                })
                .collect::<Result<Vec<_>>>()?;
            Ok(c::RecordLayout { fields })
        })
        .collect::<Result<Vec<_>>>()?;
    let hosts = &linked.calls;
    let wire_fields = crate::wire_targets::enroll(
        &records,
        &linked.wire_roots,
        &mut linked.capabilities,
        &mut linked.targets,
    )?;
    let enums = doc
        .enums
        .iter()
        .map(|layout| {
            if layout.name.is_empty() || !names.insert(&layout.name) {
                return Err("duplicate/empty functional enum name".to_owned());
            }
            Ok(c::EnumLayout {
                discriminants: layout.discriminants.clone(),
            })
        })
        .collect::<Result<Vec<_>>>()?;
    let mut declarations = BTreeMap::new();
    for declaration in &doc.functions {
        if declaration.name.is_empty()
            || declarations
                .insert(declaration.name.clone(), declaration)
                .is_some()
        {
            return Err("duplicate/empty functional declaration".into());
        }
    }
    let mut order = roots.to_vec();
    let mut ids: BTreeMap<_, _> = roots
        .iter()
        .enumerate()
        .map(|(i, name)| (name.clone(), c::FunctionId(i)))
        .collect();
    if ids.len() != roots.len() {
        return Err("duplicate functional root".into());
    }
    fn dependencies(
        tree: &Value,
        remaining: usize,
        found: &mut Vec<String>,
        features: Features<'_>,
    ) -> Result<()> {
        if remaining == 0 {
            return Err("functional call discovery depth exceeded".into());
        }
        match parts(tree)? {
            ("str_replace", [_, _, _]) if matches!(features, Features::BoundText) => {}
            ("signed_rem" | "try_signed_rem", [_, _])
                if matches!(features, Features::GuardedRemainder) => {}
            ("word_array_get", [_, _])
                if matches!(features, Features::BoundScalar | Features::StaticText) => {}
            ("call", [name, arguments]) if arguments.is_array() => found.push(
                name.as_str()
                    .ok_or("expected functional callee name")?
                    .into(),
            ),
            ("branch", [_, yes, no]) | ("match_optional_record", [_, _, _, yes, no]) => {
                dependencies(yes, remaining - 1, found, features)?;
                dependencies(no, remaining - 1, found, features)?;
            }
            ("match_enum_result", [_, _, _, yes, no])
                if matches!(features, Features::EnumResults) =>
            {
                dependencies(yes, remaining - 1, found, features)?;
                dependencies(no, remaining - 1, found, features)?;
            }
            ("match_enum", [_, _, arms])
                if features.hosted()
                    || backend_js::COMPACT_CONTROL
                    || matches!(features, Features::EnumResults) =>
            {
                for (_, arm) in enum_match_arms(arms)? {
                    dependencies(arm, remaining - 1, found, features)?;
                }
            }
            ("match_optional_u32", [_, yes, no]) if features.hosted() => {
                dependencies(yes, remaining - 1, found, features)?;
                dependencies(no, remaining - 1, found, features)?;
            }
            ("bind", [_, value, body]) => {
                dependencies(value, remaining - 1, found, features)?;
                dependencies(body, remaining - 1, found, features)?;
            }
            // The hosted-values validator has checked the fresh receiver,
            // exact prior word slot and absence of nested operations.
            ("vector_append", [_, _, _]) if matches!(features, Features::HostedValues) => {}
            ("vector_append", [_, vector, value])
                if matches!(features, Features::RenderReplay | Features::LiveUpdates) =>
            {
                render_replay::check_operand(vector, remaining)?;
                if matches!(features, Features::LiveUpdates) && parts(value)?.0 == "record" {
                    live_updates::initializers(value)?;
                } else {
                    render_replay::check_operand(value, remaining)?;
                }
            }
            ("negate", [_]) | ("mul" | "div" | "rem", [_, _])
                if matches!(features, Features::WordBits) => {}
            ("loop", [_, _, _, body]) => dependencies(body, remaining - 1, found, features)?,
            (tag @ ("match_option" | "match_result"), [_, none, some])
                if matches!(
                    features,
                    Features::Scalar | Features::ScalarResults(_) | Features::TaggedResults
                ) || (tag == "match_option"
                    && (features.is_scalar()
                        || matches!(
                            features,
                            Features::HostedValues | Features::GuardedRemainder
                        ))) =>
            {
                dependencies(none, remaining - 1, found, features)?;
                dependencies(some, remaining - 1, found, features)?;
            }
            ("u8_add" | "u8_sub" | "u8_mul" | "u8_div" | "u8_rem", [_, _])
                if matches!(features, Features::Scalar | Features::BoundScalar) => {}
            (
                "ret" | "done" | "str_is_empty" | "string_from_str" | "str_trim" | "string_as_str",
                [_],
            )
            | ("continue", [_])
            | ("add" | "sub" | "shl" | "shr" | "byte_slice_get", [_, _])
            | ("vector_index", [_, _, _])
            | ("panic" | "assert_fail", []) => {}
            _ => return Err("unsupported Aeneas result/effect node".into()),
        }
        Ok(())
    }
    let mut index = 0;
    while index < order.len() {
        if order.len() > 256 {
            return Err("functional function budget exceeded".into());
        }
        let declaration = declarations
            .get(&order[index])
            .ok_or("missing functional root/callee")?;
        let mut found = vec![];
        if matches!(features, Features::FreshVectors) {
            fresh_vectors::check(declaration)?;
        } else {
            dependencies(
                &declaration.body,
                128,
                &mut found,
                features.for_declaration(declaration),
            )?;
        }
        for name in found {
            if hosts.contains_key(&name) {
                continue;
            }
            if let std::collections::btree_map::Entry::Vacant(entry) = ids.entry(name.clone()) {
                entry.insert(c::FunctionId(order.len()));
                order.push(name);
            }
        }
        index += 1;
    }
    if matches!(features, Features::TaggedResults)
        && doc.functions.iter().map(|f| &f.name).ne(&order)
    {
        return Err("unexpected or unreachable tagged Result helper".into());
    }
    if matches!(features, Features::EnumResults) && doc.functions.iter().map(|f| &f.name).ne(&order)
    {
        return Err("unexpected or unreachable enum Result helper".into());
    }
    if let Some(replay) = replay {
        replay.check_reachable(doc, &order)?;
    }
    // Initial pointer-aware slice admission does not expose usize or nested
    // borrowed slices through public results/records. Direct byte-view inputs
    // are checked by the shared Core/backend boundary.
    for root in roots {
        let declaration = declarations.get(root).ok_or("missing functional root")?;
        let public_root = match features {
            #[cfg(test)]
            Features::PrivateHostHelpers => false,
            _ => true,
        };
        if public_root
            && !matches!(features, Features::RecordOptions)
            && declaration
                .parameters
                .iter()
                .chain(std::iter::once(&declaration.result))
                .any(|ty| matches!(ty, Scalar::OptionalRecord { .. }))
        {
            return Err("public Aeneas optional records are outside current admission".into());
        }
        let scoped_optional_result =
            matches!(features, Features::ScopedOptionalResult(name) if name == root);
        if public_root
            && (declaration
                .parameters
                .iter()
                .any(|ty| ty.is_private_optional_word())
                || (!scoped_optional_result && declaration.result.is_private_optional_word()))
        {
            return Err("public Aeneas Option<u32> is outside current admission".into());
        }
        if declaration
            .parameters
            .iter()
            .any(|ty| matches!(ty, Scalar::Named(Primitive::Usize)))
            || matches!(
                declaration.result,
                Scalar::Named(Primitive::Usize | Primitive::ByteSlice)
            )
        {
            return Err("public Aeneas usize/slice results are outside current admission".into());
        }
    }
    if doc.records.iter().any(|record| {
        record.fields.iter().any(|field| {
            matches!(
                field.ty,
                Scalar::Named(Primitive::Usize | Primitive::ByteSlice)
            )
        })
    }) {
        return Err("pointer-aware Aeneas aggregate fields are outside current admission".into());
    }
    let calls = order
        .iter()
        .map(|name| {
            let declaration = declarations.get(name).ok_or("missing functional callee")?;
            Ok((name.clone(), (ids[name], declaration.result.core())))
        })
        .collect::<Result<BTreeMap<_, _>>>()?;
    let functions = order
        .iter()
        .map(|name| {
            let d = declarations[name];
            let signature = d.parameters.iter().map(|t| t.core()).collect();
            let mut lower = Lower {
                calls: &calls,
                hosts,
                records: &records,
                enums: &enums,
                wire_fields: &wire_fields,
                next: 0,
                blocks: vec![],
                signature,
                budget: 127,
                expression_budget: 4096,
                features: features.for_declaration(d),
                joins: vec![],
                wire_results: BTreeMap::new(),
                loops: vec![],
            };
            lower.block(&d.body, &lower.signature.clone(), Mode::Value(Exit::Return))?;
            Ok(c::Function {
                parameters: lower.signature,
                result: d.result.core(),
                blocks: lower.blocks.into_iter().map(Option::unwrap).collect(),
            })
        })
        .collect::<Result<Vec<_>>>()?;
    Ok((
        crate::compilation::Program {
            functions,
            records,
            enums,
        },
        ids,
    ))
}
