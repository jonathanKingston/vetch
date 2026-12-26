//! Typed subset of Charon 0.1.343's untagged LLBC JSON.
//! The full AST is version-specific. Only bodies selected for emission are decoded.

pub(crate) mod callback_routes;
pub(crate) mod enum_conversion;
pub(crate) mod option_schema;
pub(crate) mod result_schema;
pub(crate) mod wire;

use serde::{Deserialize, de::IgnoredAny};
use serde_json::Value;
use std::collections::{BTreeMap, BTreeSet};

#[allow(dead_code)] // Only shared units resolve generated drop metadata.
pub(crate) mod generated_destruct;

pub type Id = usize;
pub type Generics = BTreeMap<String, Vec<Value>>;

#[derive(Deserialize)]
#[serde(try_from = "wire::File")]
pub struct Source {
    pub charon_version: String,
    pub translated: Translated,
    // The legacy binary intentionally does not apply shared-unit admission.
    #[allow(dead_code)]
    pub has_errors: bool,
}

#[derive(Deserialize)]
pub struct Translated {
    // Derived exclusively from the live slots before decoding their typed subset.
    #[serde(skip)]
    pub(crate) paths: wire::Paths,
    /// Standard Iterator::sum inherits the caller's overflow setting.
    /// Keep legacy inputs readable without inferring that missing checks are on.
    #[serde(default)]
    #[allow(dead_code)] // Only the shared byte iterator frontend consumes this field.
    pub runtime_checks: Value,
    #[serde(default)]
    #[allow(dead_code)] // Shared record admission distinguishes absent from empty.
    pub trait_impls: Option<Vec<Value>>,
    pub preset: String,
    #[serde(default)]
    #[allow(dead_code)] // Used to retain dependency paths in the Aeneas namespace.
    pub crate_name: String,
    #[serde(default)]
    #[allow(dead_code)]
    pub target_information: Vec<TargetInformation>,
    pub fun_decls: Vec<Option<Declaration>>,
    pub type_decls: Vec<Option<TypeDeclaration>>,
    pub global_decls: Vec<Option<GlobalDeclaration>>,
    #[serde(default)]
    pub trait_decls: Vec<Option<TraitDeclaration>>,
}

/// Charon 0.1.343 stores pointer size in bytes, within a target-keyed array.
/// The shared unsigned path accepts exactly one explicit target; legacy decoding
/// can still read historical scalar fixtures without inventing target metadata.
#[derive(Deserialize)]
#[allow(dead_code)] // Shared-unit policy; decoder also compiles in the legacy binary.
pub struct TargetInformation {
    pub key: String,
    pub value: TargetInformationValue,
}
#[derive(Deserialize)]
#[allow(dead_code)]
pub struct TargetInformationValue {
    pub target_pointer_size: u8,
}
impl Translated {
    #[allow(dead_code)]
    pub fn pointer_width(&self) -> Result<core_ir::PointerWidth, String> {
        let [target] = self.target_information.as_slice() else {
            return Err("shared LLBC requires exactly one explicit target".into());
        };
        if target.key.is_empty() {
            return Err("shared LLBC requires a nonempty target identity".into());
        }
        match target.value.target_pointer_size {
            4 => Ok(core_ir::PointerWidth::Bits32),
            8 => Ok(core_ir::PointerWidth::Bits64),
            _ => Err("shared LLBC supports only 4/8-byte target pointers".into()),
        }
    }
}

#[derive(Deserialize)]
pub struct TraitDeclaration {
    pub def_id: Id,
    pub item_meta: ItemMeta,
    #[serde(flatten)]
    #[allow(dead_code)] // Shared-unit intrinsic metadata; legacy decoder also builds.
    pub details: BTreeMap<String, Value>,
}

#[derive(Deserialize)]
pub struct TraitMethodSource {
    pub trait_ref: TraitReference,
    pub reuses_default: bool,
}

#[derive(Deserialize)]
pub struct TraitReference {
    pub id: Id,
    pub generics: Generics,
}

#[derive(Deserialize)]
pub struct Declaration {
    pub def_id: Id,
    pub item_meta: ItemMeta,
    pub generics: Generics,
    pub signature: Value,
    pub src: Value,
    pub body: Value,
}

#[derive(Clone, Deserialize)]
pub struct ItemMeta {
    #[serde(default)]
    #[allow(dead_code)] // The legacy binary does not check private byte tables.
    pub has_errors: Option<bool>,
    pub name: Vec<PathPart>,
    pub is_local: bool,
    pub is_extern: bool,
    pub lang_item: Option<String>,
    #[serde(default)]
    pub diagnostic_item: Value,
    #[serde(default)]
    pub opacity: Value,
    pub attr_info: Attributes,
}

#[derive(Clone, Deserialize)]
#[serde(untagged)]
pub enum PathPart {
    Ident {
        #[serde(rename = "Ident")]
        ident: (String, Value),
    },
    Builtin {
        #[serde(rename = "Builtin")]
        builtin: (String, IgnoredAny),
    },
    Other(#[allow(dead_code)] Value),
}

impl PathPart {
    pub fn ident(&self) -> Option<&str> {
        match self {
            Self::Ident { ident: (name, _) } => Some(name),
            Self::Builtin { .. } | Self::Other(_) => None,
        }
    }

    /// A closure, or the function Charon derives from one.
    pub fn closure(&self) -> bool {
        matches!(self, Self::Builtin { builtin: (name, _) } if name == "Closure")
    }

    pub fn drop_glue(&self) -> bool {
        matches!(self, Self::Builtin { builtin: (name, _) } if name == "DropGlue")
    }
}

#[derive(Clone, Deserialize)]
pub struct Attributes {
    pub public: bool,
}

#[derive(Deserialize)]
pub struct Signature {
    #[serde(default)]
    pub is_unsafe: Value,
    #[serde(default)]
    pub abi: Value,
    pub is_variadic: bool,
    pub inputs: Vec<Untagged<Type>>,
    pub output: Untagged<Type>,
}

#[derive(Deserialize)]
pub struct TypeDeclaration {
    #[serde(default)]
    pub generics: Generics,
    pub def_id: Id,
    pub item_meta: ItemMeta,
    pub kind: Value,
    #[serde(default)]
    pub layout: Value,
    #[serde(default)]
    pub src: Value,
    #[serde(default)]
    pub ptr_metadata: Value,
}

pub(crate) fn u32_enum_variants(
    decl: &TypeDeclaration,
    adt: &Adt,
) -> Result<BTreeMap<Id, u32>, String> {
    let unsupported = "only local fieldless #[repr(u32)] enums are supported";
    if !decl.item_meta.is_local
        || adt.builtin.is_some()
        || adt.generics.values().any(|args| !args.is_empty())
    {
        return Err(unsupported.into());
    }

    let layouts: Vec<TargetLayout> =
        serde_json::from_value(decl.layout.clone()).map_err(|error| error.to_string())?;
    if layouts.is_empty()
        || layouts.iter().any(|entry| {
            let repr = &entry.value.repr;
            repr.repr_algo != "Rust"
                || repr.align_modif.is_some()
                || repr.transparent
                || !matches!(&repr.explicit_discr_type, Some(IntegerType::Unsigned(width)) if width == "U32")
        })
    {
        return Err(unsupported.into());
    }

    let variants: Vec<EnumVariant> =
        serde_json::from_value(decl.kind.get("Enum").ok_or(unsupported)?.clone())
            .map_err(|error| error.to_string())?;
    let mut tags = BTreeSet::new();
    let mut result = BTreeMap::new();
    for variant in variants {
        let IntegerConstant::Unsigned(width, value) = &variant.discriminant else {
            return Err(unsupported.into());
        };
        if !variant.fields.is_empty() || width != "U32" {
            return Err(unsupported.into());
        }
        let tag = value
            .parse::<u32>()
            .map_err(|_| "invalid enum discriminant")?;
        if !tags.insert(tag) || result.insert(variant.id, tag).is_some() {
            return Err("duplicate enum variant or discriminant".into());
        }
    }
    Ok(result)
}

#[derive(Deserialize)]
pub struct EnumVariant {
    pub id: Id,
    pub fields: Vec<IgnoredAny>,
    pub discriminant: IntegerConstant,
}

#[derive(Deserialize)]
pub struct TargetLayout {
    pub value: TypeLayout,
}

#[derive(Deserialize)]
pub struct TypeLayout {
    pub repr: TypeRepr,
}

#[derive(Deserialize)]
pub struct TypeRepr {
    pub repr_algo: String,
    pub align_modif: Option<IgnoredAny>,
    pub transparent: bool,
    pub explicit_discr_type: Option<IntegerType>,
}

#[derive(Deserialize)]
pub enum RecordKind {
    Struct(Vec<Field>),
}

#[derive(Deserialize)]
pub struct Field {
    pub name: String,
    pub ty: Untagged<Type>,
}

#[derive(Deserialize)]
#[allow(dead_code)] // The legacy emitter ignores promotion metadata.
pub struct GlobalDeclaration {
    pub def_id: Id,
    pub global_kind: Value,
    // Static byte-table references also carry their SizeOf and AlignOf witness.
    #[serde(default)]
    pub size: Value,
    #[serde(default)]
    pub align: Value,
    pub ty: Value,
    pub value: Value,
    #[serde(default)]
    pub item_meta: Value,
    #[serde(default)]
    pub generics: Value,
    #[serde(default)]
    pub ptr_metadata: Value,
    #[serde(default)]
    pub src: Value,
}

#[derive(Deserialize)]
pub enum Untagged<T> {
    Untagged(T),
}

impl<T> Untagged<T> {
    pub fn get(&self) -> &T {
        let Self::Untagged(value) = self;
        value
    }
}

#[derive(Deserialize)]
pub enum Type {
    /// Metadata only: normal source values still refuse type variables.
    #[allow(clippy::enum_variant_names)] // Exact Charon wire tag.
    TypeVar(#[allow(dead_code)] Value),
    Scalar(Scalar),
    Adt(Adt),
    Ref(Value, Box<Untagged<Type>>, Mutability),
    Array(Box<Untagged<Type>>, Value, Option<IgnoredAny>),
    Slice(Box<Untagged<Type>>, Option<IgnoredAny>),
    /// A function pointer such as `fn(&mut App, Event)`.
    FnPtr(Box<FnPtrBinder>),
    /// The zero-sized type of a named function, before it is reified.
    FnDef(IgnoredAny),
    /// Not a type: Charon's `Cast` payload for reifying a named function to a
    /// function pointer. It shares this enum with the scalar cast targets.
    FnDefToFnPtr,
    // Cast payload for the boxed array-to-slice coercion in vec![...].
    Unsize(Value),
    #[serde(other)]
    Unsupported,
}

impl Type {
    pub(crate) fn unsigned(&self, width: &str) -> bool {
        matches!(self, Self::Scalar(Scalar::Integer(IntegerType::Unsigned(name))) if name == width)
    }

    /// `u32` or `usize`. The emitter gives `usize` wasm32's width, so both
    /// are 32-bit unsigned words and share the checked `u32` arithmetic.
    #[allow(dead_code)] // Only the default emitter (main.rs) uses it.
    pub(crate) fn word(&self) -> bool {
        self.unsigned("U32") || self.unsigned("Usize")
    }
}

#[derive(Deserialize)]
pub struct FnPtrBinder {
    pub skip_binder: FnPtrSignature,
}

#[derive(Deserialize)]
pub struct FnPtrSignature {
    pub is_unsafe: bool,
    pub is_variadic: bool,
    pub abi: String,
    pub inputs: Vec<Untagged<Type>>,
    pub output: Untagged<Type>,
}

#[derive(Deserialize)]
pub enum Scalar {
    Integer(IntegerType),
    Float(String),
    Bool,
    Char,
    #[serde(other)]
    Unsupported,
}

#[derive(Deserialize)]
pub enum IntegerType {
    Unsigned(String),
    Signed(String),
    #[serde(other)]
    Unsupported,
}

#[derive(Deserialize, PartialEq)]
pub struct Adt {
    pub id: Id,
    pub generics: Generics,
    pub builtin: Option<String>,
}

#[derive(Deserialize, PartialEq)]
pub enum Mutability {
    Shared,
    Mut,
}

#[derive(Deserialize)]
pub enum Body {
    Structured(StructuredBody),
    Extern(External),
}

#[derive(Deserialize)]
pub struct External {
    pub symbol: String,
    pub definition: String,
}

#[derive(Deserialize)]
pub struct StructuredBody {
    pub body: Block,
    pub locals: Locals,
}

#[derive(Deserialize)]
pub struct Locals {
    pub arg_count: usize,
    pub locals: Vec<Local>,
}

#[derive(Deserialize)]
pub struct Local {
    pub index: Id,
    pub name: Option<String>,
    pub ty: Untagged<Type>,
}

#[derive(Deserialize)]
pub struct Block {
    pub statements: Vec<Statement>,
}

#[derive(Deserialize)]
pub struct Statement {
    pub kind: StatementKind,
}

#[derive(Deserialize)]
pub enum StatementKind {
    StorageLive(Id),
    StorageDead(Id),
    PlaceMention(IgnoredAny),
    Borrowck(Borrowck),
    Assign(Place, Rvalue),
    Drop {
        place: Place,
        #[serde(default)]
        fn_ptr: Value,
        #[serde(default)]
        kind: Value,
        #[serde(default)]
        on_unwind: Value,
    },
    Call(CallStatement),
    Assert(Box<AssertStatement>),
    Switch(Switch),
    Loop(Block),
    Break(usize),
    Continue(usize),
    Return,
    Panic(Panic),
    UnwindResume,
    UnwindTerminate(IgnoredAny),
    UndefinedBehavior,
}

#[derive(Deserialize)]
pub enum Borrowck {
    FakeRead(Place),
}

#[derive(Deserialize)]
pub struct Place {
    pub kind: PlaceKind,
    pub ty: Untagged<Type>,
}

#[derive(Deserialize)]
pub enum PlaceKind {
    Local(Id),
    Global(GlobalRef),
    Projection(Box<Place>, Projection),
}

#[derive(Deserialize)]
pub struct GlobalRef {
    pub id: Id,
    #[serde(default)]
    pub generics: Value,
}

#[derive(Deserialize)]
pub enum Projection {
    Deref,
    PtrMetadata,
    Field(Option<Id>, usize),
}

#[derive(Deserialize)]
pub enum Operand {
    Const(Untagged<Constant>),
    Copy(Place, IgnoredAny),
    Move(Place),
    /// A read of a named `const` item (a global place).
    Read(Place),
}

impl Operand {
    pub(crate) fn ty(&self) -> &Type {
        match self {
            Self::Const(value) => value.get().ty.get(),
            Self::Copy(place, _) | Self::Move(place) | Self::Read(place) => place.ty.get(),
        }
    }
}

#[derive(Deserialize)]
pub struct Constant {
    pub kind: ConstantKind,
    pub ty: Untagged<Type>,
}

#[derive(Deserialize)]
pub enum ConstantKind {
    Integer(IntegerConstant),
    Float(FloatConstant),
    Bool(bool),
    /// A `char` literal, as a one-character string.
    Char(String),
    Str(String),
    Discriminant(Adt, Id),
    /// A named function, reified by a following `FnDefToFnPtr` cast.
    FnDef(FunctionRef),
}

/// A float literal. `bits` is the exact IEEE 754 encoding.
#[derive(Deserialize)]
pub struct FloatConstant {
    pub bits: String,
    pub ty: String,
}

#[derive(Deserialize)]
pub enum IntegerConstant {
    Unsigned(String, String),
    Signed(String, String),
}

#[derive(Deserialize)]
pub enum Rvalue {
    Use(Operand, Value),
    BinaryOp(BinaryOp, Operand, Operand),
    UnaryOp(UnaryOp, Operand),
    Ref(Borrow),
    Discriminant(Place),
    Aggregate(Aggregate, Vec<Operand>),
}

#[derive(Deserialize)]
pub enum BinaryOp {
    Eq,
    Ne,
    Lt,
    Gt,
    Le,
    Ge,
    Add(Overflow),
    Sub(Overflow),
    Mul(Overflow),
    Div(Overflow),
    Rem(Overflow),
    BitAnd,
    BitOr,
    BitXor,
    Shl(Overflow),
    Shr(Overflow),
}

#[derive(Deserialize)]
pub enum Overflow {
    Panic,
    /// Float arithmetic, which never panics.
    Wrap,
    /// Float division and remainder.
    #[serde(rename = "UB")]
    Ub,
    #[serde(other)]
    Unsupported,
}

#[derive(Deserialize)]
pub enum UnaryOp {
    Cast(Type),
    Not,
    Neg(Overflow),
}

#[derive(Deserialize)]
pub struct Borrow {
    #[serde(default)]
    pub ptr_metadata: Value,
    pub place: Place,
    pub kind: BorrowKind,
}

#[derive(Deserialize)]
pub enum BorrowKind {
    Shared,
    Mut,
    TwoPhaseMut,
    /// A borrowck-only borrow of a match scrutinee while a guard runs.
    Shallow,
    #[serde(other)]
    Unsupported,
}

#[derive(Deserialize)]
pub enum Aggregate {
    Array(Untagged<Type>, IgnoredAny, IgnoredAny),
    Adt(Adt, Option<Id>, Option<IgnoredAny>),
}

#[derive(Deserialize)]
pub struct CallStatement {
    pub call: Call,
    pub dest: Place,
    pub on_unwind: Block,
}

#[derive(Deserialize)]
pub struct AssertStatement {
    pub assert: Assertion,
    pub on_failure: Value,
    pub on_unwind: Block,
}

#[derive(Deserialize)]
pub struct Assertion {
    pub cond: Operand,
    pub expected: bool,
    pub check_kind: Value,
    pub call: Call,
}

#[derive(Deserialize)]
pub struct Panic {
    pub call: Call,
    pub on_unwind: Option<Block>,
}

#[derive(Deserialize)]
pub struct Call {
    #[serde(default)]
    pub safety: Value,
    pub func: Function,
    pub args: Vec<Operand>,
}

#[derive(Deserialize)]
pub enum Function {
    Regular(FunctionRef),
}

#[derive(Deserialize)]
pub struct FunctionRef {
    pub kind: FunctionKind,
    pub generics: Generics,
}

#[derive(Deserialize)]
pub enum FunctionKind {
    Fun(Id),
}

#[derive(Deserialize)]
pub struct Switch {
    pub data: SwitchData,
    pub branches: Vec<Block>,
}

#[derive(Deserialize)]
pub struct SwitchData {
    pub scrutinee: Scrutinee,
    pub branches: Vec<(Untagged<Constant>, usize)>,
    pub fallback: Option<usize>,
}

#[derive(Deserialize)]
pub enum Scrutinee {
    Value(Operand),
    Discriminant(Place),
}

#[derive(Deserialize)]
pub struct Bindings {
    #[serde(default)]
    pub fixed_arrays: bool,
    #[serde(default)]
    pub dependency_root: Option<String>,
    #[serde(default)]
    pub scalar_core_root: Option<String>,
    #[serde(default)]
    pub owned_collections: bool,
    #[serde(default)]
    pub checked_add_only: bool,
    #[serde(default)]
    pub readable_locals: bool,
    #[serde(default)]
    pub compact_locals: bool,
    #[serde(default)]
    pub exports: BTreeMap<String, String>,
    #[serde(default)]
    pub imports: BTreeMap<String, (String, String)>,
    /// Use the ABI symbol to name and order generated host imports.
    #[serde(default)]
    pub stable_host_imports: bool,
    #[serde(default)]
    pub host_signatures: BTreeMap<String, (Vec<String>, String)>,
    #[serde(default)]
    pub export_only: Option<Vec<String>>,
    /// The export whose result is the state every host callback receives as
    /// its `&mut` first argument. Function pointers cross the checked host
    /// boundary only when this is set.
    #[serde(default)]
    pub callback_state: Option<String>,
}
