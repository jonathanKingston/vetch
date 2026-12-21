use weedle::{
    Definition, Definitions, Parse,
    argument::{Argument, ArgumentList},
    interface::{InterfaceMember, Special, StringifierOrInheritOrStatic},
    mixin::MixinMember,
    namespace::NamespaceMember,
    types::{
        FloatingPointType, IntegerType, NonAnyType, ReturnType, SingleType, Type, UnionMemberType,
        UnionType,
    },
};

#[derive(Debug, PartialEq, Eq)]
pub enum Value<'a> {
    Unit,
    Text,
    Bool,
    /// Web IDL `long`, which web-sys and js-dom project to `i32`.
    Long,
    /// Web IDL `double`, which rejects NaN and the infinities on input.
    Double,
    /// Web IDL `unrestricted double`, exactly a JavaScript number.
    UnrestrictedDouble,
    /// Web IDL `unsigned long`, which web-sys and js-dom project to `u32`.
    UnsignedLong,
    Object(&'a str),
    Optional(Box<Self>),
    Union(Vec<Self>),
    Other,
}

impl<'a> Value<'a> {
    pub fn admits(&self, supplied: &Self) -> bool {
        match self {
            Self::Optional(inner) => inner.admits(supplied) || self == supplied,
            Self::Union(choices) => choices.iter().any(|choice| choice.admits(supplied)),
            // Every `long` is exactly a double.
            Self::Double => matches!(supplied, Self::Double | Self::Long),
            Self::UnrestrictedDouble => {
                matches!(
                    supplied,
                    Self::UnrestrictedDouble | Self::Double | Self::Long
                )
            }
            _ => self == supplied,
        }
    }

    /// Whether this is a union, nullable or not, with a `boolean` branch.
    pub fn bool_union(&self) -> bool {
        match self {
            Self::Optional(inner) => inner.bool_union(),
            Self::Union(choices) => choices.contains(&Self::Bool),
            _ => false,
        }
    }
}

#[derive(Debug)]
pub struct ArgumentType<'a> {
    pub name: &'a str,
    pub value: Value<'a>,
    pub optional: bool,
    pub variadic: bool,
}

#[derive(Debug)]
pub enum Signature<'a> {
    Method {
        inputs: Vec<ArgumentType<'a>>,
        output: Value<'a>,
    },
    Attribute {
        value: Value<'a>,
        readonly: bool,
    },
}

pub struct Member<'a> {
    pub name: &'a str,
    pub signature: Signature<'a>,
}

pub struct Idl<'a>(Definitions<'a>);

pub fn normalize(file: &str, source: &str) -> String {
    // Weedle2 5.0.0 cannot parse wildcard exposure, float-valued extended
    // attributes or `ObservableArray`. HTML's numeric reflect default and
    // CSSOM's `adoptedStyleSheets` belong to unused members.
    let normalized: String = source
        .split_inclusive('\n')
        .map(|line| {
            if line.trim() == "[Exposed=*]" {
                "\n"
            } else {
                line
            }
        })
        .collect();
    match file {
        "html.idl" => normalized.replace(
            "[CEReactions, ReflectPositive, ReflectDefault=1.0] attribute double max;",
            "[CEReactions, ReflectPositive, ReflectDefault] attribute double max;",
        ),
        // Weedle2 cannot parse `ObservableArray`. The member is unused.
        "cssom.idl" => normalized.replace(
            "  attribute ObservableArray<CSSStyleSheet> adoptedStyleSheets;\n",
            "",
        ),
        _ => normalized,
    }
}

impl<'a> Idl<'a> {
    pub fn parse(files: &[(&str, &'a str)]) -> Result<Self, String> {
        let mut all = Definitions::new();
        for (file, source) in files {
            // weedle::parse asserts that no input remains. Keep the unparsed offset.
            let (remaining, definitions) =
                Definitions::parse(source).map_err(|err| format!("{file}: weedle2: {err:?}"))?;
            if !remaining.trim().is_empty() {
                let offset = source.len() - remaining.len();
                let line = source[..offset]
                    .bytes()
                    .filter(|byte| *byte == b'\n')
                    .count()
                    + 1;
                let preview = remaining.trim_start().chars().take(180).collect::<String>();
                return Err(format!("weedle2 stopped at {file}:{line}: {preview}"));
            }
            all.extend(definitions);
        }
        Ok(Self(all))
    }

    /// An operation of a namespace such as `console`.
    pub fn namespace_operation(&self, namespace: &str, member: &str) -> Result<Member<'a>, String> {
        let qualified = format!("{namespace}.{member}");
        let found = exactly_one(
            self.0
                .iter()
                .filter_map(|definition| match definition {
                    Definition::Namespace(ns) if ns.identifier.0 == namespace => {
                        Some(&ns.members.body)
                    }
                    Definition::PartialNamespace(ns) if ns.identifier.0 == namespace => {
                        Some(&ns.members.body)
                    }
                    _ => None,
                })
                .flatten()
                .filter_map(|item| match item {
                    NamespaceMember::Operation(op)
                        if op.identifier.as_ref().is_some_and(|id| id.0 == member) =>
                    {
                        Some(op)
                    }
                    _ => None,
                }),
            &qualified,
        )?;
        let name = found
            .identifier
            .as_ref()
            .map(|id| id.0)
            .ok_or_else(|| format!("{qualified}: unnamed operation"))?;
        Ok(Member {
            name,
            signature: method(&found.args.body, &found.return_type),
        })
    }

    /// The one overload of operation `receiver.member` that a call with
    /// exactly `arity` arguments selects: every later argument is optional
    /// or variadic. Overloads that need more arguments are not candidates,
    /// so `fill()` selects `fill(optional CanvasFillRule)` over
    /// `fill(Path2D, optional CanvasFillRule)`.
    pub fn overload(
        &self,
        receiver: &'a str,
        member: &str,
        arity: usize,
    ) -> Result<Member<'a>, String> {
        let qualified = format!("{receiver}.{member}");
        let mut selected = Vec::new();
        for (name, candidate) in self.candidates(receiver, member)? {
            let signature = candidate
                .signature()
                .map_err(|err| format!("{qualified}: {err}"))?;
            let Signature::Method { inputs, .. } = &signature else {
                return Err(format!("{qualified}: overloads must be operations"));
            };
            if arity <= inputs.len()
                && inputs[arity..]
                    .iter()
                    .all(|input| input.optional || input.variadic)
            {
                selected.push(Member { name, signature });
            }
        }
        exactly_one(
            selected.into_iter(),
            &format!("{qualified} with {arity} arguments"),
        )
    }

    /// `member`, or for an overloaded operation the overload that `arity`
    /// arguments select.
    pub fn member_with_arity(
        &self,
        receiver: &'a str,
        member: &str,
        arity: Option<usize>,
    ) -> Result<Member<'a>, String> {
        match (self.member(receiver, member), arity) {
            (Ok(found), _) => Ok(found),
            (Err(_), Some(arity)) if self.candidates(receiver, member)?.len() > 1 => {
                self.overload(receiver, member, arity)
            }
            (Err(error), _) => Err(error),
        }
    }

    fn candidates<'d>(
        &'d self,
        receiver: &'a str,
        member: &str,
    ) -> Result<Vec<(&'a str, Candidate<'d, 'a>)>, String> {
        let lineage = self.lineage(receiver)?;
        let direct = lineage
            .iter()
            .flat_map(|&owner| self.interface_members(owner));
        let included = self.0.iter().filter_map(|definition| match definition {
            Definition::IncludesStatement(link) if lineage.contains(&link.lhs_identifier.0) => {
                Some(link.rhs_identifier.0)
            }
            _ => None,
        });
        let mut mixed = Vec::new();
        for owner in included {
            let primary = exactly_one(
                self.0.iter().filter_map(|definition| match definition {
                    Definition::InterfaceMixin(mixin) if mixin.identifier.0 == owner => {
                        Some(&mixin.members.body)
                    }
                    _ => None,
                }),
                owner,
            )?;
            let partials = self.0.iter().filter_map(|definition| match definition {
                Definition::PartialInterfaceMixin(mixin) if mixin.identifier.0 == owner => {
                    Some(&mixin.members.body)
                }
                _ => None,
            });
            mixed.extend(
                std::iter::once(primary)
                    .chain(partials)
                    .flatten()
                    .map(Candidate::Mixin),
            );
        }
        Ok(direct
            .chain(mixed)
            .filter_map(|candidate| {
                let name = candidate.name()?;
                (name == member).then_some((name, candidate))
            })
            .collect())
    }

    pub fn member(&self, receiver: &'a str, member: &str) -> Result<Member<'a>, String> {
        let lineage = self.lineage(receiver)?;
        let direct = lineage
            .iter()
            .flat_map(|&owner| self.interface_members(owner));
        let included = self.0.iter().filter_map(|definition| match definition {
            Definition::IncludesStatement(link) if lineage.contains(&link.lhs_identifier.0) => {
                Some(link.rhs_identifier.0)
            }
            _ => None,
        });
        let mut mixed = Vec::new();
        for owner in included {
            let primary = exactly_one(
                self.0.iter().filter_map(|definition| match definition {
                    Definition::InterfaceMixin(mixin) if mixin.identifier.0 == owner => {
                        Some(&mixin.members.body)
                    }
                    _ => None,
                }),
                owner,
            )?;
            let partials = self.0.iter().filter_map(|definition| match definition {
                Definition::PartialInterfaceMixin(mixin) if mixin.identifier.0 == owner => {
                    Some(&mixin.members.body)
                }
                _ => None,
            });
            mixed.extend(
                std::iter::once(primary)
                    .chain(partials)
                    .flatten()
                    .map(Candidate::Mixin),
            );
        }
        let mut matching = direct
            .chain(mixed)
            .filter_map(|candidate| {
                let name = candidate.name()?;
                (name == member).then_some((name, candidate))
            })
            .peekable();
        let qualified = format!("{receiver}.{member}");
        // `inherit attribute` redeclares exactly one ancestor attribute, and
        // lineage order puts the most derived declaration first.
        let (name, candidate) = match matching.peek() {
            Some((_, first)) if first.inherits() => {
                let first = matching.next().ok_or("missing inherited attribute")?;
                let ancestor = exactly_one(matching, &qualified)?;
                if !matches!(
                    ancestor.1,
                    Candidate::Interface(InterfaceMember::Attribute(_))
                ) {
                    return Err(format!("{qualified}: inherit needs an ancestor attribute"));
                }
                first
            }
            _ => exactly_one(matching, &qualified)?,
        };
        let signature = candidate
            .signature()
            .map_err(|err| format!("{qualified}: {err}"))?;
        Ok(Member { name, signature })
    }

    /// The type of a dictionary member, found on the dictionary or the
    /// dictionaries it inherits from.
    pub fn dictionary_member(&self, dictionary: &str, member: &str) -> Result<Value<'a>, String> {
        let mut next = Some(dictionary);
        let mut seen = Vec::new();
        while let Some(name) = next {
            if seen.contains(&name) {
                return Err(format!("dictionary inheritance cycle at {name}"));
            }
            seen.push(name);
            let primary = exactly_one(
                self.0.iter().filter_map(|definition| match definition {
                    Definition::Dictionary(dict) if dict.identifier.0 == name => Some(dict),
                    _ => None,
                }),
                name,
            )?;
            let partials = self.0.iter().filter_map(|definition| match definition {
                Definition::PartialDictionary(dict) if dict.identifier.0 == name => {
                    Some(&dict.members.body)
                }
                _ => None,
            });
            let mut found = std::iter::once(&primary.members.body)
                .chain(partials)
                .flatten()
                .filter(|item| item.identifier.0 == member);
            if let Some(item) = found.next() {
                if found.next().is_some() {
                    return Err(format!(
                        "expected exactly one definition for {name}.{member}"
                    ));
                }
                if item.required.is_some() {
                    return Err(format!("{name}.{member} is required"));
                }
                return Ok(type_value(&item.type_));
            }
            next = primary
                .inheritance
                .as_ref()
                .map(|parent| parent.identifier.0);
        }
        Err(format!("{dictionary} has no member {member}"))
    }

    /// The values of a Web IDL enum, in declaration order.
    pub fn enum_values(&self, name: &str) -> Result<Vec<&'a str>, String> {
        let definition = exactly_one(
            self.0.iter().filter_map(|definition| match definition {
                Definition::Enum(item) if item.identifier.0 == name => Some(item),
                _ => None,
            }),
            name,
        )?;
        Ok(definition
            .values
            .body
            .list
            .iter()
            .map(|variant| variant.value.0)
            .collect())
    }

    /// Whether `interface` is `ancestor` or inherits from it.
    pub fn inherits(&self, interface: &'a str, ancestor: &str) -> Result<bool, String> {
        Ok(self.lineage(interface)?.contains(&ancestor))
    }

    fn lineage(&self, first: &'a str) -> Result<Vec<&'a str>, String> {
        let mut lineage = Vec::new();
        let mut next = Some(first);
        while let Some(name) = next {
            if lineage.contains(&name) {
                return Err(format!("inheritance cycle at {name}"));
            }
            let interface = exactly_one(
                self.0.iter().filter_map(|def| match def {
                    Definition::Interface(iface) if iface.identifier.0 == name => Some(iface),
                    _ => None,
                }),
                name,
            )?;
            lineage.push(name);
            next = interface
                .inheritance
                .as_ref()
                .map(|parent| parent.identifier.0);
        }
        Ok(lineage)
    }

    /// The one unnamed getter, setter or deleter of `interface`, such as
    /// `DOMStringMap`'s, which JavaScript reaches as property access.
    pub fn special_operation(
        &self,
        interface: &'a str,
        special: &str,
    ) -> Result<Signature<'a>, String> {
        let qualified = format!("{interface} {special}");
        let found = exactly_one(
            self.interface_members(interface)
                .filter_map(|member| match member {
                    Candidate::Interface(InterfaceMember::Operation(op))
                        if op.identifier.is_none()
                            && op.modifier.is_none()
                            && matches!(
                                (op.special, special),
                                (Some(Special::Getter(_)), "getter")
                                    | (Some(Special::Setter(_)), "setter")
                                    | (Some(Special::Deleter(_)), "deleter")
                            ) =>
                    {
                        Some(op)
                    }
                    _ => None,
                }),
            &qualified,
        )?;
        Ok(method(&found.args.body, &found.return_type))
    }

    fn interface_members(&self, owner: &'a str) -> impl Iterator<Item = Candidate<'_, 'a>> {
        self.0
            .iter()
            .filter_map(move |def| match def {
                Definition::Interface(iface) if iface.identifier.0 == owner => {
                    Some(&iface.members.body)
                }
                Definition::PartialInterface(iface) if iface.identifier.0 == owner => {
                    Some(&iface.members.body)
                }
                _ => None,
            })
            .flatten()
            .map(Candidate::Interface)
    }
}

fn exactly_one<T>(mut candidates: impl Iterator<Item = T>, what: &str) -> Result<T, String> {
    match (candidates.next(), candidates.next()) {
        (Some(value), None) => Ok(value),
        _ => Err(format!("expected exactly one definition for {what}")),
    }
}

enum Candidate<'d, 'a> {
    Interface(&'d InterfaceMember<'a>),
    Mixin(&'d MixinMember<'a>),
}

impl<'a> Candidate<'_, 'a> {
    fn name(&self) -> Option<&'a str> {
        match self {
            Self::Interface(InterfaceMember::Operation(op)) => {
                op.identifier.as_ref().map(|id| id.0)
            }
            Self::Mixin(MixinMember::Operation(op)) => op.identifier.as_ref().map(|id| id.0),
            Self::Interface(InterfaceMember::Attribute(attr)) => Some(attr.identifier.0),
            Self::Mixin(MixinMember::Attribute(attr)) => Some(attr.identifier.0),
            _ => None,
        }
    }

    fn inherits(&self) -> bool {
        matches!(self, Self::Interface(InterfaceMember::Attribute(attr))
            if matches!(attr.modifier, Some(StringifierOrInheritOrStatic::Inherit(_))))
    }

    fn signature(self) -> Result<Signature<'a>, String> {
        match self {
            // A named getter, setter or deleter such as `Storage.getItem` is
            // also an ordinary operation under its own name.
            Self::Interface(InterfaceMember::Operation(op))
                if op.modifier.is_none()
                    && op.identifier.is_some()
                    && !matches!(op.special, Some(Special::LegacyCaller(_))) =>
            {
                Ok(method(&op.args.body, &op.return_type))
            }
            Self::Mixin(MixinMember::Operation(op)) if op.stringifier.is_none() => {
                Ok(method(&op.args.body, &op.return_type))
            }
            // A stringifier attribute such as `Location.href` is still an
            // ordinary attribute; only static ones are left out.
            Self::Interface(InterfaceMember::Attribute(attr))
                if !matches!(attr.modifier, Some(StringifierOrInheritOrStatic::Static(_))) =>
            {
                Ok(Signature::Attribute {
                    value: type_value(&attr.type_.type_),
                    readonly: attr.readonly.is_some(),
                })
            }
            Self::Mixin(MixinMember::Attribute(attr)) if attr.stringifier.is_none() => {
                Ok(Signature::Attribute {
                    value: type_value(&attr.type_.type_),
                    readonly: attr.readonly.is_some(),
                })
            }
            _ => Err("unsupported operation or attribute".into()),
        }
    }
}

fn method<'a>(args: &ArgumentList<'a>, result: &ReturnType<'a>) -> Signature<'a> {
    let inputs = args
        .list
        .iter()
        .map(|arg| match arg {
            Argument::Single(arg) => ArgumentType {
                name: arg.identifier.0,
                value: type_value(&arg.type_.type_),
                optional: arg.optional.is_some(),
                variadic: false,
            },
            Argument::Variadic(arg) => ArgumentType {
                name: arg.identifier.0,
                value: type_value(&arg.type_),
                optional: false,
                variadic: true,
            },
        })
        .collect();
    let output = match result {
        ReturnType::Undefined(_) => Value::Unit,
        ReturnType::Type(ty) => type_value(ty),
    };
    Signature::Method { inputs, output }
}

fn optional(value: Value<'_>, nullable: bool) -> Value<'_> {
    if nullable {
        Value::Optional(Box::new(value))
    } else {
        value
    }
}

fn type_value<'a>(ty: &Type<'a>) -> Value<'a> {
    match ty {
        Type::Single(SingleType::NonAny(ty)) => single(ty),
        Type::Union(ty) => union(&ty.type_, ty.q_mark.is_some()),
        _ => Value::Other,
    }
}

fn single<'a>(ty: &NonAnyType<'a>) -> Value<'a> {
    match ty {
        NonAnyType::DOMString(ty) => optional(Value::Text, ty.q_mark.is_some()),
        NonAnyType::USVString(ty) => optional(Value::Text, ty.q_mark.is_some()),
        NonAnyType::Boolean(ty) => optional(Value::Bool, ty.q_mark.is_some()),
        NonAnyType::Integer(ty) => match &ty.type_ {
            IntegerType::Long(long) => optional(
                if long.unsigned.is_some() {
                    Value::UnsignedLong
                } else {
                    Value::Long
                },
                ty.q_mark.is_some(),
            ),
            _ => Value::Other,
        },
        NonAnyType::FloatingPoint(ty) => match &ty.type_ {
            FloatingPointType::Double(double) => optional(
                if double.unrestricted.is_some() {
                    Value::UnrestrictedDouble
                } else {
                    Value::Double
                },
                ty.q_mark.is_some(),
            ),
            FloatingPointType::Float(_) => Value::Other,
        },
        // HR Time declares `typedef double DOMHighResTimeStamp`.
        NonAnyType::Identifier(ty) if ty.type_.0 == "DOMHighResTimeStamp" => {
            optional(Value::Double, ty.q_mark.is_some())
        }
        // CSSOM declares `typedef DOMString CSSOMString`.
        NonAnyType::Identifier(ty) if ty.type_.0 == "CSSOMString" => {
            optional(Value::Text, ty.q_mark.is_some())
        }
        NonAnyType::Identifier(ty) => optional(Value::Object(ty.type_.0), ty.q_mark.is_some()),
        _ => Value::Other,
    }
}

fn union<'a>(ty: &UnionType<'a>, nullable: bool) -> Value<'a> {
    let choices = ty
        .body
        .list
        .iter()
        .map(|member| match member {
            UnionMemberType::Single(ty) => single(&ty.type_),
            UnionMemberType::Union(ty) => union(&ty.type_, ty.q_mark.is_some()),
        })
        .collect();
    optional(Value::Union(choices), nullable)
}
