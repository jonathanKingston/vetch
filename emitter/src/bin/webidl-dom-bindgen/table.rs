use crate::{
    bindings::{Arg, Arguments, Binding, Plan, Receiver, ResultPolicy, Rust, Scope},
    dictionary::Spec,
    idl::{Idl, Signature, Value},
};

#[derive(Clone, Copy)]
pub enum Target {
    Direct(Receiver),
    EventClosest,
    KeyboardEvent,
    MouseEvent,
    /// A narrowed event in `EVENT_HANDLES`.
    EventHandle(&'static str),
    Event,
    WindowLocation,
}

impl Target {
    fn interface(self) -> &'static str {
        match self {
            Self::Direct(receiver) => receiver.interface(),
            Self::EventClosest => "Element",
            Self::KeyboardEvent => "KeyboardEvent",
            Self::MouseEvent => "MouseEvent",
            Self::EventHandle(name) => name,
            Self::Event => "Event",
            Self::WindowLocation => "Location",
        }
    }

    fn receiver(self) -> (Scope, Option<&'static str>) {
        match self {
            Self::Direct(Receiver::Document | Receiver::Window) | Self::WindowLocation => {
                (Scope::Free, None)
            }
            Self::Direct(Receiver::QueryRoot) => (Scope::Element, Some("root")),
            Self::Direct(Receiver::TokenList) => (Scope::TokenList, Some("list")),
            Self::Direct(Receiver::Storage) => (Scope::Storage, Some("storage")),
            Self::Direct(Receiver::NodeList) => (Scope::NodeList, Some("list")),
            Self::Direct(Receiver::HtmlCollection) => (Scope::HtmlCollection, Some("collection")),
            Self::Direct(Receiver::DomRect) => (Scope::DomRect, Some("rect")),
            Self::Direct(Receiver::CssStyleDeclaration) => {
                (Scope::CssStyleDeclaration, Some("style"))
            }
            Self::Direct(Receiver::Context2d) => (Scope::Context2d, Some("context")),
            Self::Direct(Receiver::Performance) => (Scope::Performance, Some("performance")),
            Self::Direct(Receiver::Location) => (Scope::Location, Some("location")),
            Self::Direct(_) => (Scope::Element, Some("node")),
            Self::KeyboardEvent => (Scope::KeyboardEvent, Some("event")),
            Self::MouseEvent => (Scope::MouseEvent, Some("event")),
            Self::EventHandle(name) => (Scope::EventHandle(name), Some("event")),
            _ => (Scope::Event, Some("event")),
        }
    }

    fn plan(
        self,
        member: &'static str,
        access: Access,
        policy: &Overrides,
    ) -> Result<Plan, String> {
        match (self, access) {
            (Self::Direct(receiver), Access::Method) => Ok(Plan::Method(
                receiver,
                member,
                policy.call_arguments(),
                policy.result,
            )),
            (Self::Direct(receiver), Access::Read) => Ok(match policy.result {
                ResultPolicy::Int32 => Plan::ReadInt32(receiver, member),
                result => Plan::Read(receiver, member, result),
            }),
            (Self::Direct(receiver), Access::Write) => {
                Ok(Plan::Write(receiver, member, policy.call_arguments()))
            }
            (Self::EventClosest, Access::Method) => Ok(Plan::Closest(member)),
            (Self::Event, Access::Method) => Ok(Plan::EventMethod(member)),
            (Self::Event, Access::Read) => Ok(match policy.result {
                ResultPolicy::ElementTarget => Plan::EventElement(member),
                _ => Plan::EventRead(member),
            }),
            (Self::KeyboardEvent, Access::Read) => Ok(Plan::KeyboardRead(member)),
            (Self::MouseEvent, Access::Read) => Ok(Plan::MouseRead(
                member,
                matches!(policy.result, ResultPolicy::Int32),
            )),
            (Self::EventHandle(name), Access::Read) => Ok(Plan::EventHandleRead(name, member)),
            (Self::WindowLocation, Access::Read) => Ok(Plan::Hash(member)),
            _ => Err(format!(
                "unsupported dispatch for {}.{member}",
                self.interface()
            )),
        }
    }
}

#[derive(Clone, Copy)]
pub enum Access {
    Method,
    Property,
    Read,
    Write,
}

pub struct ArgumentAdapter {
    pub rust_inputs: &'static [(&'static str, Rust)],
    pub native_args: &'static [Arg],
}

pub struct Overrides {
    pub rust_name: Option<&'static str>,
    pub abi_name: Option<&'static str>,
    pub extra_wrapper: Option<(&'static str, Scope)>,
    pub receiver_name: Option<&'static str>,
    pub argument_names: &'static [&'static str],
    pub argument_types: &'static [(usize, Rust)],
    pub arity: Option<usize>,
    pub adapter: Option<ArgumentAdapter>,
    pub result: ResultPolicy,
    /// Report DOMExceptions to Rust as `Err(DomError)`.
    pub throws: bool,
}

impl Overrides {
    pub const NONE: Self = Self {
        rust_name: None,
        abi_name: None,
        extra_wrapper: None,
        receiver_name: None,
        argument_names: &[],
        argument_types: &[],
        arity: None,
        adapter: None,
        result: ResultPolicy::Native,
        throws: false,
    };

    fn call_arguments(&self) -> Arguments {
        self.adapter.as_ref().map_or(Arguments::Forward, |adapter| {
            Arguments::Explicit(adapter.native_args)
        })
    }
}

pub fn resolve(
    idl: &Idl<'_>,
    target: Target,
    member: &'static str,
    access: Access,
    policy: Overrides,
) -> Result<Vec<Binding>, String> {
    let interface = target.interface();
    let arity = matches!(access, Access::Method)
        .then_some(policy.arity)
        .flatten();
    let signature = idl.member_with_arity(interface, member, arity)?.signature;
    resolve_member(target, member, access, &policy, signature)
        .map_err(|error| format!("{interface}.{member}: {error}"))
}

/// Narrow `Event` handles to `interface`, which must inherit from Event. The
/// wrapper is web-sys `dyn_ref::<Interface>()` without the generic cast trait.
pub fn resolve_event_cast(idl: &Idl<'_>, interface: &'static str) -> Result<Binding, String> {
    if interface == "Event" || !idl.inherits(interface, "Event")? {
        return Err(format!("{interface} is not an Event subinterface"));
    }
    let result = match interface {
        "KeyboardEvent" => Rust::MaybeKeyboardEvent,
        "MouseEvent" => Rust::MaybeMouseEvent,
        name if crate::bindings::EVENT_HANDLES.contains(&name) => Rust::MaybeEvent(interface),
        _ => return Err(format!("{interface} has no js-dom handle type")),
    };
    let name = snake_case(interface);
    Ok(Binding::new(
        &format!("dyn_ref_{name}"),
        Some(&format!("dom_{name}")),
        Scope::Event,
        vec![("event".into(), Rust::U32)],
        result,
        Plan::EventCast(interface),
    ))
}

/// Project a native EventTarget pair onto web-sys's `*_with_callback` members,
/// for elements and the window, with and without an options dictionary.
pub fn resolve_listener_pair(
    idl: &Idl<'_>,
    add: &'static str,
    remove: &'static str,
    options: (&'static Spec, &'static Spec),
) -> Result<Vec<Binding>, String> {
    let kind = listener_method(idl, "EventTarget", add)?;
    listener_method(idl, "EventTarget", remove)?;
    for receiver in ["Element", "Window"] {
        listener_method(idl, receiver, add)?;
        listener_method(idl, receiver, remove)?;
    }
    let mut bindings = Vec::new();
    for (member, abi, plan, spec) in [
        (
            add,
            "add_event_listener",
            Plan::Listen { add, remove },
            options.0,
        ),
        (
            remove,
            "remove_event_listener",
            Plan::Unlisten { remove },
            options.1,
        ),
    ] {
        let Signature::Method { inputs, .. } = idl.member("EventTarget", member)?.signature else {
            return Err(format!("EventTarget.{member} must be an operation"));
        };
        if !inputs
            .get(2)
            .is_some_and(|input| input.value.admits(&Value::Object(spec.name)))
        {
            return Err(format!(
                "EventTarget.{member} must accept {} options",
                spec.name
            ));
        }
        let plain = format!("{abi}_with_callback");
        let with_options = format!("{plain}_and_{}", snake_case(spec.name));
        for (name, symbol, options) in [
            (plain, format!("dom_{abi}"), None),
            (with_options, format!("dom_{abi}_with_options"), Some(spec)),
        ] {
            let mut params = vec![
                ("node".into(), Rust::U32),
                ("type_".into(), kind),
                ("listener".into(), Rust::FunctionRef),
            ];
            params.extend(options.map(|spec| ("options".into(), Rust::Dictionary(spec))));
            let mut binding = Binding::new(
                &name,
                Some(&symbol),
                Scope::Element,
                params,
                Rust::Unit,
                plan,
            );
            binding.add_wrapper(&name, Scope::WindowTarget);
            binding.idl = Some(("EventTarget", member));
            binding.throws = true;
            bindings.push(binding);
        }
    }
    Ok(bindings)
}

/// Project a window timer pair, such as `setTimeout` and `clearTimeout`, onto
/// web-sys's callback forms. Handles are `u32` until js-dom has signed integers.
pub fn resolve_timer_pair(
    idl: &Idl<'_>,
    set: &'static str,
    clear: &'static str,
    callback: &'static str,
    names: (&'static str, &'static str),
) -> Result<[Binding; 2], String> {
    let Signature::Method { inputs, output } = idl.member("Window", set)?.signature else {
        return Err(format!("Window.{set} must be an operation"));
    };
    let handle = match output {
        Value::Long | Value::UnsignedLong => output,
        _ => return Err(format!("Window.{set} must return an integer handle")),
    };
    let timeout = match inputs.as_slice() {
        [handler] if handler.value == Value::Object(callback) && !handler.optional => false,
        [handler, timeout, rest @ ..]
            if handler.value == Value::Object(callback)
                && !handler.optional
                && timeout.value == Value::Long
                && rest.iter().all(|arg| arg.optional || arg.variadic) =>
        {
            true
        }
        _ => {
            return Err(format!(
                "Window.{set} must take a {callback} and at most an integer timeout"
            ));
        }
    };
    let Signature::Method { inputs, output } = idl.member("Window", clear)?.signature else {
        return Err(format!("Window.{clear} must be an operation"));
    };
    if !matches!(inputs.as_slice(), [id] if id.value == handle && !id.variadic)
        || output != Value::Unit
    {
        return Err(format!(
            "Window.{clear} must take the {set} handle and return undefined"
        ));
    }
    // Handles and delays are Web IDL `long`, which web-sys binds as `i32`.
    let mut params = vec![(
        if timeout { "handler" } else { "callback" }.into(),
        Rust::FunctionRef,
    )];
    if timeout {
        params.push(("timeout".into(), Rust::I32));
    }
    let (set_name, clear_name) = names;
    let mut schedule = Binding::new(
        set_name,
        Some(&format!("dom_{}", snake_case(set))),
        Scope::Window,
        params,
        Rust::I32,
        Plan::Schedule {
            set,
            clear,
            timeout,
        },
    );
    schedule.idl = Some(("Window", set));
    schedule.throws = true;
    let mut cancel = Binding::new(
        clear_name,
        Some(&format!("dom_{}", snake_case(clear))),
        Scope::Window,
        vec![("handle".into(), Rust::I32)],
        Rust::Unit,
        Plan::Cancel { set, clear },
    );
    cancel.idl = Some(("Window", clear));
    // web-sys catches cancelAnimationFrame but not clearTimeout.
    cancel.throws = !timeout;
    Ok([schedule, cancel])
}

/// `Window.fetch` followed by `Response.text`, delivered to a callback as
/// `Result<String, DomError>`. web-sys returns a `Promise` from
/// `fetch_with_str`; js-dom has no promises yet, so it takes the callback
/// that a `.then` would. Network errors (a `TypeError`) and aborts reach Rust
/// as `Err` with the error's name. An HTTP error status still has a body, as
/// with `fetch`, so it reaches Rust as `Ok`.
pub fn resolve_fetch_text(idl: &Idl<'_>, rust_name: &str) -> Result<Binding, String> {
    let Signature::Method { inputs, .. } = idl.member("Window", "fetch")?.signature else {
        return Err("Window.fetch must be an operation".into());
    };
    if !matches!(inputs.as_slice(), [input, init] if input.name == "input" && !input.optional && init.optional)
    {
        return Err("Window.fetch must take an input and optional init".into());
    }
    let Signature::Method { inputs, .. } = idl.member("Response", "text")?.signature else {
        return Err("Response.text must be an operation".into());
    };
    if !inputs.is_empty() {
        return Err("Response.text must take no arguments".into());
    }
    let mut binding = Binding::new(
        rust_name,
        Some("dom_fetch_text"),
        Scope::Window,
        vec![
            ("input".into(), Rust::Str),
            ("callback".into(), Rust::FunctionRef),
        ],
        Rust::Unit,
        Plan::FetchText {
            fetch: "fetch",
            text: "text",
        },
    );
    binding.idl = Some(("Window", "fetch"));
    Ok(binding)
}

/// `console.log` and its siblings take one string, as web-sys's `log_1`
/// takes one value. js-dom has no `JsValue`, so the value is a `&str`.
pub fn resolve_console(idl: &Idl<'_>, member: &'static str) -> Result<Binding, String> {
    let Signature::Method { inputs, output } =
        idl.namespace_operation("console", member)?.signature
    else {
        return Err(format!("console.{member} must be an operation"));
    };
    if output != Value::Unit || !matches!(inputs.as_slice(), [data] if data.variadic) {
        return Err(format!("console.{member} must take variadic data"));
    }
    let mut binding = Binding::new(
        &format!("{}_1", snake_case(member)),
        Some(&format!("dom_console_{}", snake_case(member))),
        Scope::Console,
        vec![("data_1".into(), Rust::Str)],
        Rust::Unit,
        Plan::Console(member),
    );
    binding.idl = Some(("console", member));
    Ok(binding)
}

/// `DOMStringMap`'s unnamed getter, setter and deleter, under web-sys's names
/// `get`, `set` and `delete`. The setter throws SyntaxError for a name such as
/// `a-b`; reading or deleting a missing name does not throw.
pub fn resolve_string_map(idl: &Idl<'_>, special: &'static str) -> Result<Binding, String> {
    let signature = idl.special_operation("DOMStringMap", special)?;
    let (rust_name, params, result, expected) = match special {
        "getter" => (
            "get",
            vec![("name".into(), Rust::Str)],
            Rust::MaybeString,
            (vec![Value::Text], Value::Text),
        ),
        "setter" => (
            "set",
            vec![("name".into(), Rust::Str), ("value".into(), Rust::Str)],
            Rust::Unit,
            (vec![Value::Text, Value::Text], Value::Unit),
        ),
        "deleter" => (
            "delete",
            vec![("name".into(), Rust::Str)],
            Rust::Unit,
            (vec![Value::Text], Value::Unit),
        ),
        _ => return Err(format!("DOMStringMap has no {special}")),
    };
    let Signature::Method { inputs, output } = signature else {
        return Err(format!("DOMStringMap {special} must be an operation"));
    };
    let shape = inputs
        .iter()
        .map(|input| (!input.optional && !input.variadic).then_some(&input.value))
        .collect::<Vec<_>>();
    if shape != expected.0.iter().map(Some).collect::<Vec<_>>() || output != expected.1 {
        return Err(format!(
            "DOMStringMap {special} has an unexpected signature"
        ));
    }
    let mut all = vec![("map".into(), Rust::U32)];
    all.extend(params);
    let mut binding = Binding::new(
        rust_name,
        Some(&format!("dom_dataset_{rust_name}")),
        Scope::DomStringMap,
        all,
        result,
        Plan::StringMap(special),
    );
    binding.idl = Some(("DOMStringMap", rust_name));
    binding.throws = special == "setter";
    Ok(binding)
}

fn listener_method(idl: &Idl<'_>, receiver: &str, member: &str) -> Result<Rust, String> {
    let definition = idl.member(receiver, member)?;
    if let Signature::Method { inputs, output } = &definition.signature
        && let [kind, callback, options @ ..] = inputs.as_slice()
        && kind.value == Value::Text
        && callback.value.admits(&Value::Object("EventListener"))
        && !kind.variadic
        && !callback.variadic
        && options
            .iter()
            .all(|option| option.optional || option.variadic)
        && *output == Value::Unit
    {
        return argument_type(&kind.value);
    }
    Err(format!(
        "{receiver}.{member} must accept an event kind and an EventListener callback, with any further arguments omittable, and return undefined"
    ))
}

fn resolve_member(
    target: Target,
    member: &'static str,
    access: Access,
    policy: &Overrides,
    signature: Signature<'_>,
) -> Result<Vec<Binding>, String> {
    let make = |access, inputs: &[(&str, &Value<'_>)], native_output: &Value<'_>| {
        if policy.argument_names.len() > inputs.len()
            || policy
                .argument_types
                .iter()
                .any(|(i, _)| *i >= inputs.len())
        {
            return Err("argument override is out of bounds".into());
        }
        let (scope, receiver) = target.receiver();
        let mut params: Vec<_> = receiver
            .map(|name| (policy.receiver_name.unwrap_or(name).into(), Rust::U32))
            .into_iter()
            .collect();
        if let Some(adapter) = &policy.adapter {
            params.extend(
                adapter
                    .rust_inputs
                    .iter()
                    .map(|&(name, ty)| (name.into(), ty)),
            );
        } else {
            for (i, (name, value)) in inputs.iter().enumerate() {
                let name = policy.argument_names.get(i).unwrap_or(name);
                let override_ = policy.argument_types.iter().find(|(index, _)| *index == i);
                let ty = match override_ {
                    Some((_, ty)) => *ty,
                    None => argument_type(value)?,
                };
                params.push((snake_case(name), ty));
            }
        }
        let result = match policy.result {
            ResultPolicy::Native => output_type(native_output)?,
            ResultPolicy::IgnoreNode if *native_output == Value::Object("Node") => Rust::Unit,
            ResultPolicy::Discard => Rust::Unit,
            ResultPolicy::NumericId if matches!(native_output, Value::Optional(inner) if **inner == Value::Text) => {
                Rust::U32
            }
            ResultPolicy::Int32
                if matches!(native_output, Value::Double | Value::UnrestrictedDouble) =>
            {
                Rust::I32
            }
            ResultPolicy::ElementTarget if matches!(native_output, Value::Optional(inner) if matches!(**inner, Value::Object("EventTarget" | "HTMLElement"))) => {
                Rust::MaybeElement
            }
            ResultPolicy::Nullable if *native_output == Value::Object("Storage") => {
                Rust::MaybeStorage
            }
            ResultPolicy::Nullable if *native_output == Value::Object("Performance") => {
                Rust::MaybePerformance
            }
            ResultPolicy::BoolUnion if native_output.bool_union() => Rust::Bool,
            ResultPolicy::ElementNode if matches!(native_output, Value::Optional(inner) if **inner == Value::Object("Node")) => {
                Rust::MaybeElement
            }
            ResultPolicy::Context2d if matches!(native_output, Value::Optional(inner) if **inner == Value::Object("RenderingContext")) => {
                Rust::MaybeContext2d
            }
            _ => return Err(format!("result policy cannot project {native_output:?}")),
        };

        let mut name = snake_case(member);
        if matches!(access, Access::Write) {
            name = format!("set_{name}");
        }
        let name = policy.rust_name.unwrap_or(&name);
        let plan = target.plan(member, access, policy)?;
        let mut binding = Binding::new(name, policy.abi_name, scope, params, result, plan);
        // Adapter helpers reshape the native call, so they have no IDL twin.
        if policy.adapter.is_none() {
            binding.idl = Some((target.interface(), member));
        }
        binding.throws = policy.throws;
        if let Some((alias, scope)) = policy.extra_wrapper {
            binding.add_wrapper(alias, scope);
        }
        Ok(binding)
    };
    match (access, signature) {
        (Access::Method, Signature::Method { inputs, output }) => {
            let arity = match policy.arity {
                Some(arity)
                    if arity <= inputs.len()
                        && inputs[arity..]
                            .iter()
                            .all(|input| input.optional || input.variadic) =>
                {
                    arity
                }
                Some(_) => return Err("the fixed Rust arity does not satisfy the IDL".into()),
                None if inputs.iter().any(|input| input.optional || input.variadic) => {
                    return Err(
                        "optional or variadic parameters need an explicit Rust arity".into(),
                    );
                }
                None => inputs.len(),
            };
            let args = inputs[..arity]
                .iter()
                .map(|input| (input.name, &input.value))
                .collect::<Vec<_>>();
            Ok(vec![make(Access::Method, &args, &output)?])
        }
        (Access::Method, _) => Err("expected a Web IDL operation".into()),
        (access, Signature::Attribute { value, readonly }) => {
            let mut bindings = Vec::new();
            if matches!(access, Access::Read | Access::Property) {
                bindings.push(make(Access::Read, &[], &value)?);
            }
            if matches!(access, Access::Write) || matches!(access, Access::Property) && !readonly {
                if readonly {
                    return Err("cannot generate a setter for a readonly attribute".into());
                }
                bindings.push(make(Access::Write, &[("value", &value)], &Value::Unit)?);
            }
            Ok(bindings)
        }
        _ => Err("expected a Web IDL attribute".into()),
    }
}

fn argument_type(value: &Value<'_>) -> Result<Rust, String> {
    match value {
        Value::Text => Ok(Rust::Str),
        Value::Bool => Ok(Rust::Bool),
        Value::Long => Ok(Rust::I32),
        // A restricted `double` throws on NaN and the infinities, so only an
        // unrestricted one takes any `f64`.
        Value::UnrestrictedDouble => Ok(Rust::F64),
        Value::UnsignedLong => Ok(Rust::U32),
        _ => Err(format!(
            "argument {value:?} needs an explicit Rust projection"
        )),
    }
}

fn output_type(value: &Value<'_>) -> Result<Rust, String> {
    match value {
        Value::Unit => Ok(Rust::Unit),
        Value::Text => Ok(Rust::String),
        Value::Optional(inner) if **inner == Value::Text => Ok(Rust::MaybeString),
        Value::Bool => Ok(Rust::Bool),
        Value::Long => Ok(Rust::I32),
        Value::Double | Value::UnrestrictedDouble => Ok(Rust::F64),
        Value::UnsignedLong => Ok(Rust::U32),
        Value::Object("Element") => Ok(Rust::Element),
        Value::Object("DOMTokenList") => Ok(Rust::TokenList),
        Value::Object("Storage") => Ok(Rust::Storage),
        Value::Object("NodeList") => Ok(Rust::NodeList),
        Value::Object("HTMLCollection") => Ok(Rust::HtmlCollection),
        Value::Object("DOMRect") => Ok(Rust::DomRect),
        Value::Object("CSSStyleProperties") => Ok(Rust::CssStyleDeclaration),
        Value::Object("DOMStringMap") => Ok(Rust::DomStringMap),
        Value::Object("Location") => Ok(Rust::Location),
        Value::Optional(inner) if **inner == Value::Object("Element") => Ok(Rust::MaybeElement),
        _ => Err(format!(
            "result {value:?} needs an explicit Rust projection"
        )),
    }
}

pub fn snake_case(name: &str) -> String {
    let mut result = String::new();
    let mut previous = None;
    let mut chars = name.chars().peekable();
    while let Some(ch) = chars.next() {
        if ch.is_ascii_uppercase()
            && previous.is_some_and(|prev: char| {
                prev.is_ascii_lowercase()
                    || prev.is_ascii_digit()
                    || prev.is_ascii_uppercase()
                        && chars.peek().is_some_and(char::is_ascii_lowercase)
            })
        {
            result.push('_');
        }
        result.push(ch.to_ascii_lowercase());
        previous = Some(ch);
    }
    result
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::{bindings, javascript};

    const ELEMENT: Target = Target::Direct(Receiver::Element);

    const ATTACH: Spec = Spec {
        name: "AttachOptions",
        members: &["capture", "once"],
    };
    const DETACH: Spec = Spec {
        name: "DetachOptions",
        members: &["capture"],
    };
    #[test]
    fn inherit_attribute_redeclares_one_ancestor() -> Result<(), String> {
        let idl = Idl::parse(&[(
            "geometry.idl",
            "interface DOMRectReadOnly {
                readonly attribute unrestricted double x;
                readonly attribute unrestricted double top;
            };
            interface DOMRect : DOMRectReadOnly {
                inherit attribute unrestricted double x;
            };
            interface Shadow : DOMRectReadOnly {
                attribute unrestricted double x;
            };",
        )])?;
        let rect = Target::Direct(Receiver::DomRect);
        let x = resolve(&idl, rect, "x", Access::Property, Overrides::NONE)?;
        assert_eq!(x.len(), 2);
        assert_eq!(
            x[1].params,
            vec![("rect".into(), Rust::U32), ("value".into(), Rust::F64)]
        );
        assert!(resolve(&idl, rect, "top", Access::Write, Overrides::NONE).is_err());
        assert!(idl.member("DOMRectReadOnly", "x").is_ok());
        assert!(idl.member("Shadow", "x").is_err());
        Ok(())
    }

    #[test]
    fn numbers_project_to_i32_and_f64() -> Result<(), String> {
        let idl = Idl::parse(&[(
            "test.idl",
            "interface Element {
                readonly attribute long width;
                readonly attribute unrestricted double x;
                readonly attribute double y;
                attribute unrestricted double scroll;
                attribute double strict;
                readonly attribute unsigned long long total;
                readonly attribute float narrow;
            };",
        )])?;
        let read = |member| resolve(&idl, ELEMENT, member, Access::Read, Overrides::NONE);
        assert_eq!(read("width")?[0].result, Rust::I32);
        assert_eq!(read("x")?[0].result, Rust::F64);
        assert_eq!(read("y")?[0].result, Rust::F64);
        for unsupported in ["total", "narrow"] {
            assert!(read(unsupported).is_err());
        }

        let scroll = resolve(&idl, ELEMENT, "scroll", Access::Property, Overrides::NONE)?;
        assert_eq!(scroll[1].params[1].1, Rust::F64);
        // A restricted double throws on NaN, so it does not take any f64.
        assert!(resolve(&idl, ELEMENT, "strict", Access::Write, Overrides::NONE).is_err());

        let int32 = Overrides {
            result: ResultPolicy::Int32,
            ..Overrides::NONE
        };
        let truncated = resolve(&idl, ELEMENT, "scroll", Access::Read, int32)?;
        assert_eq!(truncated[0].result, Rust::I32);
        let int32 = Overrides {
            result: ResultPolicy::Int32,
            ..Overrides::NONE
        };
        assert!(resolve(&idl, ELEMENT, "width", Access::Read, int32).is_err());
        let source = javascript::generate(&idl, &truncated).map_err(|e| e.to_string())?;
        assert!(source.contains("int32("), "{source}");

        let from_i32 = Overrides {
            argument_types: &[(0, Rust::I32)],
            ..Overrides::NONE
        };
        let write = resolve(&idl, ELEMENT, "strict", Access::Write, from_i32)?;
        javascript::generate(&idl, &write).map_err(|e| e.to_string())?;
        Ok(())
    }

    const LISTENER_IDL: &str = "
        dictionary DetachOptions { boolean capture = false; };
        dictionary AttachOptions : DetachOptions { boolean once = false; };
        interface EventTarget {
            undefined attach(DOMString type, EventListener? callback, optional (AttachOptions or boolean) options = {});
            undefined detach(DOMString type, EventListener? callback, optional (DetachOptions or boolean) options = {});
        };
        callback interface EventListener { undefined handleEvent(Event event); };
        interface Node : EventTarget {};
        interface Element : Node {};
        interface Window : EventTarget {};
    ";

    #[test]
    fn listener_pair_resolves_inherited_operations_and_keeps_rust_ownership()
    -> Result<(), Box<dyn std::error::Error>> {
        let idl = Idl::parse(&[("listener.idl", LISTENER_IDL)])?;
        let bindings = resolve_listener_pair(&idl, "attach", "detach", (&ATTACH, &DETACH))?;
        let rust = bindings::rust(&bindings, &[]);
        for member in ["add", "remove"] {
            let signature = format!(
                "pub fn {member}_event_listener_with_callback(&self, type_: &str, listener: &Function) -> Result<(), DomError>"
            );
            // One wrapper on Element and one on Window.
            assert_eq!(rust.matches(&signature).count(), 2, "{rust}");
        }
        assert!(rust.contains("dom_add_event_listener(self.raw, type_, listener.raw)"));
        assert!(rust.contains(
            "pub fn add_event_listener_with_callback_and_attach_options(&self, type_: &str, listener: &Function, options: &AttachOptions) -> Result<(), DomError>"
        ));
        assert!(rust.contains(
            "dom_add_event_listener_with_options(self.raw, type_, listener.raw, options.capture, options.once)"
        ));
        let symbols: Vec<_> = bindings.iter().map(|b| b.symbol.as_str()).collect();
        assert_eq!(
            symbols,
            [
                "dom_add_event_listener",
                "dom_add_event_listener_with_options",
                "dom_remove_event_listener",
                "dom_remove_event_listener_with_options"
            ]
        );

        let javascript = javascript::generate(&idl, &bindings)?;
        assert!(javascript.contains(r#""attach", "detach""#));
        assert!(javascript.contains(r#""capture:bool;once:bool""#));
        Ok(())
    }

    #[test]
    fn listener_pair_rejects_incompatible_removal_and_missing_window_member() -> Result<(), String>
    {
        let remove = "undefined detach(DOMString type, EventListener? callback, optional (DetachOptions or boolean) options = {})";
        for (before, after, expected) in [
            (
                remove,
                "undefined detach(DOMString type, DOMString callback)",
                "EventTarget.detach",
            ),
            (
                remove,
                "undefined detach(DOMString type, EventListener? callback, boolean capture)",
                "EventTarget.detach",
            ),
            (
                remove,
                "undefined detach(DOMString type, EventListener? callback, optional boolean capture)",
                "EventTarget.detach",
            ),
            (
                remove,
                "boolean detach(DOMString type, EventListener? callback)",
                "EventTarget.detach",
            ),
            ("Window : EventTarget", "Window", "Window.attach"),
        ] {
            let source = LISTENER_IDL.replace(before, after);
            let idl = Idl::parse(&[("listener.idl", &source)])?;
            assert!(
                resolve_listener_pair(&idl, "attach", "detach", (&ATTACH, &DETACH))
                    .err()
                    .is_some_and(|error| error.contains(expected)),
                "the pair accepted {after}"
            );
        }
        Ok(())
    }

    const TIMER_IDL: &str = "
        typedef (DOMString or Function) TimerHandler;
        callback FrameRequestCallback = undefined (DOMHighResTimeStamp time);
        interface mixin Timers {
            long setTimeout(TimerHandler handler, optional long timeout = 0, any... arguments);
            undefined clearTimeout(optional long id = 0);
        };
        interface mixin Frames {
            unsigned long requestAnimationFrame(FrameRequestCallback callback);
            undefined cancelAnimationFrame(unsigned long handle);
        };
        interface Window {};
        Window includes Timers;
        Window includes Frames;
    ";

    #[test]
    fn timer_pairs_project_web_sys_callback_forms() -> Result<(), Box<dyn std::error::Error>> {
        let idl = Idl::parse(&[("timers.idl", TIMER_IDL)])?;
        let mut bindings = Vec::from(resolve_timer_pair(
            &idl,
            "setTimeout",
            "clearTimeout",
            "TimerHandler",
            ("set_timeout", "clear_timeout"),
        )?);
        bindings.extend(resolve_timer_pair(
            &idl,
            "requestAnimationFrame",
            "cancelAnimationFrame",
            "FrameRequestCallback",
            ("request_animation_frame", "cancel_animation_frame"),
        )?);
        let rust = bindings::rust(&bindings, &[]);
        for signature in [
            "pub fn set_timeout(&self, handler: &Function, timeout: i32) -> Result<i32, DomError>",
            "pub fn clear_timeout(&self, handle: i32)",
            "pub fn request_animation_frame(&self, callback: &Function) -> Result<i32, DomError>",
            "pub fn cancel_animation_frame(&self, handle: i32) -> Result<(), DomError>",
        ] {
            assert!(rust.contains(signature), "{signature}\n{rust}");
        }
        let javascript = javascript::generate(&idl, &bindings)?;
        assert!(javascript.contains(r#""setTimeout", "clearTimeout""#));
        assert!(javascript.contains(r#""requestAnimationFrame", "cancelAnimationFrame""#));
        Ok(())
    }

    #[test]
    fn overloads_resolve_by_fixed_arity() -> Result<(), Box<dyn std::error::Error>> {
        let source = "
            interface Path2D {};
            interface mixin CanvasDrawPath {
              undefined fill(optional DOMString fillRule = \"nonzero\");
              undefined fill(Path2D path, optional DOMString fillRule = \"nonzero\");
            };
            interface CanvasRenderingContext2D {};
            CanvasRenderingContext2D includes CanvasDrawPath;
        ";
        let idl = Idl::parse(&[("canvas.idl", source)])?;
        let context = Target::Direct(Receiver::Context2d);
        let fixed = |arity| Overrides {
            arity,
            ..Overrides::NONE
        };
        let bindings = resolve(&idl, context, "fill", Access::Method, fixed(Some(0)))?;
        let rust = bindings::rust(&bindings, &[]);
        assert!(rust.contains("pub fn fill(&self) {"), "{rust}");
        let javascript = javascript::generate(&idl, &bindings)?;
        assert!(javascript.contains(r#""fill""#), "{javascript}");
        // Without a fixed arity an overloaded operation is ambiguous, and an
        // arity that both overloads accept is refused too.
        assert!(resolve(&idl, context, "fill", Access::Method, fixed(None)).is_err());
        assert!(idl.overload("CanvasRenderingContext2D", "fill", 1).is_err());
        Ok(())
    }

    const FETCH_IDL: &str = "
        interface Window {};
        interface mixin Body { Promise<USVString> text(); };
        interface Response {};
        Response includes Body;
        interface mixin WindowOrWorkerGlobalScope {};
        Window includes WindowOrWorkerGlobalScope;
        partial interface mixin WindowOrWorkerGlobalScope {
          Promise<Response> fetch(RequestInfo input, optional RequestInit init = {});
        };
    ";

    #[test]
    fn dataset_uses_the_unnamed_special_operations() -> Result<(), Box<dyn std::error::Error>> {
        const MAP: &str = "[Exposed=Window, LegacyOverrideBuiltIns]\ninterface DOMStringMap {\n  getter DOMString (DOMString name);\n  [CEReactions] setter undefined (DOMString name, DOMString value);\n  [CEReactions] deleter undefined (DOMString name);\n};\n";
        let idl = Idl::parse(&[("html.idl", MAP)])?;
        let bindings = ["getter", "setter", "deleter"]
            .map(|special| resolve_string_map(&idl, special))
            .into_iter()
            .collect::<Result<Vec<_>, _>>()?;
        let rust = bindings::rust(&bindings, &[]);
        for expected in [
            "pub fn get(&self, name: &str) -> Option<String>",
            "pub fn set(&self, name: &str, value: &str) -> Result<(), DomError>",
            "pub fn delete(&self, name: &str) {",
        ] {
            assert!(rust.contains(expected), "{rust}");
        }
        // A changed signature or a missing deleter is refused.
        for (before, after) in [
            ("getter DOMString", "getter DOMString?"),
            ("[CEReactions] deleter undefined (DOMString name);\n", ""),
        ] {
            let changed = MAP.replace(before, after);
            let idl = Idl::parse(&[("html.idl", &changed)])?;
            assert!(
                ["getter", "deleter"]
                    .iter()
                    .any(|special| resolve_string_map(&idl, special).is_err()),
                "{after}"
            );
        }
        Ok(())
    }

    #[test]
    fn console_log_takes_one_string() -> Result<(), Box<dyn std::error::Error>> {
        const CONSOLE: &str = "[Exposed=Window]\nnamespace console {\n  undefined log(any... data);\n  undefined assert(optional boolean condition = false, any... data);\n};\n";
        let idl = Idl::parse(&[("console.idl", CONSOLE)])?;
        let bindings = [resolve_console(&idl, "log")?];
        let rust = bindings::rust(&bindings, &[]);
        assert!(
            rust.contains("safe fn dom_console_log(data_1: &str);"),
            "{rust}"
        );
        assert!(rust.contains("pub mod console {"), "{rust}");
        assert!(rust.contains("    pub fn log_1(data_1: &str) {"), "{rust}");
        let javascript = javascript::generate(&idl, &bindings)?;
        assert!(javascript.contains(r#"consoleCall("log""#), "{javascript}");
        // Only a member whose sole argument is variadic data qualifies.
        assert!(resolve_console(&idl, "assert").is_err());
        assert!(resolve_console(&idl, "table").is_err());
        Ok(())
    }

    #[test]
    fn fetch_text_takes_a_callback() -> Result<(), Box<dyn std::error::Error>> {
        let idl = Idl::parse(&[("fetch.idl", FETCH_IDL)])?;
        let bindings = [resolve_fetch_text(&idl, "fetch_text_with_str")?];
        let rust = bindings::rust(&bindings, &[]);
        assert!(
            rust.contains("safe fn dom_fetch_text(input: &str, callback: u32);"),
            "{rust}"
        );
        assert!(
            rust.contains("pub fn fetch_text_with_str(&self, input: &str, callback: &Function)"),
            "{rust}"
        );
        let javascript = javascript::generate(&idl, &bindings)?;
        assert!(javascript.contains(r#""fetch", "text""#), "{javascript}");
        // A fetch without an input, or a body reader that takes arguments, is refused.
        for (before, after) in [
            ("RequestInfo input,", ""),
            ("text();", "text(DOMString encoding);"),
        ] {
            let changed = FETCH_IDL.replace(before, after);
            let idl = Idl::parse(&[("fetch.idl", &changed)])?;
            assert!(
                resolve_fetch_text(&idl, "fetch_text_with_str").is_err(),
                "{after}"
            );
        }
        Ok(())
    }

    #[test]
    fn timer_pairs_reject_mismatched_idl() -> Result<(), String> {
        for (before, after) in [
            ("long setTimeout", "undefined setTimeout"),
            (
                "TimerHandler handler, optional",
                "DOMString handler, optional",
            ),
            (
                "undefined clearTimeout(optional long id = 0)",
                "undefined clearTimeout(DOMString id)",
            ),
        ] {
            let source = TIMER_IDL.replace(before, after);
            let idl = Idl::parse(&[("timers.idl", &source)])?;
            assert!(
                resolve_timer_pair(
                    &idl,
                    "setTimeout",
                    "clearTimeout",
                    "TimerHandler",
                    ("s", "c")
                )
                .is_err(),
                "accepted {after}"
            );
        }
        Ok(())
    }

    #[test]
    fn input_events_narrow_and_read() -> Result<(), Box<dyn std::error::Error>> {
        let idl = Idl::parse(&[(
            "events.idl",
            "interface EventTarget {};
             interface Event {};
             interface UIEvent : Event {};
             interface InputEvent : UIEvent {
               readonly attribute DOMString? data;
               readonly attribute boolean isComposing;
             };
             interface FocusEvent : UIEvent {
               readonly attribute EventTarget? relatedTarget;
             };",
        )])?;
        let cast = resolve_event_cast(&idl, "InputEvent")?;
        let data = resolve(
            &idl,
            Target::EventHandle("InputEvent"),
            "data",
            Access::Read,
            Overrides::NONE,
        )?;
        let related = resolve(
            &idl,
            Target::EventHandle("FocusEvent"),
            "relatedTarget",
            Access::Read,
            Overrides {
                result: ResultPolicy::ElementTarget,
                ..Overrides::NONE
            },
        )?;
        let all = [vec![cast], data, related]
            .into_iter()
            .flatten()
            .collect::<Vec<_>>();
        let rust = bindings::rust(&all, &[]);
        for expected in [
            "pub fn dyn_ref_input_event(&self) -> Option<InputEvent> {\n        optional_input_event(dom_input_event(self.raw))",
            "impl InputEvent {\n    pub fn data(&self) -> Option<String>",
            "impl FocusEvent {\n    pub fn related_target(&self) -> Option<Element> {\n        optional_element(",
        ] {
            assert!(rust.contains(expected), "{rust}");
        }
        let javascript = javascript::generate(&idl, &all)?;
        assert!(
            javascript.contains(r#""InputEvent", "data""#),
            "{javascript}"
        );
        // An event without a js-dom handle type is refused.
        assert!(resolve_event_cast(&idl, "UIEvent").is_err());
        Ok(())
    }

    #[test]
    fn event_cast_requires_an_event_subinterface() -> Result<(), Box<dyn std::error::Error>> {
        let idl = Idl::parse(&[(
            "events.idl",
            "interface Event {};
             interface UIEvent : Event {};
             interface KeyboardEvent : UIEvent {};",
        )])?;
        let cast = resolve_event_cast(&idl, "KeyboardEvent")?;
        assert_eq!(cast.symbol, "dom_keyboard_event");
        assert!(bindings::rust(&[cast], &[]).contains(
            "pub fn dyn_ref_keyboard_event(&self) -> Option<KeyboardEvent> {\n        optional_keyboard_event(dom_keyboard_event(self.raw))"
        ));
        assert!(resolve_event_cast(&idl, "Event").is_err());

        let detached = Idl::parse(&[(
            "events.idl",
            "interface Event {}; interface KeyboardEvent {};",
        )])?;
        assert!(resolve_event_cast(&detached, "KeyboardEvent").is_err());
        Ok(())
    }

    #[test]
    fn operation_signature_tracks_the_parsed_idl() -> Result<(), String> {
        for (declaration, argument, result) in [
            (
                "Element? findEntry(DOMString entryName);",
                ("entry_name", Rust::Str),
                Rust::MaybeElement,
            ),
            (
                "Element findEntry(boolean includeHidden);",
                ("include_hidden", Rust::Bool),
                Rust::Element,
            ),
            (
                "DOMString? findEntry(DOMString entryName);",
                ("entry_name", Rust::Str),
                Rust::MaybeString,
            ),
        ] {
            let source = format!("interface Element {{ {declaration} }};");
            let idl = Idl::parse(&[("test.idl", &source)])?;
            let bindings = resolve(&idl, ELEMENT, "findEntry", Access::Method, Overrides::NONE)?;
            assert_eq!(bindings[0].symbol, "dom_find_entry");
            assert_eq!(bindings[0].params[1], (argument.0.into(), argument.1));
            assert_eq!(bindings[0].result, result);
        }
        Ok(())
    }

    #[test]
    fn property_generation_follows_readonly() -> Result<(), String> {
        let idl = Idl::parse(&[(
            "test.idl",
            "interface Element {
                attribute DOMString userLabel;
                readonly attribute boolean active;
            };",
        )])?;
        let bindings = resolve(
            &idl,
            ELEMENT,
            "userLabel",
            Access::Property,
            Overrides::NONE,
        )?;
        assert_eq!(bindings.len(), 2);
        assert_eq!(bindings[0].symbol, "dom_user_label");
        assert_eq!(bindings[0].result, Rust::String);
        assert_eq!(bindings[1].symbol, "dom_set_user_label");
        assert_eq!(bindings[1].params[1], ("value".into(), Rust::Str));

        let bindings = resolve(&idl, ELEMENT, "active", Access::Property, Overrides::NONE)?;
        assert_eq!(bindings.len(), 1);
        assert_eq!(bindings[0].result, Rust::Bool);
        assert!(resolve(&idl, ELEMENT, "active", Access::Write, Overrides::NONE).is_err());
        Ok(())
    }

    #[test]
    fn only_32_bit_longs_project_to_integers() -> Result<(), String> {
        let idl = Idl::parse(&[(
            "test.idl",
            "interface Element {
                readonly attribute unsigned long size;
                readonly attribute long offset;
                readonly attribute unsigned long long total;
            };",
        )])?;
        let bindings = resolve(&idl, ELEMENT, "size", Access::Read, Overrides::NONE)?;
        assert_eq!(bindings[0].result, Rust::U32);
        let offset = resolve(&idl, ELEMENT, "offset", Access::Read, Overrides::NONE)?;
        assert_eq!(offset[0].result, Rust::I32);
        assert!(resolve(&idl, ELEMENT, "total", Access::Read, Overrides::NONE).is_err());
        Ok(())
    }

    #[test]
    fn nullable_text_projection_is_explicit_and_checked_against_idl()
    -> Result<(), Box<dyn std::error::Error>> {
        let idl = Idl::parse(&[(
            "test.idl",
            "interface Element { attribute DOMString? textContent; };",
        )])?;
        assert!(resolve(&idl, ELEMENT, "textContent", Access::Write, Overrides::NONE).is_err());
        let bindings = resolve(
            &idl,
            ELEMENT,
            "textContent",
            Access::Write,
            Overrides {
                rust_name: Some("set_text"),
                abi_name: Some("dom_text"),
                argument_names: &["text"],
                argument_types: &[(0, Rust::Str)],
                ..Overrides::NONE
            },
        )?;
        assert!(bindings::rust(&bindings, &[]).contains("pub fn set_text(&self, text: &str)"));
        assert!(javascript::generate(&idl, &bindings).is_ok());

        let incompatible = Idl::parse(&[(
            "test.idl",
            "interface Element { attribute boolean textContent; };",
        )])?;
        assert!(javascript::generate(&incompatible, &bindings).is_err());
        Ok(())
    }

    #[test]
    fn named_special_operations_resolve_by_name() -> Result<(), String> {
        let idl = Idl::parse(&[(
            "test.idl",
            "interface Storage {
                getter DOMString? getItem(DOMString key);
                legacycaller undefined call();
            };",
        )])?;
        let storage = Target::Direct(Receiver::Storage);
        let bindings = resolve(&idl, storage, "getItem", Access::Method, Overrides::NONE)?;
        assert_eq!(bindings[0].params[0], ("storage".into(), Rust::U32));
        assert_eq!(bindings[0].result, Rust::MaybeString);
        assert!(resolve(&idl, storage, "call", Access::Method, Overrides::NONE).is_err());
        Ok(())
    }

    #[test]
    fn boolean_unions_read_as_bool_only_by_policy() -> Result<(), Box<dyn std::error::Error>> {
        let source = "interface Element {
            attribute (boolean or unrestricted double or DOMString)? hidden;
            attribute (double or DOMString) width;
        };";
        let idl = Idl::parse(&[("test.idl", source)])?;
        let read = |member, result| {
            resolve(
                &idl,
                ELEMENT,
                member,
                Access::Read,
                Overrides {
                    result,
                    ..Overrides::NONE
                },
            )
        };
        assert!(read("hidden", ResultPolicy::Native).is_err());
        assert!(read("width", ResultPolicy::BoolUnion).is_err());
        let bindings = read("hidden", ResultPolicy::BoolUnion)?;
        assert_eq!(bindings[0].result, Rust::Bool);
        let module = javascript::generate(&idl, &bindings)?;
        assert!(module.contains("truthy"));

        // The generated reader still checks the attribute it is given.
        let plain = Idl::parse(&[(
            "test.idl",
            "interface Element { attribute boolean hidden; };",
        )])?;
        assert!(javascript::generate(&plain, &bindings).is_err());
        Ok(())
    }

    #[test]
    fn indexed_getters_and_unsigned_lengths_project_to_u32()
    -> Result<(), Box<dyn std::error::Error>> {
        let idl = Idl::parse(&[(
            "test.idl",
            "interface Node {};
            interface NodeList {
                getter Node? item(unsigned long index);
                readonly attribute unsigned long length;
                readonly attribute long offset;
            };",
        )])?;
        let list = Target::Direct(Receiver::NodeList);
        let length = resolve(&idl, list, "length", Access::Read, Overrides::NONE)?;
        assert_eq!(length[0].result, Rust::U32);
        // js-dom has no Node handle, so a Node? item needs the Element projection.
        assert!(resolve(&idl, list, "item", Access::Method, Overrides::NONE).is_err());
        let item = resolve(
            &idl,
            list,
            "item",
            Access::Method,
            Overrides {
                result: ResultPolicy::ElementNode,
                ..Overrides::NONE
            },
        )?;
        assert_eq!(item[0].params[1], ("index".into(), Rust::U32));
        assert_eq!(item[0].result, Rust::MaybeElement);
        let javascript = javascript::generate(&idl, &item)?;
        assert!(javascript.contains("putElement"));
        // Signed `long` projects to i32.
        let offset = resolve(&idl, list, "offset", Access::Read, Overrides::NONE)?;
        assert_eq!(offset[0].result, Rust::I32);
        Ok(())
    }

    #[test]
    fn optional_arguments_need_an_explicit_arity() -> Result<(), String> {
        let idl = Idl::parse(&[(
            "test.idl",
            "interface Element { undefined show(DOMString name, optional boolean force); };",
        )])?;
        let show = |arity| {
            resolve(
                &idl,
                ELEMENT,
                "show",
                Access::Method,
                Overrides {
                    arity,
                    ..Overrides::NONE
                },
            )
        };
        assert!(show(None).is_err());
        assert!(show(Some(0)).is_err());
        assert_eq!(show(Some(1))?[0].params.len(), 2);
        Ok(())
    }
}
