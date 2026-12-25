use js_tooling::{Binary, Expr, ModuleBuilder, Stmt, Symbol};
use std::{collections::BTreeMap, error::Error};

use crate::{
    bindings::{Arg, Binding, HEADER, Plan, Receiver, ResultPolicy, Rust},
    dictionary::{self, Spec},
    idl::{Idl, Signature, Value},
};

const CAPABILITIES: &[&str] = &[
    "documentRoot",
    "windowRoot",
    "queryRoot",
    "element",
    "htmlElement",
    "inlineStyleElement",
    "input",
    "tokenList",
    "storage",
    "nodeList",
    "htmlCollection",
    "domRect",
    "styleDeclaration",
    "canvas",
    "context2d",
    "putContext2d",
    "performance",
    "consoleCall",
    "stringMap",
    "eventHandleRead",
    "location",
    "stringMapCall",
    "invoke",
    "read",
    "write",
    "put",
    "putElement",
    "stringify",
    "number",
    "int32",
    "optional",
    "truthy",
    "same",
    "ignore",
    "attempt",
    "eventClosest",
    "keyboardRead",
    "mouseRead",
    "eventCast",
    "eventRead",
    "eventElement",
    "eventMethod",
    "listen",
    "unlisten",
    "schedule",
    "cancel",
    "fetchText",
    "dictionary",
];

type Capabilities = BTreeMap<&'static str, Symbol>;

pub fn generate(idl: &Idl<'_>, bindings: &[Binding]) -> Result<String, Box<dyn Error>> {
    let mut module = ModuleBuilder::new();
    let bind = module.symbol("bindDom")?;
    let capability = module.symbol("capability")?;
    let register = module.symbol("register")?;
    let mut body = Vec::new();
    let mut caps = BTreeMap::new();
    for &name in CAPABILITIES {
        let symbol = module.symbol(name)?;
        let initializer = Expr::call(Expr::local(&capability), vec![Expr::string(name)]);
        body.push(Stmt::constant(&symbol, initializer));
        caps.insert(name, symbol);
    }
    for binding in bindings {
        let function = module.symbol(&binding.symbol)?;
        // One symbol per ABI parameter, grouped by Rust parameter: a
        // dictionary has one per member.
        let mut groups = Vec::new();
        let mut abi = binding.abi_params().into_iter();
        for (_, ty) in &binding.params {
            let width = match ty {
                Rust::Dictionary(spec) => spec.members.len(),
                _ => 1,
            };
            let group = abi
                .by_ref()
                .take(width)
                .map(|(name, _)| module.symbol(&name))
                .collect::<Result<Vec<_>, _>>()?;
            groups.push(group);
        }
        let params: Vec<_> = groups.iter().flatten().cloned().collect();
        let operation = lower(idl, binding, &groups, &caps)
            .map_err(|error| format!("{}: {error}", binding.symbol))?;
        let statement = if binding.result == Rust::Unit && !binding.throws {
            Stmt::expression(operation)
        } else {
            Stmt::return_(operation)
        };
        // The registrar can inspect the name, arity and prototype of each wrapper.
        let wrapper = Expr::named_function(&function, params, vec![statement]);
        body.push(Stmt::expression(Expr::call(
            Expr::local(&register),
            vec![Expr::string(&binding.symbol), wrapper],
        )));
    }
    let bind_function = Stmt::function(&bind, vec![capability, register], body);
    let output = module.finish(vec![bind_function], vec![("bindDom".into(), bind)])?;
    Ok(format!("{HEADER}{}", output.source()))
}

fn call(caps: &Capabilities, capability: &str, args: Vec<Expr>) -> Expr {
    Expr::call(Expr::local(&caps[capability]), args)
}

fn receiver(kind: Receiver, params: &[Symbol], caps: &Capabilities) -> Expr {
    let name = match kind {
        Receiver::Document => return call(caps, "documentRoot", vec![]),
        Receiver::Window => return call(caps, "windowRoot", vec![]),
        Receiver::QueryRoot => "queryRoot",
        Receiver::Element => "element",
        Receiver::Html => "htmlElement",
        Receiver::InlineStyle => "inlineStyleElement",
        Receiver::Input => "input",
        Receiver::TokenList => "tokenList",
        Receiver::Storage => "storage",
        Receiver::NodeList => "nodeList",
        Receiver::HtmlCollection => "htmlCollection",
        Receiver::DomRect => "domRect",
        Receiver::CssStyleDeclaration => "styleDeclaration",
        Receiver::Canvas => "canvas",
        Receiver::Context2d => "context2d",
        Receiver::Performance => "performance",
        Receiver::Location => "location",
    };
    call(caps, name, vec![Expr::local(&params[0])])
}

fn argument(
    idl: &Idl<'_>,
    arg: Arg,
    binding: &Binding,
    groups: &[Vec<Symbol>],
    caps: &Capabilities,
) -> Result<Expr, String> {
    Ok(match arg {
        Arg::Forward(i) => match binding.params[i].1 {
            Rust::ElementRef => call(caps, "element", vec![Expr::local(&groups[i][0])]),
            Rust::Dictionary(spec) => dictionary_value(idl, spec, &groups[i], caps)?,
            _ => Expr::local(&groups[i][0]),
        },
        Arg::Stringify(i) => call(caps, "stringify", vec![Expr::local(&groups[i][0])]),
        Arg::Literal(text) => Expr::string(text),
    })
}

/// Build the native dictionary from its member codes at the call.
fn dictionary_value(
    idl: &Idl<'_>,
    spec: &'static Spec,
    members: &[Symbol],
    caps: &Capabilities,
) -> Result<Expr, String> {
    let resolved = dictionary::resolve(idl, spec)?;
    let mut arguments = vec![Expr::string(resolved.runtime_spec())];
    arguments.extend(members.iter().map(Expr::local));
    Ok(call(caps, "dictionary", arguments))
}

fn argument_type(arg: Arg, binding: &Binding) -> Result<Value<'static>, String> {
    match arg {
        Arg::Forward(i) => match binding.params[i].1 {
            Rust::Str | Rust::StaticStr | Rust::String => Ok(Value::Text),
            Rust::Bool => Ok(Value::Bool),
            Rust::I32 => Ok(Value::Long),
            Rust::F64 => Ok(Value::UnrestrictedDouble),
            Rust::U32 => Ok(Value::UnsignedLong),
            Rust::ElementRef => Ok(Value::Object("Node")),
            Rust::Dictionary(spec) => Ok(Value::Object(spec.name)),
            _ => Err("argument needs an explicit native projection".into()),
        },
        Arg::Stringify(i) if binding.params[i].1 == Rust::U32 => Ok(Value::Text),
        Arg::Literal(_) => Ok(Value::Text),
        _ => Err("argument disagrees with its native projection".into()),
    }
}

fn lower(
    idl: &Idl<'_>,
    binding: &Binding,
    groups: &[Vec<Symbol>],
    caps: &Capabilities,
) -> Result<Expr, String> {
    let params: Vec<_> = groups.iter().map(|group| group[0].clone()).collect();
    let params = params.as_slice();
    let local = |i: usize| Expr::local(&params[i]);
    let native = match binding.plan {
        Plan::Method(kind, name, arguments, policy) => {
            let args = arguments.for_call(kind, params.len());
            let inputs = args
                .iter()
                .map(|&arg| argument_type(arg, binding))
                .collect::<Result<Vec<_>, _>>()?;
            let output = match policy {
                ResultPolicy::Native => result_type(binding.result)?,
                ResultPolicy::IgnoreNode => Value::Object("Node"),
                ResultPolicy::Discard => match idl.member(kind.interface(), name)?.signature {
                    Signature::Method { output, .. } => output,
                    Signature::Attribute { .. } => {
                        return Err("only operations can discard their result".into());
                    }
                },
                ResultPolicy::NumericId => optional(Value::Text),
                ResultPolicy::ElementNode => optional(Value::Object("Node")),
                ResultPolicy::Context2d => optional(Value::Object("RenderingContext")),
                ResultPolicy::ElementTarget | ResultPolicy::Int32 | ResultPolicy::Nullable => {
                    return Err("only attribute reads use this result policy".into());
                }
                ResultPolicy::BoolUnion => {
                    return Err("only attribute reads project boolean unions".into());
                }
            };
            let member = method(idl, kind.interface(), name, &inputs, &output)?;
            if matches!(kind, Receiver::QueryRoot) {
                method(idl, Receiver::Document.interface(), name, &inputs, &output)?;
            }
            let mut arguments = vec![receiver(kind, params, caps), Expr::string(member)];
            for &arg in &args {
                arguments.push(argument(idl, arg, binding, groups, caps)?);
            }
            let lifted = match policy {
                ResultPolicy::Native
                | ResultPolicy::ElementTarget
                | ResultPolicy::Int32
                | ResultPolicy::Nullable => lifter(binding.result),
                // A throwing call still returns `{ ok }`, so drop the node there.
                ResultPolicy::IgnoreNode => binding.throws.then_some("ignore"),
                ResultPolicy::Discard => Some("ignore"),
                ResultPolicy::NumericId => Some("number"),
                ResultPolicy::BoolUnion => unreachable!("rejected above"),
                ResultPolicy::ElementNode => Some("putElement"),
                ResultPolicy::Context2d => Some("putContext2d"),
            };
            emit(caps, binding, "invoke", arguments, lifted)
        }
        Plan::Read(kind, name, ResultPolicy::BoolUnion) => {
            if binding.result != Rust::Bool {
                return Err("boolean unions project only to bool".into());
            }
            let member = bool_union(idl, kind.interface(), name)?;
            emit(
                caps,
                binding,
                "read",
                vec![receiver(kind, params, caps), Expr::string(member)],
                Some("truthy"),
            )
        }
        Plan::Read(kind, name, _) => {
            let member = read(idl, kind.interface(), name, &result_type(binding.result)?)?;
            emit(
                caps,
                binding,
                "read",
                vec![receiver(kind, params, caps), Expr::string(member)],
                lifter(binding.result),
            )
        }
        Plan::ReadInt32(kind, name) => {
            if binding.result != Rust::I32 {
                return Err("an int32 read projects only to i32".into());
            }
            let member = read(idl, kind.interface(), name, &Value::UnrestrictedDouble)?;
            emit(
                caps,
                binding,
                "read",
                vec![receiver(kind, params, caps), Expr::string(member)],
                Some("int32"),
            )
        }
        Plan::Write(kind, name, arguments) => {
            let args = arguments.for_call(kind, params.len());
            let [source] = args.as_slice() else {
                return Err("attribute setter needs exactly one argument".into());
            };
            let member = attribute(
                idl,
                kind.interface(),
                name,
                &argument_type(*source, binding)?,
                true,
            )?;
            emit(
                caps,
                binding,
                "write",
                vec![
                    receiver(kind, params, caps),
                    Expr::string(member),
                    argument(idl, *source, binding, groups, caps)?,
                ],
                None,
            )
        }
        Plan::Closest(name) => {
            let target = read(
                idl,
                "Event",
                "target",
                &optional(Value::Object("EventTarget")),
            )?;
            let [_, _] = params else {
                return Err("event closest requires one selector argument".into());
            };
            let args = [argument_type(Arg::Forward(1), binding)?];
            let closest = method(idl, "Element", name, &args, &result_type(binding.result)?)?;
            emit(
                caps,
                binding,
                "eventClosest",
                vec![
                    local(0),
                    local(1),
                    Expr::string(target),
                    Expr::string(closest),
                ],
                lifter(binding.result),
            )
        }
        Plan::EventCast(interface) => {
            let handle = match interface {
                "KeyboardEvent" => Rust::MaybeKeyboardEvent,
                "MouseEvent" => Rust::MaybeMouseEvent,
                name if crate::bindings::EVENT_HANDLES.contains(&name) => {
                    Rust::MaybeEvent(interface)
                }
                _ => return Err(format!("{interface} has no js-dom handle type")),
            };
            if binding.result != handle || binding.throws {
                return Err("event casts return an optional event handle".into());
            }
            call(caps, "eventCast", vec![local(0), Expr::string(interface)])
        }
        Plan::KeyboardRead(name) => {
            let member = read(idl, "KeyboardEvent", name, &result_type(binding.result)?)?;
            emit(
                caps,
                binding,
                "keyboardRead",
                vec![local(0), Expr::string(member)],
                None,
            )
        }
        Plan::EventHandleRead(interface, name) => {
            let (member, lift) = if binding.result == Rust::MaybeElement {
                // relatedTarget is an EventTarget, submitter an HTMLElement.
                let member = read(
                    idl,
                    interface,
                    name,
                    &optional(Value::Object("EventTarget")),
                )
                .or_else(|_| {
                    read(
                        idl,
                        interface,
                        name,
                        &optional(Value::Object("HTMLElement")),
                    )
                })?;
                (member, Some("putElement"))
            } else {
                let member = read(idl, interface, name, &result_type(binding.result)?)?;
                (member, lifter(binding.result))
            };
            emit(
                caps,
                binding,
                "eventHandleRead",
                vec![local(0), Expr::string(interface), Expr::string(member)],
                lift,
            )
        }
        Plan::MouseRead(name, truncate) => {
            if truncate && binding.result != Rust::I32 {
                return Err("a truncated mouse read projects only to i32".into());
            }
            let expected = if truncate {
                Value::UnrestrictedDouble
            } else {
                result_type(binding.result)?
            };
            // Browsers that ship fractional pointer coordinates return them
            // even where the IDL says `long`, so every i32 read is truncated
            // as a Wasm i32 import would be.
            let lift = (binding.result == Rust::I32).then_some("int32");
            let member = read(idl, "MouseEvent", name, &expected)?;
            emit(
                caps,
                binding,
                "mouseRead",
                vec![local(0), Expr::string(member)],
                lift,
            )
        }
        Plan::EventMethod(name) => {
            let [_] = params else {
                return Err("event methods take no arguments".into());
            };
            let member = method(idl, "Event", name, &[], &result_type(binding.result)?)?;
            emit(
                caps,
                binding,
                "eventMethod",
                vec![local(0), Expr::string(member)],
                None,
            )
        }
        Plan::EventRead(name) => {
            let member = read(idl, "Event", name, &result_type(binding.result)?)?;
            emit(
                caps,
                binding,
                "eventRead",
                vec![local(0), Expr::string(member)],
                None,
            )
        }
        Plan::EventElement(name) => {
            if binding.result != Rust::MaybeElement {
                return Err("event targets project only to Option<Element>".into());
            }
            let member = read(idl, "Event", name, &optional(Value::Object("EventTarget")))?;
            emit(
                caps,
                binding,
                "eventElement",
                vec![local(0), Expr::string(member)],
                lifter(binding.result),
            )
        }
        Plan::Hash(name) => {
            let location = read(idl, "Window", "location", &Value::Object("Location"))?;
            let hash = read(idl, "Location", name, &result_type(binding.result)?)?;
            let window = call(caps, "windowRoot", vec![]);
            let location = call(caps, "read", vec![window, Expr::string(location)]);
            emit(
                caps,
                binding,
                "read",
                vec![location, Expr::string(hash)],
                None,
            )
        }
        Plan::TextEq if binding.throws => {
            return Err("this js-dom helper cannot report DOM exceptions".into());
        }
        Plan::Listen { add, remove } => {
            let mut arguments = vec![
                local(0),
                local(1),
                local(2),
                Expr::string(add),
                Expr::string(remove),
            ];
            arguments.extend(listener_options(idl, binding, groups, caps)?);
            emit(caps, binding, "listen", arguments, None)
        }
        Plan::Unlisten { remove } => {
            let mut arguments = vec![local(0), local(1), local(2), Expr::string(remove)];
            arguments.extend(listener_options(idl, binding, groups, caps)?);
            emit(caps, binding, "unlisten", arguments, None)
        }
        Plan::Schedule {
            set,
            clear,
            timeout,
        } => {
            // `schedule(callback, set, clear, ...delay)`: an animation frame has no delay.
            let mut arguments = vec![local(0), Expr::string(set), Expr::string(clear)];
            match (timeout, params) {
                (true, [_, _]) => arguments.push(local(1)),
                (false, [_]) => {}
                _ => return Err("timers take a callback and, for setTimeout, a delay".into()),
            }
            emit(caps, binding, "schedule", arguments, None)
        }
        Plan::Cancel { set, clear } => emit(
            caps,
            binding,
            "cancel",
            vec![local(0), Expr::string(set), Expr::string(clear)],
            None,
        ),
        Plan::FetchText { fetch, text } => emit(
            caps,
            binding,
            "fetchText",
            vec![local(0), local(1), Expr::string(fetch), Expr::string(text)],
            None,
        ),
        Plan::Console(name) => {
            let Signature::Method { inputs, output } =
                idl.namespace_operation("console", name)?.signature
            else {
                return Err("console members are operations".into());
            };
            if output != Value::Unit || !matches!(inputs.as_slice(), [data] if data.variadic) {
                return Err(format!("console.{name} must take variadic data"));
            }
            emit(
                caps,
                binding,
                "consoleCall",
                vec![Expr::string(name), local(0)],
                None,
            )
        }
        Plan::StringMap(special) => {
            // The table checked the signature; check the IDL still has it.
            idl.special_operation("DOMStringMap", special)?;
            let mut args = vec![
                Expr::string(special),
                call(caps, "stringMap", vec![local(0)]),
                local(1),
            ];
            if special == "setter" {
                args.push(local(2));
            }
            let lift = (special == "getter").then_some("optional");
            emit(caps, binding, "stringMapCall", args, lift)
        }
        Plan::TextEq => Expr::binary(Binary::Equal, local(0), local(1)),
    };
    Ok(native)
}

/// A listener call is `(target, type, callback)`, optionally followed by an
/// options dictionary, which must be a member argument of the native method.
fn listener_options(
    idl: &Idl<'_>,
    binding: &Binding,
    groups: &[Vec<Symbol>],
    caps: &Capabilities,
) -> Result<Option<Expr>, String> {
    match binding.params.as_slice() {
        [_, _, (_, Rust::FunctionRef)] => Ok(None),
        [_, _, (_, Rust::FunctionRef), (_, Rust::Dictionary(spec))] => {
            Ok(Some(dictionary_value(idl, spec, &groups[3], caps)?))
        }
        _ => Err("listeners take a target, an event type, a callback and maybe options".into()),
    }
}

fn optional(value: Value<'static>) -> Value<'static> {
    Value::Optional(Box::new(value))
}

fn result_type(ty: Rust) -> Result<Value<'static>, String> {
    match ty {
        Rust::Unit => Ok(Value::Unit),
        Rust::Bool => Ok(Value::Bool),
        Rust::I32 => Ok(Value::Long),
        Rust::F64 => Ok(Value::UnrestrictedDouble),
        Rust::U32 => Ok(Value::UnsignedLong),
        Rust::String => Ok(Value::Text),
        Rust::MaybeString => Ok(optional(Value::Text)),
        Rust::Element => Ok(Value::Object("Element")),
        Rust::TokenList => Ok(Value::Object("DOMTokenList")),
        Rust::Storage => Ok(Value::Object("Storage")),
        // The standard attribute is non-null. `None` mirrors web-sys, and the
        // host lifts a null value to handle 0 like any other handle.
        Rust::MaybeStorage => Ok(Value::Object("Storage")),
        Rust::NodeList => Ok(Value::Object("NodeList")),
        Rust::HtmlCollection => Ok(Value::Object("HTMLCollection")),
        Rust::DomRect => Ok(Value::Object("DOMRect")),
        // The standard attribute is non-null; `None` mirrors web-sys.
        Rust::MaybePerformance => Ok(Value::Object("Performance")),
        Rust::DomStringMap => Ok(Value::Object("DOMStringMap")),
        Rust::Location => Ok(Value::Object("Location")),
        // `style` is a CSSStyleProperties, which inherits CSSStyleDeclaration.
        Rust::CssStyleDeclaration => Ok(Value::Object("CSSStyleProperties")),
        Rust::MaybeElement => Ok(optional(Value::Object("Element"))),
        _ => Err("result needs an explicit native projection".into()),
    }
}

/// Name the capability that turns a native result into its Rust wire form.
fn lifter(result: Rust) -> Option<&'static str> {
    match result {
        Rust::Element
        | Rust::MaybeElement
        | Rust::TokenList
        | Rust::Storage
        | Rust::MaybeStorage
        | Rust::NodeList
        | Rust::HtmlCollection
        | Rust::DomRect
        | Rust::CssStyleDeclaration
        | Rust::MaybePerformance
        | Rust::DomStringMap
        | Rust::Location => Some("put"),
        // Rust receives `Option<String>` as the emitter's `null` or `{ value }` form.
        Rust::MaybeString => Some("optional"),
        _ => None,
    }
}

/// Call a platform capability and lift its result. A throwing member runs the
/// capability through `attempt`, which reports a DOMException as `{ err }` and
/// a lifted success as `{ ok }`.
fn emit(
    caps: &Capabilities,
    binding: &Binding,
    capability: &str,
    args: Vec<Expr>,
    lift: Option<&str>,
) -> Expr {
    if binding.throws {
        let mut arguments = vec![
            Expr::local(&caps[lift.unwrap_or("same")]),
            Expr::local(&caps[capability]),
        ];
        arguments.extend(args);
        return call(caps, "attempt", arguments);
    }
    let value = call(caps, capability, args);
    match lift {
        Some(lift) => call(caps, lift, vec![value]),
        None => value,
    }
}

fn method<'a>(
    idl: &Idl<'a>,
    receiver: &'static str,
    name: &str,
    supplied: &[Value<'_>],
    expected: &Value<'_>,
) -> Result<&'a str, String> {
    let member = idl.member_with_arity(receiver, name, Some(supplied.len()))?;
    if let Signature::Method { inputs, output } = &member.signature {
        let mut omitted = inputs.iter().skip(supplied.len());
        let variadic = inputs.last().filter(|input| input.variadic);
        let admitted = supplied.iter().enumerate().all(|(i, arg)| {
            inputs
                .get(i)
                .or(variadic)
                .is_some_and(|input| input.value.admits(arg))
        });
        // Every `double` result is also an unrestricted one.
        let output_ok = output == expected
            || (*expected == Value::UnrestrictedDouble && *output == Value::Double);
        if output_ok && admitted && omitted.all(|arg| arg.optional || arg.variadic) {
            return Ok(member.name);
        }
    }
    Err(format!(
        "{receiver}.{name} does not support {supplied:?} -> {expected:?}: {:?}",
        member.signature
    ))
}

fn read<'a>(
    idl: &Idl<'a>,
    receiver: &'static str,
    name: &str,
    expected: &Value<'_>,
) -> Result<&'a str, String> {
    attribute(idl, receiver, name, expected, false)
}

/// Find an attribute whose type is a union with a `boolean` branch.
fn bool_union<'a>(idl: &Idl<'a>, receiver: &'static str, name: &str) -> Result<&'a str, String> {
    let member = idl.member(receiver, name)?;
    match &member.signature {
        Signature::Attribute { value, .. } if value.bool_union() => Ok(member.name),
        signature => Err(format!(
            "{receiver}.{name} is not a union with a boolean branch: {signature:?}"
        )),
    }
}

fn attribute<'a>(
    idl: &Idl<'a>,
    receiver: &'static str,
    name: &str,
    expected: &Value<'_>,
    write: bool,
) -> Result<&'a str, String> {
    let member = idl.member(receiver, name)?;
    if let Signature::Attribute { value, readonly } = &member.signature {
        let compatible = if write {
            !readonly && value.admits(expected)
        } else {
            // Every `double` reading is also an unrestricted one.
            value == expected || (*expected == Value::UnrestrictedDouble && *value == Value::Double)
        };
        if compatible {
            return Ok(member.name);
        }
    }
    Err(format!(
        "{receiver}.{name} does not support the {:?} projection: {:?}",
        expected, member.signature
    ))
}

#[cfg(test)]
mod tests {
    use super::*;
    const DOM: &str = "
        interface Document {};
        interface Element {};
        interface mixin First {};
        partial interface mixin First {
            Element? querySelector(DOMString selectors);
        };
        Document includes First;
        Element includes First;
    ";

    #[test]
    fn resolves_mixin_on_both_receivers() -> Result<(), String> {
        let idl = Idl::parse(&[("test.idl", DOM)])?;
        for interface in ["Document", "Element"] {
            let result = optional(Value::Object("Element"));
            assert_eq!(
                method(&idl, interface, "querySelector", &[Value::Text], &result)?,
                "querySelector"
            );
            assert!(method(&idl, interface, "querySelector", &[Value::Bool], &result).is_err());
        }
        Ok(())
    }

    #[test]
    fn rejects_ambiguous_and_readonly_members() -> Result<(), String> {
        let extra = "
            partial interface Element {
                Element? querySelector(DOMString selectors);
                readonly attribute DOMString content;
            };
        ";
        let idl = Idl::parse(&[("test.idl", DOM), ("partial.idl", extra)])?;
        assert_eq!(
            idl.member("Element", "querySelector").err().as_deref(),
            Some("expected exactly one definition for Element.querySelector")
        );
        assert!(attribute(&idl, "Element", "content", &Value::Text, true).is_err());
        Ok(())
    }
}
