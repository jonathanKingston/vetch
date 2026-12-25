//! Select the current js-dom surface and preserve its Rust API and host ABI.
use crate::{
    bindings::{Arg::*, Binding, Plan, Receiver::*, ResultPolicy, Rust, Scope},
    dictionary::Spec,
    idl::Idl,
    table::{self, Access::*, ArgumentAdapter, Overrides, Target::*},
};

pub const EVENT_LISTENER_OPTIONS: Spec = Spec {
    name: "EventListenerOptions",
    members: &["capture"],
};
/// `signal` needs an `AbortSignal` handle, which js-dom does not have yet.
pub const ADD_EVENT_LISTENER_OPTIONS: Spec = Spec {
    name: "AddEventListenerOptions",
    members: &["capture", "once", "passive"],
};
pub const SCROLL_INTO_VIEW_OPTIONS: Spec = Spec {
    name: "ScrollIntoViewOptions",
    members: &["behavior", "block", "inline", "container"],
};
pub const DICTIONARIES: [&Spec; 3] = [
    &EVENT_LISTENER_OPTIONS,
    &ADD_EVENT_LISTENER_OPTIONS,
    &SCROLL_INTO_VIEW_OPTIONS,
];

pub fn bindings(idl: &Idl<'_>) -> Result<Vec<Binding>, String> {
    const DEFAULT: Overrides = Overrides::NONE;
    const DATA_ID: &str = "data-id";
    let mut bindings = Vec::new();
    let mut select = |target, member, access, overrides| {
        bindings.extend(table::resolve(idl, target, member, access, overrides)?);
        Ok::<(), String>(())
    };

    select(
        Direct(QueryRoot),
        "querySelector",
        Method,
        Overrides {
            rust_name: Some("query_selector"),
            abi_name: Some("dom_query"),
            extra_wrapper: Some(("query_selector", Scope::DefaultRoot)),
            argument_names: &["selector"],
            throws: true,
            ..DEFAULT
        },
    )?;
    select(
        Direct(QueryRoot),
        "querySelectorAll",
        Method,
        Overrides {
            rust_name: Some("query_selector_all"),
            abi_name: Some("dom_query_all"),
            extra_wrapper: Some(("query_selector_all", Scope::DefaultRoot)),
            argument_names: &["selector"],
            throws: true,
            ..DEFAULT
        },
    )?;
    // A NodeList crosses as a handle read by index, as in web-sys, so no
    // array value crosses the boundary. `get` is web-sys's indexing getter.
    select(
        Direct(NodeList),
        "length",
        Read,
        Overrides {
            abi_name: Some("dom_node_list_length"),
            ..DEFAULT
        },
    )?;
    select(
        Direct(NodeList),
        "item",
        Method,
        Overrides {
            abi_name: Some("dom_node_list_item"),
            extra_wrapper: Some(("get", Scope::NodeList)),
            result: ResultPolicy::ElementNode,
            ..DEFAULT
        },
    )?;
    // HTMLCollection is live and holds only Elements. web-sys names its
    // indexing getter `get_with_index`.
    select(
        Direct(QueryRoot),
        "getElementsByClassName",
        Method,
        Overrides {
            abi_name: Some("dom_elements_by_class_name"),
            extra_wrapper: Some(("get_elements_by_class_name", Scope::DefaultRoot)),
            ..DEFAULT
        },
    )?;
    select(
        Direct(Element),
        "children",
        Read,
        Overrides {
            abi_name: Some("dom_children"),
            ..DEFAULT
        },
    )?;
    select(
        Direct(HtmlCollection),
        "length",
        Read,
        Overrides {
            abi_name: Some("dom_collection_length"),
            ..DEFAULT
        },
    )?;
    select(
        Direct(HtmlCollection),
        "item",
        Method,
        Overrides {
            abi_name: Some("dom_collection_item"),
            extra_wrapper: Some(("get_with_index", Scope::HtmlCollection)),
            ..DEFAULT
        },
    )?;
    select(
        Direct(Document),
        "createElement",
        Method,
        Overrides {
            rust_name: Some("create_element"),
            abi_name: Some("dom_create"),
            argument_names: &["tag"],
            arity: Some(1),
            throws: true,
            ..DEFAULT
        },
    )?;
    select(Direct(Document), "getElementById", Method, DEFAULT)?;
    select(
        EventClosest,
        "closest",
        Method,
        Overrides {
            argument_names: &["selector"],
            throws: true,
            ..DEFAULT
        },
    )?;

    select(
        Direct(Element),
        "innerHTML",
        Write,
        Overrides {
            rust_name: Some("set_inner_html"),
            abi_name: Some("dom_html"),
            argument_names: &["html"],
            argument_types: &[(0, Rust::StaticStr)],
            ..DEFAULT
        },
    )?;
    select(
        Direct(Element),
        "textContent",
        Write,
        Overrides {
            rust_name: Some("set_text_content"),
            abi_name: Some("dom_text"),
            argument_names: &["text"],
            argument_types: &[(0, Rust::Str)],
            ..DEFAULT
        },
    )?;
    select(Direct(Element), "textContent", Read, DEFAULT)?;
    select(
        Direct(Element),
        "textContent",
        Write,
        Overrides {
            rust_name: Some("set_number_text"),
            abi_name: Some("dom_number_text"),
            adapter: Some(ArgumentAdapter {
                rust_inputs: &[("number", Rust::U32)],
                native_args: &[Stringify(1)],
            }),
            ..DEFAULT
        },
    )?;

    select(
        Direct(Element),
        "append",
        Method,
        Overrides {
            rust_name: Some("append_with_node_1"),
            abi_name: Some("dom_append"),
            receiver_name: Some("parent"),
            argument_names: &["child"],
            argument_types: &[(0, Rust::ElementRef)],
            arity: Some(1),
            throws: true,
            ..DEFAULT
        },
    )?;
    // The variadic `(Node or DOMString)...` insertions take one node, like
    // web-sys `*_with_node_1`.
    for (member, rust_name, abi_name, receiver_name, argument_names) in [
        (
            "prepend",
            "prepend_with_node_1",
            "dom_prepend",
            Some("parent"),
            &["child"],
        ),
        (
            "before",
            "before_with_node_1",
            "dom_before",
            None,
            &["sibling"],
        ),
        (
            "after",
            "after_with_node_1",
            "dom_after",
            None,
            &["sibling"],
        ),
        (
            "replaceWith",
            "replace_with_with_node_1",
            "dom_replace_with",
            None,
            &["replacement"],
        ),
    ] {
        select(
            Direct(Element),
            member,
            Method,
            Overrides {
                rust_name: Some(rust_name),
                abi_name: Some(abi_name),
                receiver_name,
                argument_names,
                argument_types: &[(0, Rust::ElementRef)],
                arity: Some(1),
                throws: true,
                ..DEFAULT
            },
        )?;
    }
    select(
        Direct(Element),
        "insertBefore",
        Method,
        Overrides {
            receiver_name: Some("parent"),
            argument_names: &["child", "next"],
            argument_types: &[(0, Rust::ElementRef), (1, Rust::ElementRef)],
            result: ResultPolicy::IgnoreNode,
            throws: true,
            ..DEFAULT
        },
    )?;
    select(
        Direct(Element),
        "firstElementChild",
        Read,
        Overrides {
            abi_name: Some("dom_first_child"),
            ..DEFAULT
        },
    )?;
    select(
        Direct(Element),
        "nextElementSibling",
        Read,
        Overrides {
            abi_name: Some("dom_next_sibling"),
            ..DEFAULT
        },
    )?;
    select(
        Direct(Element),
        "lastElementChild",
        Read,
        Overrides {
            abi_name: Some("dom_last_child"),
            ..DEFAULT
        },
    )?;
    select(
        Direct(Element),
        "previousElementSibling",
        Read,
        Overrides {
            abi_name: Some("dom_previous_sibling"),
            ..DEFAULT
        },
    )?;
    select(
        Direct(Element),
        "parentElement",
        Read,
        Overrides {
            abi_name: Some("dom_parent"),
            ..DEFAULT
        },
    )?;
    select(Direct(Element), "childElementCount", Read, DEFAULT)?;
    select(Direct(Element), "hasChildNodes", Method, DEFAULT)?;
    select(Direct(Element), "isConnected", Read, DEFAULT)?;
    select(
        Direct(Element),
        "removeChild",
        Method,
        Overrides {
            receiver_name: Some("parent"),
            argument_names: &["child"],
            argument_types: &[(0, Rust::ElementRef)],
            result: ResultPolicy::IgnoreNode,
            throws: true,
            ..DEFAULT
        },
    )?;
    select(
        Direct(Element),
        "replaceChildren",
        Method,
        Overrides {
            rust_name: Some("replace_children_with_node_1"),
            abi_name: Some("dom_replace_children"),
            receiver_name: Some("parent"),
            argument_names: &["child"],
            argument_types: &[(0, Rust::ElementRef)],
            arity: Some(1),
            ..DEFAULT
        },
    )?;
    select(
        Direct(Element),
        "replaceChildren",
        Method,
        Overrides {
            rust_name: Some("replace_children_with_node_0"),
            abi_name: Some("dom_clear_children"),
            receiver_name: Some("parent"),
            arity: Some(0),
            ..DEFAULT
        },
    )?;
    select(
        Direct(Element),
        "remove",
        Method,
        Overrides {
            abi_name: Some("dom_remove"),
            ..DEFAULT
        },
    )?;
    select(
        Direct(Element),
        "setAttribute",
        Method,
        Overrides {
            abi_name: Some("dom_attribute"),
            argument_names: &["name"],
            argument_types: &[(1, Rust::Str)],
            throws: true,
            ..DEFAULT
        },
    )?;

    // The numeric helpers hide the native attribute name from the Rust API.
    // They are `data_id` rather than `id` because `id` is Element.id in web-sys.
    select(
        Direct(Element),
        "setAttribute",
        Method,
        Overrides {
            rust_name: Some("set_data_id"),
            abi_name: Some("dom_id"),
            adapter: Some(ArgumentAdapter {
                rust_inputs: &[("id", Rust::U32)],
                native_args: &[Literal(DATA_ID), Stringify(1)],
            }),
            ..DEFAULT
        },
    )?;
    select(
        Direct(Element),
        "getAttribute",
        Method,
        Overrides {
            rust_name: Some("data_id"),
            abi_name: Some("dom_get_id"),
            adapter: Some(ArgumentAdapter {
                rust_inputs: &[],
                native_args: &[Literal(DATA_ID)],
            }),
            result: ResultPolicy::NumericId,
            ..DEFAULT
        },
    )?;
    select(
        Direct(Element),
        "getAttribute",
        Method,
        Overrides {
            argument_names: &["name"],
            ..DEFAULT
        },
    )?;
    for (member, abi_name, throws) in [
        ("hasAttribute", "dom_has_attribute", false),
        ("removeAttribute", "dom_remove_attribute", true),
        ("toggleAttribute", "dom_toggle_attribute", true),
    ] {
        select(
            Direct(Element),
            member,
            Method,
            Overrides {
                abi_name: Some(abi_name),
                argument_names: &["name"],
                arity: Some(1),
                throws,
                ..DEFAULT
            },
        )?;
    }
    select(
        Direct(Element),
        "toggleAttribute",
        Method,
        Overrides {
            rust_name: Some("toggle_attribute_with_force"),
            abi_name: Some("dom_toggle_attribute_with_force"),
            argument_names: &["name", "force"],
            arity: Some(2),
            throws: true,
            ..DEFAULT
        },
    )?;

    select(Direct(Element), "tagName", Read, DEFAULT)?;
    // `dom_id` already carries the numeric data-id helper.
    select(
        Direct(Element),
        "id",
        Read,
        Overrides {
            abi_name: Some("dom_element_id"),
            ..DEFAULT
        },
    )?;
    select(
        Direct(Element),
        "id",
        Write,
        Overrides {
            abi_name: Some("dom_set_element_id"),
            ..DEFAULT
        },
    )?;
    select(Direct(Element), "className", Property, DEFAULT)?;
    select(
        Direct(Element),
        "matches",
        Method,
        Overrides {
            argument_names: &["selector"],
            throws: true,
            ..DEFAULT
        },
    )?;
    select(
        Direct(Element),
        "contains",
        Method,
        Overrides {
            argument_names: &["other"],
            argument_types: &[(0, Rust::ElementRef)],
            ..DEFAULT
        },
    )?;

    // Element.classList hands Rust a DomTokenList handle, as in web-sys.
    select(
        Direct(Element),
        "classList",
        Read,
        Overrides {
            abi_name: Some("dom_class_list"),
            ..DEFAULT
        },
    )?;
    const TOKEN: &[&str] = &["token"];
    const TOKEN_FORCE: &[&str] = &["token", "force"];
    for (member, rust_name, abi_name, argument_names, throws) in [
        ("add", "add_1", "dom_token_list_add", TOKEN, true),
        ("remove", "remove_1", "dom_token_list_remove", TOKEN, true),
        ("toggle", "toggle", "dom_token_list_toggle", TOKEN, true),
        (
            "toggle",
            "toggle_with_force",
            "dom_token_list_toggle_with_force",
            TOKEN_FORCE,
            true,
        ),
        (
            "contains",
            "contains",
            "dom_token_list_contains",
            TOKEN,
            false,
        ),
    ] {
        select(
            Direct(TokenList),
            member,
            Method,
            Overrides {
                rust_name: Some(rust_name),
                abi_name: Some(abi_name),
                argument_names,
                arity: Some(argument_names.len()),
                throws,
                ..DEFAULT
            },
        )?;
    }

    // Iterate a token list by index, as in web-sys.
    select(
        Direct(TokenList),
        "length",
        Read,
        Overrides {
            abi_name: Some("dom_token_list_length"),
            ..DEFAULT
        },
    )?;
    select(
        Direct(TokenList),
        "item",
        Method,
        Overrides {
            abi_name: Some("dom_token_list_item"),
            extra_wrapper: Some(("get", Scope::TokenList)),
            ..DEFAULT
        },
    )?;

    // HTML types `hidden` as `(boolean or unrestricted double or DOMString)?`.
    // web-sys reads and writes it as `bool`, so js-dom does too.
    select(
        Direct(Html),
        "hidden",
        Read,
        Overrides {
            abi_name: Some("dom_get_hidden"),
            result: ResultPolicy::BoolUnion,
            ..DEFAULT
        },
    )?;
    select(
        Direct(Html),
        "hidden",
        Write,
        Overrides {
            abi_name: Some("dom_hidden"),
            argument_types: &[(0, Rust::Bool)],
            ..DEFAULT
        },
    )?;
    // js-dom has one Element handle, so HTMLInputElement members sit on it
    // without the dyn_into cast web-sys needs.
    for member in ["checked", "value", "disabled", "placeholder"] {
        select(Direct(Input), member, Property, DEFAULT)?;
    }
    select(Direct(Input), "select", Method, DEFAULT)?;
    for member in ["focus", "blur"] {
        select(
            Direct(Html),
            member,
            Method,
            Overrides {
                arity: Some(0),
                throws: true,
                ..DEFAULT
            },
        )?;
    }
    // CSSOM View now returns a promise, which web-sys's `()` drops.
    for (rust_name, abi_name, arity, argument_types) in [
        ("scroll_into_view", "dom_scroll_into_view", 0, &[][..]),
        (
            "scroll_into_view_with_bool",
            "dom_scroll_into_view_with_bool",
            1,
            &[(0, Rust::Bool)][..],
        ),
        (
            "scroll_into_view_with_scroll_into_view_options",
            "dom_scroll_into_view_with_options",
            1,
            &[(0, Rust::Dictionary(&SCROLL_INTO_VIEW_OPTIONS))][..],
        ),
    ] {
        select(
            Direct(Element),
            "scrollIntoView",
            Method,
            Overrides {
                rust_name: Some(rust_name),
                abi_name: Some(abi_name),
                argument_types,
                arity: Some(arity),
                result: ResultPolicy::Discard,
                ..DEFAULT
            },
        )?;
    }

    // CSSOM View geometry. web-sys keeps the older `long` signatures, so the
    // `unrestricted double` scroll offsets are read as `i32` (truncated like
    // a Wasm `i32`) and written from `i32`.
    for member in ["scrollTop", "scrollLeft"] {
        select(
            Direct(Element),
            member,
            Read,
            Overrides {
                result: ResultPolicy::Int32,
                ..DEFAULT
            },
        )?;
        select(
            Direct(Element),
            member,
            Write,
            Overrides {
                argument_types: &[(0, Rust::I32)],
                ..DEFAULT
            },
        )?;
    }
    for member in [
        "scrollWidth",
        "scrollHeight",
        "clientTop",
        "clientLeft",
        "clientWidth",
        "clientHeight",
    ] {
        select(Direct(Element), member, Read, DEFAULT)?;
    }
    for member in [
        "offsetParent",
        "offsetTop",
        "offsetLeft",
        "offsetWidth",
        "offsetHeight",
    ] {
        select(Direct(Html), member, Read, DEFAULT)?;
    }
    // Input, focus and submit reads, reached by `dyn_ref_input_event` and so on.
    for (member, abi_name) in [
        ("data", "dom_input_data"),
        ("inputType", "dom_input_input_type"),
        ("isComposing", "dom_input_is_composing"),
    ] {
        select(
            EventHandle("InputEvent"),
            member,
            Read,
            Overrides {
                abi_name: Some(abi_name),
                ..DEFAULT
            },
        )?;
    }
    // js-dom has no EventTarget or HTMLElement handle, so these keep only
    // an Element, as `Event::target` does.
    for (interface, member, abi_name) in [
        ("FocusEvent", "relatedTarget", "dom_focus_related_target"),
        ("SubmitEvent", "submitter", "dom_submit_submitter"),
    ] {
        select(
            EventHandle(interface),
            member,
            Read,
            Overrides {
                abi_name: Some(abi_name),
                result: ResultPolicy::ElementTarget,
                ..DEFAULT
            },
        )?;
    }
    // Key reads live on KeyboardEvent, reached from Event by `dyn_ref_keyboard_event`.
    for member in [
        "key",
        "code",
        "repeat",
        "isComposing",
        "ctrlKey",
        "shiftKey",
        "altKey",
        "metaKey",
    ] {
        select(KeyboardEvent, member, Read, DEFAULT)?;
    }
    for member in [
        "preventDefault",
        "stopPropagation",
        "stopImmediatePropagation",
    ] {
        select(Event, member, Method, DEFAULT)?;
    }
    for member in ["bubbles", "cancelable", "defaultPrevented"] {
        select(Event, member, Read, DEFAULT)?;
    }
    // getBoundingClientRect hands Rust a DomRect handle, as in web-sys.
    select(Direct(Element), "getBoundingClientRect", Method, DEFAULT)?;
    for (member, abi_name, setter) in [
        ("x", "dom_rect_x", Some("dom_rect_set_x")),
        ("y", "dom_rect_y", Some("dom_rect_set_y")),
        ("width", "dom_rect_width", Some("dom_rect_set_width")),
        ("height", "dom_rect_height", Some("dom_rect_set_height")),
        ("top", "dom_rect_top", None),
        ("right", "dom_rect_right", None),
        ("bottom", "dom_rect_bottom", None),
        ("left", "dom_rect_left", None),
    ] {
        select(
            Direct(DomRect),
            member,
            Read,
            Overrides {
                abi_name: Some(abi_name),
                ..DEFAULT
            },
        )?;
        if let Some(abi_name) = setter {
            select(
                Direct(DomRect),
                member,
                Write,
                Overrides {
                    abi_name: Some(abi_name),
                    ..DEFAULT
                },
            )?;
        }
    }
    // `type` is a Rust keyword, so the wrapper is `type_` as in web-sys.
    select(
        Event,
        "type",
        Read,
        Overrides {
            rust_name: Some("type_"),
            abi_name: Some("dom_event_type"),
            ..DEFAULT
        },
    )?;
    for member in ["target", "currentTarget"] {
        select(
            Event,
            member,
            Read,
            Overrides {
                result: ResultPolicy::ElementTarget,
                ..DEFAULT
            },
        )?;
    }
    select(
        WindowLocation,
        "hash",
        Read,
        Overrides {
            throws: true,
            ..DEFAULT
        },
    )?;

    // Mouse reads live on MouseEvent, reached by `dyn_ref_mouse_event`. web-sys
    // keeps `long` coordinates, so CSSOM View's `double` ones are truncated.
    for (member, abi_name, truncate) in [
        ("screenX", "dom_mouse_screen_x", false),
        ("screenY", "dom_mouse_screen_y", false),
        ("clientX", "dom_mouse_client_x", false),
        ("clientY", "dom_mouse_client_y", false),
        ("x", "dom_mouse_x", true),
        ("y", "dom_mouse_y", true),
        ("pageX", "dom_mouse_page_x", true),
        ("pageY", "dom_mouse_page_y", true),
        ("offsetX", "dom_mouse_offset_x", true),
        ("offsetY", "dom_mouse_offset_y", true),
        ("ctrlKey", "dom_mouse_ctrl_key", false),
        ("shiftKey", "dom_mouse_shift_key", false),
        ("altKey", "dom_mouse_alt_key", false),
        ("metaKey", "dom_mouse_meta_key", false),
    ] {
        select(
            MouseEvent,
            member,
            Read,
            Overrides {
                abi_name: Some(abi_name),
                result: if truncate {
                    ResultPolicy::Int32
                } else {
                    ResultPolicy::Native
                },
                ..DEFAULT
            },
        )?;
    }

    // Resolve the shared inline-style attribute through HTMLElement in Web IDL;
    // the runtime also accepts SVG and MathML elements. CSSOM marks none of these
    // members as throwing, but web-sys catches them all (a read-only
    // declaration throws NoModificationAllowedError), so they return Result.
    select(
        Direct(InlineStyle),
        "style",
        Read,
        Overrides {
            abi_name: Some("dom_style"),
            ..DEFAULT
        },
    )?;
    select(
        Direct(Html),
        "dataset",
        Read,
        Overrides {
            abi_name: Some("dom_dataset"),
            ..DEFAULT
        },
    )?;
    // `set_property` leaves out the optional priority, as web-sys's
    // two-argument `set_property` does.
    for (member, abi_name, argument_names, arity) in [
        (
            "getPropertyValue",
            "dom_style_get_property_value",
            &["property"][..],
            None,
        ),
        (
            "setProperty",
            "dom_style_set_property",
            &["property", "value"][..],
            Some(2),
        ),
        (
            "removeProperty",
            "dom_style_remove_property",
            &["property"][..],
            None,
        ),
    ] {
        select(
            Direct(CssStyleDeclaration),
            member,
            Method,
            Overrides {
                abi_name: Some(abi_name),
                argument_names,
                arity,
                throws: true,
                ..DEFAULT
            },
        )?;
    }

    // Canvas 2D, from HTML. js-dom has one Element handle, so the canvas
    // members sit on Element (web-sys puts them on HtmlCanvasElement), and a
    // non-canvas element is a wrong-kind handle. `get_context` keeps only a
    // 2D context, which web-sys callers reach with `dyn_into`.
    for (member, getter, setter) in [
        ("width", "dom_canvas_width", "dom_canvas_set_width"),
        ("height", "dom_canvas_height", "dom_canvas_set_height"),
    ] {
        select(
            Direct(Canvas),
            member,
            Read,
            Overrides {
                abi_name: Some(getter),
                ..DEFAULT
            },
        )?;
        select(
            Direct(Canvas),
            member,
            Write,
            Overrides {
                abi_name: Some(setter),
                ..DEFAULT
            },
        )?;
    }
    select(
        Direct(Canvas),
        "getContext",
        Method,
        Overrides {
            abi_name: Some("dom_canvas_get_context"),
            arity: Some(1),
            result: ResultPolicy::Context2d,
            throws: true,
            ..DEFAULT
        },
    )?;
    // Arity fixes the optional arguments web-sys's plain forms leave out:
    // the counterclockwise flag of `arc`, the fill rule or path of `fill`
    // and `stroke`, and the maxWidth of `fill_text`. `throws` follows
    // web-sys's `catch` (a negative arc radius throws IndexSizeError).
    for (member, abi_name, arity, throws) in [
        ("clearRect", "dom_context_clear_rect", None, false),
        ("fillRect", "dom_context_fill_rect", None, false),
        ("strokeRect", "dom_context_stroke_rect", None, false),
        ("beginPath", "dom_context_begin_path", None, false),
        ("closePath", "dom_context_close_path", None, false),
        ("moveTo", "dom_context_move_to", None, false),
        ("lineTo", "dom_context_line_to", None, false),
        ("rect", "dom_context_rect", None, false),
        ("save", "dom_context_save", None, false),
        ("restore", "dom_context_restore", None, false),
        ("translate", "dom_context_translate", None, true),
        ("rotate", "dom_context_rotate", None, true),
        ("scale", "dom_context_scale", None, true),
        ("arc", "dom_context_arc", Some(5), true),
        ("fill", "dom_context_fill", Some(0), false),
        ("stroke", "dom_context_stroke", Some(0), false),
        ("fillText", "dom_context_fill_text", Some(3), true),
    ] {
        select(
            Direct(Context2d),
            member,
            Method,
            Overrides {
                abi_name: Some(abi_name),
                arity,
                throws,
                ..DEFAULT
            },
        )?;
    }
    // The style setters take the union's string branch, as web-sys's
    // `set_fill_style_str` and `set_stroke_style_str` do.
    for (member, rust_name, abi_name) in [
        (
            "fillStyle",
            "set_fill_style_str",
            "dom_context_set_fill_style_str",
        ),
        (
            "strokeStyle",
            "set_stroke_style_str",
            "dom_context_set_stroke_style_str",
        ),
    ] {
        select(
            Direct(Context2d),
            member,
            Write,
            Overrides {
                rust_name: Some(rust_name),
                abi_name: Some(abi_name),
                argument_types: &[(0, Rust::Str)],
                ..DEFAULT
            },
        )?;
    }
    for (member, getter, setter) in [
        (
            "lineWidth",
            "dom_context_line_width",
            "dom_context_set_line_width",
        ),
        ("font", "dom_context_font", "dom_context_set_font"),
        (
            "globalAlpha",
            "dom_context_global_alpha",
            "dom_context_set_global_alpha",
        ),
    ] {
        select(
            Direct(Context2d),
            member,
            Read,
            Overrides {
                abi_name: Some(getter),
                ..DEFAULT
            },
        )?;
        select(
            Direct(Context2d),
            member,
            Write,
            Overrides {
                abi_name: Some(setter),
                ..DEFAULT
            },
        )?;
    }

    select(
        Direct(Performance),
        "now",
        Method,
        Overrides {
            abi_name: Some("dom_performance_now"),
            ..DEFAULT
        },
    )?;

    // Window.localStorage throws a SecurityError for opaque origins. web-sys
    // returns `Result<Option<Storage>, _>`, so js-dom does too. It is a
    // `Window` method, as in web-sys; the free `local_storage()` stays for
    // existing callers.
    select(
        Direct(Window),
        "localStorage",
        Read,
        Overrides {
            result: ResultPolicy::Nullable,
            throws: true,
            extra_wrapper: Some(("local_storage", Scope::Window)),
            ..DEFAULT
        },
    )?;
    // Storage operations throw QuotaExceededError (setItem) and SecurityError.
    const KEY: &[&str] = &["key"];
    for (member, abi_name, argument_names) in [
        ("getItem", "dom_storage_get_item", KEY),
        ("setItem", "dom_storage_set_item", &["key", "value"]),
        ("removeItem", "dom_storage_remove_item", KEY),
    ] {
        select(
            Direct(Storage),
            member,
            Method,
            Overrides {
                abi_name: Some(abi_name),
                argument_names,
                throws: true,
                ..DEFAULT
            },
        )?;
    }

    bindings.push(table::resolve_event_cast(idl, "KeyboardEvent")?);
    bindings.push(table::resolve_event_cast(idl, "MouseEvent")?);
    for interface in crate::bindings::EVENT_HANDLES {
        bindings.push(table::resolve_event_cast(idl, interface)?);
    }
    bindings.push(Binding::new(
        "text_eq",
        None,
        Scope::Free,
        vec![("left".into(), Rust::Str), ("right".into(), Rust::Str)],
        Rust::Bool,
        Plan::TextEq,
    ));
    bindings.extend(table::resolve_listener_pair(
        idl,
        "addEventListener",
        "removeEventListener",
        (&ADD_EVENT_LISTENER_OPTIONS, &EVENT_LISTENER_OPTIONS),
    )?);
    bindings.extend(table::resolve_timer_pair(
        idl,
        "setTimeout",
        "clearTimeout",
        "TimerHandler",
        (
            "set_timeout_with_callback_and_timeout_and_arguments_0",
            "clear_timeout_with_handle",
        ),
    )?);
    bindings.extend(table::resolve_timer_pair(
        idl,
        "requestAnimationFrame",
        "cancelAnimationFrame",
        "FrameRequestCallback",
        ("request_animation_frame", "cancel_animation_frame"),
    )?);
    bindings.push(table::resolve_fetch_text(idl, "fetch_text_with_str")?);
    // Window.performance, from HR Time. web-sys returns `Option<Performance>`
    // although the attribute is non-null. Only the `Window` method is
    // generated: web-sys has no free `performance()`.
    let mut performance = table::resolve(
        idl,
        Direct(Window),
        "performance",
        Read,
        Overrides {
            abi_name: Some("dom_performance"),
            result: ResultPolicy::Nullable,
            ..DEFAULT
        },
    )?;
    for binding in &mut performance {
        binding.set_wrapper("performance", Scope::Window);
    }
    bindings.extend(performance);
    // Window.location, as web-sys's `Window::location`. Only the method is
    // generated; the free `hash()` above stays for TodoMVC.
    let mut location = table::resolve(
        idl,
        Direct(Window),
        "location",
        Read,
        Overrides {
            abi_name: Some("dom_location"),
            ..DEFAULT
        },
    )?;
    for binding in &mut location {
        binding.set_wrapper("location", Scope::Window);
    }
    bindings.extend(location);
    // Location getters and setters throw SecurityError across origins.
    let mut location = Vec::new();
    for (member, access, abi_name) in [
        ("href", Read, "dom_location_href"),
        ("pathname", Read, "dom_location_pathname"),
        ("search", Read, "dom_location_search"),
        ("hash", Read, "dom_location_hash"),
        ("hash", Write, "dom_location_set_hash"),
    ] {
        location.extend(table::resolve(
            idl,
            Direct(Location),
            member,
            access,
            Overrides {
                abi_name: Some(abi_name),
                throws: true,
                ..DEFAULT
            },
        )?);
    }
    bindings.extend(location);
    for special in ["getter", "setter", "deleter"] {
        bindings.push(table::resolve_string_map(idl, special)?);
    }
    for member in ["log", "info", "warn", "error", "debug"] {
        bindings.push(table::resolve_console(idl, member)?);
    }
    Ok(bindings)
}
