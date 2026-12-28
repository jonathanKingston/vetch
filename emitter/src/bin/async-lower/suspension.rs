//! A deliberately small, structural Future grammar. Match entire syntax
//! trees, including attributes, field order, mutability, writes and the
//! position of the wake. The captured identifiers may vary. There are no
//! opaque field types, references in the frame, Drop impls or hidden calls.
use super::{Result, identifier};
use syn::{FnArg, Ident, ImplItem, Item, Pat, Stmt, parse_quote};

const CHILD: &str = "unsupported Future declaration or poll body";
const LOCAL: &str = "expected an unpolled owned child initialized from the input";

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(super) enum Kind {
    NoAwait,
    Ready,
    Passive,
    Wake,
    Never,
    Controlled,
}

impl Kind {
    pub(super) fn label(self) -> &'static str {
        match self {
            Self::NoAwait => "noawait",
            Self::Ready => "ready",
            Self::Passive => "pending_once",
            Self::Wake => "wake_once",
            Self::Never => "never",
            Self::Controlled => "controlled",
        }
    }

    // These are ordinary Rust scalar functions. The checked value function
    // is invoked only on completion. Cancellation never evaluates a value.
    pub(super) fn functions(self, name: &str) -> String {
        let (live, poll) = match self {
            Self::NoAwait | Self::Ready => ("phase == 0", "2"),
            Self::Passive | Self::Wake => ("phase < 2", "if phase == 0 { 1 } else { 2 }"),
            Self::Never => ("phase < 2", "1"),
            Self::Controlled => return controlled(name),
        };
        let mut model = format!(
            "pub fn {name}_step(phase: u32, event: u32) -> u32 {{
    if {live} {{
        if event == 0 {{ {poll} }} else if event == 2 {{ 3 }} else {{ phase }}
    }} else {{ phase }}
}}
"
        );
        if self == Self::Wake {
            model.push_str(&format!(
                "pub fn {name}_wake(phase: u32, event: u32) -> bool {{
    if phase == 0 {{ event == 0 }} else {{ false }}
}}
"
            ));
        } else {
            model.push_str(&format!(
                "pub fn {name}_wake(_phase: u32, _event: u32) -> bool {{ false }}\n"
            ));
        }
        model
    }
}

// One owned, single-use receiver. Signalling consumes the registration
// and wakes it. Completion requires another poll, even after a signal.
// The payload is copied out only by that poll. Cancellation also drops
// an already buffered payload without evaluating the continuation.
fn controlled(name: &str) -> String {
    format!(
        "pub fn {name}_step(phase: u32, event: u32) -> u32 {{
    if phase == 0 {{
        if event == 0 {{ 1 }} else if event == 2 {{ 3 }} else {{ phase }}
    }} else if phase == 1 {{
        if event == 1 {{ 4 }} else if event == 2 {{ 3 }} else {{ phase }}
    }} else if phase == 4 {{
        if event == 0 {{ 2 }} else if event == 2 {{ 3 }} else {{ phase }}
    }} else {{ phase }}
}}
pub fn {name}_wake(phase: u32, event: u32) -> bool {{
    if phase == 1 {{ event == 1 }} else {{ false }}
}}
pub fn {name}_register(phase: u32, event: u32) -> bool {{
    if phase < 2 {{ event == 0 }} else {{ false }}
}}
"
    )
}

pub(super) struct Child<'a> {
    ty: &'a Ident,
    flag: &'a Ident,
    value: &'a Ident,
    pub(super) kind: Kind,
}

pub(super) fn declarations(items: &[Item]) -> Result<(Option<Child<'_>>, &[Item])> {
    let [
        imports,
        Item::Struct(frame),
        Item::Impl(future),
        functions @ ..,
    ] = items
    else {
        return Ok((None, items));
    };
    let expected: Item = parse_quote!(
        use std::{
            future::Future,
            pin::Pin,
            task::{Context, Poll},
        };
    );
    // A trailing comma is optional on the outer import group.
    let mut compact = expected.clone();
    if let Item::Use(item) = &mut compact
        && let syn::UseTree::Path(path) = &mut item.tree
        && let syn::UseTree::Group(group) = &mut *path.tree
    {
        group.items.pop_punct();
    }
    if imports != &expected && imports != &compact {
        return Err(CHILD.into());
    }
    let mut fields = frame.fields.iter();
    let ty = &frame.ident;
    let flag = fields.next().and_then(|f| f.ident.as_ref()).ok_or(CHILD)?;
    let value = fields.next().and_then(|f| f.ident.as_ref()).ok_or(CHILD)?;
    let [_, ImplItem::Fn(poll)] = &future.items[..] else {
        return Err(CHILD.into());
    };
    let Some(FnArg::Typed(context)) = poll.sig.inputs.get(1) else {
        return Err(CHILD.into());
    };
    let Pat::Ident(binding) = &*context.pat else {
        return Err(CHILD.into());
    };
    let cx = &binding.ident;
    for id in [ty, flag, value, cx] {
        identifier(id)?;
    }
    if flag == value
        || [
            "std", "core", "u32", "bool", "Poll", "Pin", "Context", "Future",
        ]
        .iter()
        .any(|name| ty == name)
    {
        return Err(CHILD.into());
    }
    let mut declaration = frame.clone();
    declaration.fields = match declaration.fields {
        syn::Fields::Named(mut fields) => {
            fields.named.pop_punct();
            syn::Fields::Named(fields)
        }
        _ => return Err(CHILD.into()),
    };
    let expected: syn::ItemStruct = parse_quote!(pub struct #ty { #flag: bool, #value: u32 });
    if declaration != expected {
        return Err(CHILD.into());
    }
    let passive: Stmt = parse_quote!(let _ = #cx;);
    let wake: Stmt = parse_quote!(#cx.waker().wake_by_ref(););
    for (action, kind) in [(passive, Kind::Passive), (wake, Kind::Wake)] {
        let expected: syn::ItemImpl = parse_quote! {
            impl Future for #ty {
                type Output = u32;
                fn poll(mut self: Pin<&mut Self>, #cx: &mut Context<'_>) -> Poll<u32> {
                    if self.#flag { return Poll::Ready(self.#value); }
                    self.#flag = true;
                    #action
                    Poll::Pending
                }
            }
        };
        if future == &expected {
            return Ok((
                Some(Child {
                    ty,
                    flag,
                    value,
                    kind,
                }),
                functions,
            ));
        }
    }
    Err(CHILD.into())
}

impl Child<'_> {
    pub(super) fn binding(&self, local: &syn::Local, input: &str) -> Result<String> {
        let Pat::Ident(name) = &local.pat else {
            return Err(LOCAL.into());
        };
        let name = &name.ident;
        let Some(init) = &local.init else {
            return Err(LOCAL.into());
        };
        let syn::Expr::Struct(ctor) = &*init.expr else {
            return Err(LOCAL.into());
        };
        let Some(field) = ctor.fields.get(1) else {
            return Err(LOCAL.into());
        };
        let syn::Expr::Path(path) = &field.expr else {
            return Err(LOCAL.into());
        };
        let arg = path
            .path
            .get_ident()
            .filter(|id| *id == input)
            .ok_or(LOCAL)?;
        let Self {
            ty, flag, value, ..
        } = *self;
        let mut normalized = local.clone();
        if let Some(init) = &mut normalized.init
            && let syn::Expr::Struct(ctor) = &mut *init.expr
        {
            ctor.fields.pop_punct();
            if let Some(field) = ctor.fields.get_mut(1) {
                field.colon_token = Some(Default::default());
            }
        }
        let expected: Stmt = parse_quote!(let #name = #ty { #flag: false, #value: #arg };);
        if Stmt::Local(normalized) != expected {
            return Err(LOCAL.into());
        }
        identifier(name)
    }
}

pub(super) fn never(f: &syn::ItemFn) -> bool {
    let name = &f.sig.ident;
    let core: syn::ItemFn = parse_quote! {
        pub async fn #name() { core::future::pending::<()>().await; }
    };
    let std: syn::ItemFn = parse_quote! {
        pub async fn #name() { std::future::pending::<()>().await; }
    };
    f == &core || f == &std
}
