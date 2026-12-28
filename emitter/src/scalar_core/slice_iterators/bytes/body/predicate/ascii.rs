//! Contiguous, inclusive ASCII classes from the standard u8 methods.
//! Reject arbitrary calls even when they share a signature or method name.
use super::*;
const ASCII: &str = "byte iterator requires a standard ASCII predicate";

impl Plan<'_> {
    pub(super) fn ascii(&self, d: &l::Declaration, mut types: Vec<Value>) -> Result<Predicate> {
        if self.capture != Capture::None {
            return Err(ASCII.into());
        }
        let copied = self.copied.is_none()
            && d.body["Structured"]["locals"]["locals"]
                .as_array()
                .ok_or(ASCII)?
                .len()
                == 6;
        if copied {
            types.push(byte());
        }
        let receiver = types.len();
        types.push(shared(&region(), &byte()));
        // A shared argument loan lives until the closure exits, even if
        // the byte was copied to implement the |&b| pattern.
        let steps = self.steps_with_cleanup(d, &types, 2, 3).ok_or(ASCII)?;
        let l = |i| place(i, &types[i]);
        let mut expected = vec![
            live(0),
            live(3),
            set(l(3), json!({"Use":[moved(field(l(2),0,&types[3])),"No"]})),
        ];
        let item = if self.copied.is_some() {
            l(3)
        } else {
            deref(l(3), &byte())
        };
        let base = if copied {
            expected.extend([
                live(4),
                read(l(4), copy(item, &readonly_host_leaf::copy_u8(self.source)?)),
            ]);
            l(4)
        } else {
            item
        };
        let metadata =
            json!({"Const":{"Untagged":{"kind":{"Adt":[null,[]]},"ty":tuple(self.tuple,&[])}}});
        expected.extend([
            live(receiver),
            set(
                l(receiver),
                json!({"Ref":{"place":base,"kind":"Shared","ptr_metadata":metadata}}),
            ),
        ]);
        let method = &steps.get(expected.len()).ok_or(ASCII)?["Call"]["call"]["func"]["Regular"];
        let n = id(&method["kind"]["Fun"]).ok_or(ASCII)?;
        let path = nominals::function(self.source, n)?
            .item_meta
            .name
            .last()
            .and_then(l::PathPart::ident);
        let (name, predicate) = match path {
            Some("is_ascii") => (
                "core::num::impl::is_ascii",
                Predicate::Literal(Comparison::LessEqual, 127),
            ),
            Some("is_ascii_digit") => (
                "core::num::impl::is_ascii_digit",
                Predicate::Interval(b'0', b'9'),
            ),
            Some("is_ascii_lowercase") => (
                "core::num::impl::is_ascii_lowercase",
                Predicate::Interval(b'a', b'z'),
            ),
            Some("is_ascii_uppercase") => (
                "core::num::impl::is_ascii_uppercase",
                Predicate::Interval(b'A', b'Z'),
            ),
            _ => return Err(ASCII.into()),
        };
        let (f, path) = function(&self.source.translated, method, name, None).ok_or(ASCII)?;
        let mut params = empty();
        params["regions"] = json!([lifetime(0, "Covariant", true)]);
        expected.push(call(l(0), method, &[moved(l(receiver))]));
        expected.extend((1..=receiver).rev().map(dead));
        expected.push(json!("Return"));
        if path[2]
            != json!({"Impl":{"Ty":{"params":empty(),"skip_binder":byte(),"kind":"InherentImplBlock"}}})
            || f.src != json!({"InherentImpl":{"self_ty":byte()}})
            || json!(f.generics) != params
            || f.signature != signature(&[&shared(&free(0), &byte())], &boolean())
            || *method != json!({"kind":{"Fun":n},"generics":lifetimes(&[region()])})
            || expected != steps
        {
            return Err(ASCII.into());
        }
        Ok(predicate)
    }
}
