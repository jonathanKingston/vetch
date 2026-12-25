//! Byte-backed GenericArray and MaybeUninit, using Charon's concrete
//! instantiation and layout. No machine pointers enter the JS representation.
use super::*;

fn instance(decl: &V) -> Result<&V> {
    list(&decl["item_meta"]["name"])?
        .last()
        .map(|p| &p["Instantiated"]["skip_binder"]["types"][0])
        .ok_or_else(|| "expected a type instantiation".into())
}

fn layout_size(d: &V) -> Result<usize> {
    let [layout] = list(&d["layout"])? else {
        return Err("expected one layout".into());
    };
    size(&layout["value"]["size"]["chosen"]["Untagged"]["Constant"])
}

pub(super) fn pointee(ty: &V) -> &V {
    &ty["Untagged"]["Ref"][1]
}

pub(super) fn mutable_scalar(ty: &V) -> bool {
    let r = &ty["Untagged"]["Ref"];
    r[2] == "Mut" && !scalar(&r[1]).is_empty()
}

impl<'a> Module<'a> {
    pub(super) fn decl(&self, ty: &V) -> Result<&'a V> {
        let i = id(&ty["Untagged"]["Adt"]["id"])?;
        let d = &self.t["type_decls"][i];
        if id(&d["def_id"])? != i {
            return Err("invalid type id".into());
        }
        Ok(d)
    }
    pub(super) fn generic_size(&self, ty: &V) -> Result<usize> {
        let d = self.decl(ty)?;
        if path(d)? != "generic_array::GenericArray" || scalar(instance(d)?) != "U8" {
            return Err("expected GenericArray<u8, N>".into());
        }
        layout_size(d)
    }
    fn uninit_size(&self, ty: &V) -> Result<usize> {
        let d = self.decl(ty)?;
        if path(d)? != "core::mem::maybe_uninit::MaybeUninit"
            || layout_size(d)? != self.generic_size(instance(d)?)?
        {
            return Err("expected MaybeUninit of a byte array".into());
        }
        layout_size(d)
    }

    // for_each has an opaque core body. Its monomorphic second argument
    // identifies the generated RustCall implementation, including captures.
    fn closure(&mut self, ty: &V) -> Result<usize> {
        let state = id(&ty["Untagged"]["Adt"]["id"])?;
        let mut matches = list(&self.t["fun_decls"])?.iter().filter(|d| {
            let sig = &d["signature"];
            sig["abi"] == "RustCall"
                && pointee(&sig["inputs"][0])["Untagged"]["Adt"]["id"] == state
                && path(d).is_ok_and(|name| name.ends_with("::call_mut"))
        });
        let d = matches.next().ok_or("missing FnMut implementation")?;
        if matches.next().is_some() {
            return Err("ambiguous FnMut implementation".into());
        }
        let i = id(&d["def_id"])?;
        self.pending.insert(i);
        Ok(i)
    }

    pub(super) fn builder_call(&mut self, name: &str, sig: &V, args: &[String]) -> Result<String> {
        let input = &sig["inputs"][0];
        let out = &sig["output"];
        let array = &out["Untagged"]["Array"];
        match (name, args) {
            ("core::convert::into", [a])
                if scalar(&array[0]) == "U8" && self.generic_size(input)? == size(&array[1])? =>
            {
                Ok(format!("{a}.slice()"))
            }
            ("core::default::default", []) if scalar(out) == "U8" => Ok("0".into()),
            ("core::mem::maybe_uninit::uninit", []) => {
                Ok(format!("Array({})", self.uninit_size(out)?))
            }
            ("core::mem::maybe_uninit::as_mut_ptr", [a])
                if self.uninit_size(pointee(input))?
                    == self.generic_size(&out["Untagged"]["RawPtr"][0])? =>
            {
                Ok(a.clone())
            }
            ("core::mem::maybe_uninit::assume_init", [a])
                if self.uninit_size(input)? == self.generic_size(out)? =>
            {
                Ok(format!("$initialized({a})"))
            }
            ("core::ptr::read", [a])
                if self.uninit_size(out)?
                    == self.uninit_size(&input["Untagged"]["RawPtr"][0])? =>
            {
                Ok(format!("{a}.slice()"))
            }
            ("core::ptr::write", [a, b])
                if scalar(&input["Untagged"]["RawPtr"][0]) == "U8"
                    && scalar(&sig["inputs"][1]) == "U8" =>
            {
                Ok(format!("({a}.value = {b}, [])"))
            }
            ("core::mem::forget", [_])
                if path(self.decl(input)?)? == "generic_array::ArrayBuilder" =>
            {
                Ok("[]".into())
            }
            ("core::slice::raw::from_raw_parts_mut", [a, n])
                if bytes(pointee(out)) && scalar(&input["Untagged"]["RawPtr"][0]) == "U8" =>
            {
                Ok(format!("$whole({a}, {n})"))
            }
            ("core::slice::iter_mut", [a]) if bytes(pointee(input)) => Ok(format!("$mut({a})")),
            ("core::iter::traits::iterator::Iterator::enumerate", [a]) => {
                Ok(format!("$enumerate({a})"))
            }
            ("core::iter::traits::iterator::Iterator::for_each", [a, b])
                if path(self.decl(input)?)? == "core::iter::adapters::enumerate::Enumerate" =>
            {
                let f = self.closure(&sig["inputs"][1])?;
                Ok(format!("$each({a}, {b}, $f{f})"))
            }
            ("core::intrinsics::add_with_overflow", [a, b]) if scalar(input) == "Usize" => {
                Ok(format!("[$safe({a} + {b}), false]"))
            }
            _ => Err(format!("unsupported foreign call {name}")),
        }
    }

    pub(super) fn borrow(&mut self, x: &V) -> Result<String> {
        let p = &x["place"];
        let projection = &p["kind"]["Projection"];
        if x["kind"] == "Mut" && !scalar(&p["ty"]).is_empty() {
            if projection[1] == "Deref" && mutable_scalar(&projection[0]["ty"]) {
                return self.place(&projection[0]);
            }
            if let Some(field) = projection[1].get("Field") {
                return Ok(format!(
                    "$slot({}, {})",
                    self.place(&projection[0])?,
                    id(&field[1])?
                ));
            }
            return Err("expected scalar field or reborrow".into());
        }
        self.place(p)
    }

    pub(super) fn global(&mut self, i: usize) -> Result<String> {
        let g = &self.t["global_decls"][i];
        let value = &g["value"];
        if let Some(call) = value["Untagged"]["kind"].get("Call") {
            let init = id(&call[0]["kind"]["Fun"])?;
            let d = &self.t["fun_decls"][init];
            if d["src"].get("GlobalInitializer").is_none() || !list(&call[1])?.is_empty() {
                return Err("invalid constant initializer".into());
            }
            self.pending.insert(init);
            self.constants.insert(init);
            let cache = format!("($c{init} ??= $f{init}())");
            if self.share_words && word_arrays::shareable(&g["ty"]) {
                return Ok(cache);
            }
            if let Some(array) = g["ty"]["Untagged"].get("Array") {
                if array[0]["Untagged"].get("Array").is_some() {
                    return Ok(format!("{cache}.map(row => row.slice())"));
                }
                return Ok(format!("{cache}.slice()"));
            }
            Ok(cache)
        } else {
            literal(value)
        }
    }
}
