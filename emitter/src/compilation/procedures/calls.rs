use super::*;

impl Lower<'_> {
    fn callback(&mut self, r: &l::FunctionRef) -> Result<Id> {
        let mut refs = r
            .generics
            .get("trait_refs")
            .ok_or("missing callback reference")?
            .iter()
            .map(|b| &b["skip_binder"]["Untagged"]["kind"])
            .filter(|k| k.get("BuiltinOrAuto").is_none());
        let target = refs.next().ok_or("missing closure implementation")?;
        let id = flag(&target["TraitImpl"]["id"])?;
        if refs.next().is_some() {
            return Err("ambiguous closure reference".into());
        }
        let imp = self
            .t
            .trait_impls
            .as_ref()
            .and_then(|t| t.get(id))
            .filter(|x| x["def_id"] == id)
            .ok_or("unknown closure implementation")?;
        let [method] = imp["methods"]
            .as_array()
            .ok_or("missing closure methods")?
            .as_slice()
        else {
            return Err("expected one callback method".into());
        };
        let id = flag(&method["skip_binder"]["id"])?;
        let decl = self.declaration(id)?;
        if !self.closure_method(decl)
            || decl.item_meta.name.last().and_then(l::PathPart::ident) != Some("call_once")
        {
            return Err("expected local FnOnce implementation".into());
        }
        self.pending.insert(id);
        Ok(id)
    }

    pub(super) fn call(&mut self, c: &l::CallStatement) -> Result<Expression> {
        let l::Function::Regular(r) = &c.call.func;
        let l::FunctionKind::Fun(id) = r.kind;
        let d = self.declaration(id)?;
        if c.call.safety != "Inherit" {
            return Err("unsafe call in procedure".into());
        }
        self.unwind(
            &c.on_unwind,
            !d.item_meta.is_local && path(&d.item_meta).starts_with("core::array::"),
        )?;
        let args = self.operands(&c.call.args)?;
        if self.body_allowed(d) {
            self.pending.insert(id);
            return Ok(Expression::Call(id, args));
        }
        let name = path(&d.item_meta);
        if d.item_meta.is_local
            || d.body != "Opaque"
            || d.signature["is_unsafe"] != false
            || d.signature["abi"] != "Rust"
            || d.signature["is_variadic"] != false
            || !d.signature["inputs"]
                .as_array()
                .is_some_and(|xs| xs.len() == args.len())
        {
            return Err(format!("invalid external procedure {name}"));
        }
        if let Some(method) = name.strip_prefix("core::num::#::")
            && let Some((style, op)) = method.split_once('_')
            && matches!(style, "wrapping" | "checked")
        {
            let [a, b] = args.as_slice() else {
                return Err("expected two numeric operands".into());
            };
            let num = scalar(c.call.args[0].ty())?;
            if !matches!(num, Scalar::U32 | Scalar::I32) {
                return Err("unsupported integer method".into());
            }
            let op = match op {
                "add" => Binary::Add,
                "sub" => Binary::Sub,
                "mul" => Binary::Mul,
                "div" if style == "checked" => Binary::Div,
                "rem" if style == "checked" => Binary::Rem,
                _ => return Err("unsupported integer method".into()),
            };
            let mode = if style == "checked" {
                Overflow::Option
            } else {
                Overflow::Wrap
            };
            return Ok(Expression::Binary(num, op, mode, a.clone(), b.clone()));
        }
        use Builtin::*;
        let builtin = match name.as_str() {
            "core::option::#::unwrap" => UnwrapOption,
            "core::option::#::unwrap_or" => OptionDefault,
            "core::option::#::map" => Apply(Combinator::Map, self.callback(r)?),
            "core::option::#::map_or" => Apply(Combinator::MapOr, self.callback(r)?),
            "core::option::#::is_some_and" => Apply(Combinator::SomeAnd, self.callback(r)?),
            "core::option::#::is_none_or" => Apply(Combinator::NoneOr, self.callback(r)?),
            "core::result::#::branch" => BranchResult,
            "core::result::#::from_residual" => Residual,
            "core::result::#::unwrap_or" => ResultDefault,
            "core::result::#::unwrap" => UnwrapResult,
            "core::ops::range::#::new" => RangeInclusive,
            "core::iter::traits::iterator::Iterator::rev" => Reverse,
            "core::iter::traits::iterator::Iterator::enumerate" => Enumerate,
            "core::iter::traits::iterator::Iterator::zip" => Zip,
            "core::slice::iter::#::next"
            | "core::iter::range::#::next"
            | "core::iter::adapters::rev::#::next"
            | "core::iter::adapters::enumerate::#::next"
            | "core::iter::adapters::zip::#::next" => Next,
            "core::iter::traits::collect::#::into_iter"
            | "core::array::#::as_slice"
            | "core::array::#::as_mut_slice" => Identity,
            "core::slice::#::iter"
            | "core::slice::#::iter_mut"
            | "core::slice::iter::#::into_iter"
            | "core::array::#::into_iter" => Items,
            "core::array::#::index" | "core::array::#::index_mut" => Index,
            "core::slice::#::chunks_exact" => Chunks,
            "core::array::repeat" => {
                let Type::Array(_, size) = self.ty(c.dest.ty.get())? else {
                    return Err("invalid array repeat".into());
                };
                Repeat(size)
            }
            "core::num::#::from_be_bytes" => FromBigEndian,
            "core::num::#::rotate_right" => RotateRight,
            "core::convert::#::try_into" => {
                let Type::Product(Layout::Result, params) = self.ty(c.dest.ty.get())? else {
                    return Err("expected array conversion result".into());
                };
                let Some(Type::Array(_, n)) = params.first() else {
                    return Err("invalid array conversion".into());
                };
                IntoArray(*n)
            }
            _ => return Err(format!("unsupported procedure method {name}")),
        };
        Ok(Expression::Builtin(builtin, args))
    }
}
