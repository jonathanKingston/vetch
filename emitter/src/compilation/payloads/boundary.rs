//! Declarations and diagnostic JSON observations use the same checked layouts
//! as the Oxc boundary. Never expose the private option slots or references.
use super::*;

impl Unit {
    /// The production owned-collection ABI special-cases a unit success.
    /// Its scalar error side must remain an admitted owned value. The
    /// separate plain Result output ABI can also encode a unit error.
    pub fn check_owned_results(&self) -> Result<()> {
        // Preserve the owned record policy when an enum input selects the
        // payload codec for a module that also exports plain record results.
        for export in self.core.exports() {
            if let Type::Record(id) = self.core.functions()[export.function.0].ir().result
                && !self.sums.contains_key(&id)
                && self.core.records()[id.0]
                    .fields
                    .iter()
                    .any(|f| f.name == "__proto__")
            {
                return Err("unsupported record field __proto__".into());
            }
        }
        for (id, kind) in &self.sums {
            if *kind == Sum::Result
                && self.core.records()[id.0].fields.iter().any(|field| {
                    field.name == "err" && field.ty == Type::Option(c::OptionPayload::Unit)
                })
            {
                return Err("owned scalar Result does not admit a unit error".into());
            }
        }
        Ok(())
    }

    pub(super) fn check_boundary(&self, products: bool) -> Result<()> {
        for e in self.core.exports() {
            let ir = self.core.functions()[e.function.0].ir();
            for t in &ir.parameters {
                if !matches!(*t, WORD | Type::Bool)
                    && !(products && matches!(*t, Type::I32 | Type::F64))
                    && !matches!(t,Type::Record(id) if products || self.sums.get(id)==Some(&Sum::Tagged))
                {
                    return Err(
                        "public payload parameters require scalars or owned tagged values".into(),
                    );
                }
            }
        }
        self.declarations().map(|_| ())
    }

    pub fn emit(&self) -> Result<String> {
        let module =
            backend_js::payloads::lower(&self.core, &self.sums).map_err(|e| e.to_string())?;
        Ok(module.source().to_owned())
    }

    fn fields(&self, id: c::RecordId, tag: Option<&str>, prefix: &str) -> Result<String> {
        let mut parts = vec![];
        if let Some(name) = tag {
            parts.push(format!("$tag: \"{name}\""));
        }
        for f in &self.core.records()[id.0].fields {
            parts.push(format!("{}: {}", f.name, self.text(f.ty, prefix)?));
        }
        Ok(format!("{{ {} }}", parts.join("; ")))
    }
    fn text(&self, ty: Type, prefix: &str) -> Result<String> {
        match ty {
            WORD | Type::I32 | Type::F64 => Ok("number".into()),
            Type::Bool => Ok("boolean".into()),
            Type::Record(id) => Ok(format!("{prefix}{}", id.0)),
            _ => Err("unsupported payload declaration".into()),
        }
    }

    pub fn declarations(&self) -> Result<String> {
        self.named_declarations("$Payload")
    }

    pub(super) fn named_declarations(&self, prefix: &str) -> Result<String> {
        let mut out = String::new();
        for (i, r) in self.core.records().iter().enumerate() {
            let id = c::RecordId(i);
            let text = match self.sums.get(&id) {
                Some(Sum::Result) => r
                    .fields
                    .iter()
                    .map(|f| {
                        let Type::Option(payload) = f.ty else {
                            return Err("invalid Result slot".into());
                        };
                        let field = if payload == c::OptionPayload::Unit {
                            "undefined".to_owned()
                        } else {
                            self.text(payload.ty(), prefix)?
                        };
                        Ok(format!("{{ {}: {} }}", f.name, field))
                    })
                    .collect::<Result<Vec<_>>>()?
                    .join(" | "),
                Some(Sum::Tagged) => r
                    .fields
                    .iter()
                    .map(|f| {
                        let Type::Option(c::OptionPayload::Record(inner)) = f.ty else {
                            return Err("invalid payload slot".into());
                        };
                        self.fields(inner, Some(&f.name), prefix)
                    })
                    .collect::<Result<Vec<_>>>()?
                    .join(" | "),
                None => self.fields(id, None, prefix)?,
            };
            out.push_str(&format!("type {prefix}{i} = {text};\n"));
        }
        for e in self.core.exports() {
            if !backend_js::is_binding_name(&e.name) || e.name.starts_with(prefix) {
                return Err("unsupported payload export binding".into());
            }
            let ir = self.core.functions()[e.function.0].ir();
            let args = ir
                .parameters
                .iter()
                .enumerate()
                .map(|(i, t)| Ok(format!("p{i}: {}", self.text(*t, prefix)?)))
                .collect::<Result<Vec<_>>>()?;
            out.push_str(&format!(
                "export function {}({}): {};\n",
                e.name,
                args.join(", "),
                self.text(ir.result, prefix)?
            ));
        }
        Ok(out)
    }

    fn decode(&self, ty: Type, value: &Value) -> Result<c::Value> {
        match ty {
            WORD => Ok(c::Value::UInt {
                ty: c::UInt::U32,
                value: value
                    .as_u64()
                    .filter(|n| *n <= u32::MAX.into())
                    .ok_or("expected u32")?,
            }),
            Type::Bool => Ok(c::Value::Bool(value.as_bool().ok_or("expected bool")?)),
            Type::Record(id) => {
                let fields = &self.core.records()[id.0].fields;
                let object = value.as_object().ok_or("expected object")?;
                if self.sums.get(&id) == Some(&Sum::Tagged) {
                    let mut data = object.clone();
                    let tag = data.remove("$tag").ok_or("missing tag")?;
                    if !fields.iter().any(|f| tag == f.name) {
                        return Err("unknown tag".into());
                    }
                    let data = Value::Object(data);
                    let values = fields
                        .iter()
                        .map(|f| {
                            let Type::Option(payload) = f.ty else {
                                return Err("invalid slot".into());
                            };
                            let value = if f.name == tag {
                                Some(self.decode(payload.ty(), &data)?.into())
                            } else {
                                None
                            };
                            Ok(c::Value::Option { payload, value })
                        })
                        .collect::<Result<_>>()?;
                    return Ok(c::Value::record(id, values));
                }
                if object.len() != fields.len() {
                    return Err("unexpected field count".into());
                }
                let values = fields
                    .iter()
                    .map(|f| self.decode(f.ty, &value[&f.name]))
                    .collect::<Result<_>>()?;
                Ok(c::Value::record(id, values))
            }
            _ => Err("unsupported payload diagnostic argument".into()),
        }
    }

    fn encode(&self, value: &c::Value) -> Result<Value> {
        Ok(match value {
            c::Value::UInt { value, .. } => json!(value),
            c::Value::Bool(x) => json!(x),
            c::Value::Record(r) => {
                let id = r.record_id();
                let fields = self.core.records()[id.0].fields.iter().zip(r.fields());
                if let Some(sum) = self.sums.get(&id) {
                    let mut selected = fields.filter_map(|(f, v)| match v {
                        c::Value::Option { value: Some(v), .. } => Some((f, v)),
                        _ => None,
                    });
                    let (f, v) = selected.next().ok_or("empty payload slots")?;
                    if selected.next().is_some() {
                        return Err("multiple payload slots".into());
                    }
                    // Diagnostic JSON has no undefined. The selected key
                    // distinguishes a unit arm from the absent slot.
                    let mut data = if *sum == Sum::Result && matches!(v.as_ref(), c::Value::Unit) {
                        Value::Null
                    } else {
                        self.encode(v)?
                    };
                    match sum {
                        Sum::Tagged => data["$tag"] = json!(f.name),
                        Sum::Result => data = json!({(f.name.clone()):data}),
                    }
                    data
                } else {
                    let mut object = json!({});
                    for (f, v) in fields {
                        object[&f.name] = self.encode(v)?;
                    }
                    object
                }
            }
            _ => return Err("unexpected private payload output".into()),
        })
    }

    /// A Core trap is distinct from malformed input or exhausted execution fuel.
    pub fn observe(&self, name: &str, args: &[Value]) -> Result<Option<Value>> {
        let export = self
            .core
            .exports()
            .iter()
            .find(|e| e.name == name)
            .ok_or("unknown export")?;
        let ir = self.core.functions()[export.function.0].ir();
        if ir.parameters.len() != args.len() {
            return Err("wrong argument count".into());
        }
        let values = args
            .iter()
            .zip(&ir.parameters)
            .map(|(v, t)| self.decode(*t, v))
            .collect::<Result<Vec<_>>>()?;
        match self.core.execute(export.function, &values, 100_000) {
            Ok(v) => self.encode(&v).map(Some),
            Err(c::ExecutionError::Trap(_)) => Ok(None),
            Err(e) => Err(format!("Core execution error: {e:?}")),
        }
    }
}
