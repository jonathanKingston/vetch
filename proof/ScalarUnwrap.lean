/- `unwrap`, `expect` and `unwrap_or` in the default emitter. An `Option<T>`
   is `null` or `{ value }` (proof/LlbcOption.lean) and a `Result<T, E>` is
   `{ ok }` or `{ err }` (proof/LlbcResult.lean). The JavaScript values are
   modelled as the shapes the emitter builds; the helpers are line-for-line
   models of `$unwrap`, `$unwrap_or`, `$unwrap_ok` and `$unwrap_ok_or`.
   Rust's panic message is not observable (every panic is one Error), so
   `expect` is `unwrap`. This is an abstract model: it does not prove the
   emitter, the printer or a JavaScript engine. tools/unwrap.mjs compares
   native Rust and the emitted JS. -/
namespace ScalarUnwrap

inductive Panic where
  | panic
  deriving DecidableEq, Repr

/-- The JS shape of an Option: `null` or an object with one `value` key. -/
inductive JsOption (α : Type) where
  | null
  | object (value : α)

/-- The JS shape of a Result: an object with exactly one of `ok` / `err`. -/
inductive JsResult (α β : Type) where
  | ok (value : α)
  | err (error : β)

def encodeOption : Option α → JsOption α
  | none => .null
  | some v => .object v

def encodeResult : Except β α → JsResult α β
  | .ok v => .ok v
  | .error e => .err e

/-! ## Rust -/

def rustUnwrap : Option α → Except Panic α
  | some v => .ok v
  | none => .error .panic

def rustUnwrapOr (o : Option α) (fallback : α) : α := o.getD fallback

def rustUnwrapOk : Except β α → Except Panic α
  | .ok v => .ok v
  | .error _ => .error .panic

def rustUnwrapOkOr (r : Except β α) (fallback : α) : α :=
  match r with
  | .ok v => v
  | .error _ => fallback

/-! ## JavaScript helpers -/

/-- `if (option === null) throw new Error("Rust panic"); return option.value;` -/
def jsUnwrap : JsOption α → Except Panic α
  | .null => .error .panic
  | .object v => .ok v

/-- `if (option === null) return fallback; return option.value;` -/
def jsUnwrapOr (o : JsOption α) (fallback : α) : α :=
  match o with
  | .null => fallback
  | .object v => v

/-- `if (!Object.hasOwn(result, "ok")) throw …; return result.ok;` -/
def jsUnwrapOk : JsResult α β → Except Panic α
  | .ok v => .ok v
  | .err _ => .error .panic

/-- `return Object.hasOwn(result, "ok") ? result.ok : fallback;` -/
def jsUnwrapOkOr (r : JsResult α β) (fallback : α) : α :=
  match r with
  | .ok v => v
  | .err _ => fallback

theorem unwrap_agrees (o : Option α) : jsUnwrap (encodeOption o) = rustUnwrap o := by
  cases o <;> rfl
theorem unwrap_or_agrees (o : Option α) (d : α) :
    jsUnwrapOr (encodeOption o) d = rustUnwrapOr o d := by
  cases o <;> rfl
theorem unwrap_ok_agrees (r : Except β α) : jsUnwrapOk (encodeResult r) = rustUnwrapOk r := by
  cases r <;> rfl
theorem unwrap_ok_or_agrees (r : Except β α) (d : α) :
    jsUnwrapOkOr (encodeResult r) d = rustUnwrapOkOr r d := by
  cases r <;> rfl

/-- A successful unwrap returns the payload the value was built from. -/
theorem unwrap_some (v : α) : jsUnwrap (encodeOption (some v)) = .ok v := rfl
theorem unwrap_none : jsUnwrap (encodeOption (none : Option α)) = .error .panic := rfl

#print axioms unwrap_agrees
#print axioms unwrap_or_agrees
#print axioms unwrap_ok_agrees
#print axioms unwrap_ok_or_agrees
end ScalarUnwrap
