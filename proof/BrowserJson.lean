import BrowserGuards

/-!
A model of `JSON.stringify` and `JSON.parse` on `JsVal`, for TodoMVC's
storage. `print` covers the values a snapshot is built from and makes no claim
(`none`) about the rest. `parse` is fail-closed: it reports a `SyntaxError` as
`syntax`, and numbers it does not model (fractions, exponents, integers past
2^53, escaped surrogates) as `unmodelled` rather than guessing.
`BrowserStorage.lean` proves the round trip; `tools/browser_storage_diff.mjs`
checks both functions against V8.
-/

namespace BrowserBoundary.Storage

open BrowserBoundary

/-! ## Printing -/

def hexDigit (n : Nat) : Char :=
  if n < 10 then Char.ofNat (48 + n) else Char.ofNat (87 + n)

/-- `JSON.stringify`'s escape for one character of a well-formed string. -/
def escapeChar (c : Char) : List Char :=
  if c = '"' then ['\\', '"']
  else if c = '\\' then ['\\', '\\']
  else if c = Char.ofNat 8 then ['\\', 'b']
  else if c = '\t' then ['\\', 't']
  else if c = '\n' then ['\\', 'n']
  else if c = Char.ofNat 12 then ['\\', 'f']
  else if c = '\r' then ['\\', 'r']
  else if c.toNat < 32 then ['\\', 'u', '0', '0', hexDigit (c.toNat / 16), hexDigit (c.toNat % 16)]
  else [c]

def printString (s : String) : List Char :=
  '"' :: s.toList.flatMap escapeChar ++ ['"']

/-- Decimal digits, most significant first, with no leading zero. -/
def digits (n : Nat) : List Char :=
  if n < 10 then [Char.ofNat (48 + n)] else digits (n / 10) ++ [Char.ofNat (48 + n % 10)]
termination_by n
decreasing_by omega

/-! ## Parsing -/

inductive Fault where
  /-- `JSON.parse` throws a `SyntaxError`. -/
  | syntax
  /-- Valid JSON whose value the model does not describe. -/
  | unmodelled

abbrev Parsed (α : Type) := Except Fault (α × List Char)

def isWs (c : Char) : Bool := c = ' ' || c = '\t' || c = '\n' || c = '\r'

def skipWs : List Char → List Char
  | [] => []
  | c :: rest => if isWs c then skipWs rest else c :: rest

def isDigit (c : Char) : Bool := '0' ≤ c && c ≤ '9'

def hexVal (c : Char) : Option Nat :=
  if '0' ≤ c ∧ c ≤ '9' then some (c.toNat - 48)
  else if 'a' ≤ c ∧ c ≤ 'f' then some (c.toNat - 87)
  else if 'A' ≤ c ∧ c ≤ 'F' then some (c.toNat - 55)
  else none

def hex4 (a b c d : Char) : Option Nat := do
  return (← hexVal a) * 4096 + (← hexVal b) * 256 + (← hexVal c) * 16 + (← hexVal d)

/-- The character a one-letter escape stands for. -/
def unescape (e : Char) : Option Char :=
  if e = '"' then some '"'
  else if e = '\\' then some '\\'
  else if e = '/' then some '/'
  else if e = 'b' then some (Char.ofNat 8)
  else if e = 'f' then some (Char.ofNat 12)
  else if e = 'n' then some '\n'
  else if e = 'r' then some '\r'
  else if e = 't' then some '\t'
  else none

def consChar (c : Char) : Parsed (List Char) → Parsed (List Char)
  | .ok (s, rest) => .ok (c :: s, rest)
  | .error e => .error e

/-- The characters of a string after its opening quote, up to and past the
    closing one. -/
def parseStringBody : List Char → Parsed (List Char)
  | [] => .error .syntax
  | c :: rest =>
    if c = '"' then .ok ([], rest)
    else if c = '\\' then
      match rest with
      | [] => .error .syntax
      | e :: rest₂ =>
        match unescape e with
        | some ch => consChar ch (parseStringBody rest₂)
        | none =>
          if e = 'u' then
            match rest₂ with
            | a :: b :: c₂ :: d :: rest₃ =>
              match hex4 a b c₂ d with
              | some n =>
                if 0xD800 ≤ n ∧ n ≤ 0xDFFF then .error .unmodelled
                else consChar (Char.ofNat n) (parseStringBody rest₃)
              | none => .error .syntax
            | _ => .error .syntax
          else .error .syntax
    else if c.toNat < 32 then .error .syntax
    else consChar c (parseStringBody rest)

/-- The longest run of digits at the front. -/
def spanDigits : List Char → List Char × List Char
  | [] => ([], [])
  | c :: rest =>
    if isDigit c then
      let (ds, after) := spanDigits rest
      (c :: ds, after)
    else ([], c :: rest)

def digitsValue (ds : List Char) : Nat := ds.foldl (fun acc c => acc * 10 + (c.toNat - 48)) 0

def splitSign : List Char → Bool × List Char
  | '-' :: rest => (true, rest)
  | rest => (false, rest)

/-- A JSON number. Only integers up to 2^53 in magnitude are modelled. -/
def parseNumber (cs : List Char) : Parsed JsVal :=
  let (neg, body) := splitSign cs
  match spanDigits body with
  | ([], _) => .error .syntax
  | (d :: more, rest) =>
    if d = '0' ∧ more ≠ [] then .error .syntax
    else match rest with
      | '.' :: _ | 'e' :: _ | 'E' :: _ => .error .unmodelled
      | _ =>
        let n := digitsValue (d :: more)
        if 2 ^ 53 < n then .error .unmodelled
        else if neg then
          (if n = 0 then .ok (.num .negZero, rest) else .ok (.num (.int (-(n : Int))), rest))
        else .ok (.num (.int n), rest)

/-! ## Values -/

mutual
/-- `JSON.stringify` on the values a snapshot is built from. `none` makes no
    claim: `undefined`, functions, fractions, lone surrogates and bigints are
    left out of the model, as are integers past 2^53. Non-enumerable properties are skipped, as
    `JSON.stringify` skips them. -/
def print : JsVal → Option (List Char)
  | .null => some ['n', 'u', 'l', 'l']
  | .bool true => some ['t', 'r', 'u', 'e']
  | .bool false => some ['f', 'a', 'l', 's', 'e']
  | .num (.int z) =>
    -- Past 2^53 V8 may print an exponent; those integers are left out.
    if z.natAbs ≤ 2 ^ 53 then some (if 0 ≤ z then digits z.toNat else '-' :: digits (-z).toNat)
    else none
  | .num .negZero => some ['0']
  | .str s => some (printString s)
  | .arr items => (printItems items).map fun body => '[' :: body ++ [']']
  | .obj fields => (printFields fields).map fun body => '{' :: body ++ ['}']
  | _ => none

def printItems : List JsVal → Option (List Char)
  | [] => some []
  | [v] => print v
  | v :: w :: rest => do
    let first ← print v
    let more ← printItems (w :: rest)
    return first ++ ',' :: more

def printFields : List (String × Bool × JsVal) → Option (List Char)
  | [] => some []
  | (k, enumerable, v) :: rest => do
    let more ← printFields rest
    if !enumerable then return more
    let value ← print v
    let field := printString k ++ ':' :: value
    return if more.isEmpty then field else field ++ ',' :: more
end

/-- Assign a parsed property: a repeated key keeps its place and takes the new
    value, as `JSON.parse` does. -/
def setField : List (String × Bool × JsVal) → String → JsVal → List (String × Bool × JsVal)
  | [], k, v => [(k, true, v)]
  | (k', e, v') :: rest, k, v =>
    if k' = k then (k, true, v) :: rest else (k', e, v') :: setField rest k v

mutual
/-- One JSON value after optional whitespace. Fuel bounds nesting and list
    length; `parse` gives enough for any input. -/
def parseValue : Nat → List Char → Parsed JsVal
  | 0, _ => .error .unmodelled
  | fuel + 1, cs =>
    match skipWs cs with
    | 'n' :: 'u' :: 'l' :: 'l' :: rest => .ok (.null, rest)
    | 't' :: 'r' :: 'u' :: 'e' :: rest => .ok (.bool true, rest)
    | 'f' :: 'a' :: 'l' :: 's' :: 'e' :: rest => .ok (.bool false, rest)
    | '"' :: rest =>
      match parseStringBody rest with
      | .ok (s, rest) => .ok (.str (String.ofList s), rest)
      | .error e => .error e
    | '[' :: rest =>
      match skipWs rest with
      | ']' :: rest => .ok (.arr [], rest)
      | _ => parseItems fuel [] rest
    | '{' :: rest =>
      match skipWs rest with
      | '}' :: rest => .ok (.obj [], rest)
      | _ => parseFields fuel [] rest
    | cs => parseNumber cs

def parseItems : Nat → List JsVal → List Char → Parsed JsVal
  | 0, _, _ => .error .unmodelled
  | fuel + 1, acc, cs =>
    match parseValue fuel cs with
    | .error e => .error e
    | .ok (v, rest) =>
      match skipWs rest with
      | ',' :: rest => parseItems fuel (acc ++ [v]) rest
      | ']' :: rest => .ok (.arr (acc ++ [v]), rest)
      | _ => .error .syntax

def parseFields : Nat → List (String × Bool × JsVal) → List Char → Parsed JsVal
  | 0, _, _ => .error .unmodelled
  | fuel + 1, acc, cs =>
    match skipWs cs with
    | '"' :: rest =>
      match parseStringBody rest with
      | .error e => .error e
      | .ok (key, rest) =>
        match skipWs rest with
        | ':' :: rest =>
          match parseValue fuel rest with
          | .error e => .error e
          | .ok (v, rest) =>
            let acc := setField acc (String.ofList key) v
            match skipWs rest with
            | ',' :: rest => parseFields fuel acc rest
            | '}' :: rest => .ok (.obj acc, rest)
            | _ => .error .syntax
        | _ => .error .syntax
    | _ => .error .syntax
end

/-- `JSON.parse`: one value, then only whitespace. -/
def parse (text : List Char) : Except Fault JsVal :=
  match parseValue (2 * text.length + 2) text with
  | .ok (v, rest) => if skipWs rest = [] then .ok v else .error .syntax
  | .error e => .error e

end BrowserBoundary.Storage
