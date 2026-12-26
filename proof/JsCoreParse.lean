import JsCore

/-!
# A fail-closed parser for JsCore

`parseProgram` reads module texts into `JsCore.Program`. It accepts only the
syntax `JsCore` models and rejects anything whose JavaScript meaning could
differ from the parse:

* Every statement ends in an explicit `;`. A line break directly after
  `return`, `throw`, `break` or `continue` is rejected, so automatic semicolon
  insertion never applies.
* Numerals are canonical decimal (optionally with an unsigned exponent, `1e3`)
  or `0x` hexadecimal integers of at most `2^53`. Fractions, signed exponents,
  separators and legacy octal are rejected. BigInt literals use only
  canonical decimal digits followed by `n`.
* Strings are double-quoted without escapes or line breaks.
* Only ASCII identifiers. Reserved words, contextual keywords and the modeled
  globals cannot be bound. Computed keys must be a literal string naming a
  permitted identifier. Object keys cannot be `__proto__` or repeat.
* Arrays are dense literals. Only a literal numeric subscript can be an
  assignment target. `void` is restricted to the effect-free `void 0`.
* Division occurs inside `Math.floor` and in the complete signed quotient
  declaration checked by `quotientDecl`. Both forms use integer operands.
* Loose equality (`==`, `!=`) and every other unsupported operator fail to parse.
* Whitespace is space, tab and line feed; comments are `//` to end of line.

The parser also enforces JavaScript's early errors through
`Program.wellFormed`.
-/
namespace JsCore.Parse
open JsCore

inductive Tok where
  | ident (s : String)
  | num (n : Nat)
  | str (s : String)
  | punct (s : String)
  /-- A decimal BigInt literal such as `255n`. -/
  | big (n : Nat)
  deriving DecidableEq, Repr

structure Token where
  tok : Tok
  /-- A line break separates this token from the previous one. -/
  newline : Bool
  deriving Repr

/-! ## Lexing -/

def isAsciiAlpha (c : Char) : Bool := ('a' ≤ c && c ≤ 'z') || ('A' ≤ c && c ≤ 'Z')
def isDigit (c : Char) : Bool := '0' ≤ c && c ≤ '9'
def identStart (c : Char) : Bool := isAsciiAlpha c || c == '_' || c == '$'
def identRest (c : Char) : Bool := identStart c || isDigit c

def hexValue (c : Char) : Option Nat :=
  if isDigit c then some (c.toNat - '0'.toNat)
  else if 'a' ≤ c && c ≤ 'f' then some (c.toNat - 'a'.toNat + 10)
  else if 'A' ≤ c && c ≤ 'F' then some (c.toNat - 'A'.toNat + 10)
  else none

def maxLiteral : Nat := 9007199254740992

def puncts3 : List String := ["===", "!==", ">>>"]
def puncts2 : List String := ["<=", ">=", "&&", "||", "+=", "-=", "<<", ">>", "=>"]
def puncts1 : List Char := ['(', ')', '{', '}', '[', ']', ',', ';', '.', ':', '=', '<', '>', '+', '-', '!', '%', '&', '|', '^', '?', '*']

def takeWhile' (p : Char → Bool) : List Char → List Char × List Char
  | [] => ([], [])
  | c :: rest => if p c then let (a, b) := takeWhile' p rest; (c :: a, b) else ([], c :: rest)

def skipLine : List Char → List Char
  | [] => []
  -- Leave every JS line terminator for the lexer. It accepts LF only and
  -- must reject the others so no executable expression disappears into a comment.
  | c :: rest =>
    if c == '\n' || c == '\r' || c == '\u2028' || c == '\u2029' then c :: rest
    else skipLine rest

def hexDigitsValue : List Char → Option Nat
  | [] => some 0
  | ds => ds.foldlM (fun n c => (n * 16 + ·) <$> hexValue c) 0

/-- A number token and the rest of the input. -/
def lexNumber (cs : List Char) : Option (Nat × List Char) := do
  let (value, rest) ← match cs with
    | '0' :: x :: rest =>
        if x == 'x' || x == 'X' then
          let (ds, rest) := takeWhile' (fun c => (hexValue c).isSome) rest
          if ds.isEmpty then none else pure (← hexDigitsValue ds, rest)
        else
          let (ds, rest) := takeWhile' isDigit cs
          if ds.length > 1 then none else pure (decimalValue ds, rest)
    | _ =>
        let (ds, rest) := takeWhile' isDigit cs
        if ds.length > 1 && ds.head? == some '0' then none else
        -- An unsigned decimal exponent (`1e3`, as printers shorten 1000): an
        -- integer; longer exponents are refused before the power is formed.
        match rest with
        | 'e' :: rest' =>
          let (es, rest') := takeWhile' isDigit rest'
          if es.isEmpty || es.length > 2 then none
          else pure (decimalValue ds * 10 ^ decimalValue es, rest')
        | _ => pure (decimalValue ds, rest)
  match rest with
  | c :: _ => if identRest c || c == '.' then none else pure ()
  | [] => pure ()
  if value > maxLiteral then none else pure (value, rest)

/-- A decimal BigInt literal (`0n`, `255n`): canonical digits, then `n`, then
no identifier character. -/
def lexBigInt (cs : List Char) : Option (Nat × List Char) :=
  let (ds, rest) := takeWhile' isDigit cs
  if ds.isEmpty || (ds.length > 1 && ds.head? == some '0') then none else
  match rest with
  | 'n' :: rest' => match rest' with
    | c :: _ => if identRest c || c == '.' then none else some (decimalValue ds, rest')
    | [] => some (decimalValue ds, rest')
  | _ => none

private def lexWith {α : Type} (push : α → Token → α) : Nat → List Char → Bool → α → Option α
  | 0, _, _, _ => none
  | _ + 1, [], _, out => some out
  | fuel + 1, c :: rest, nl, out =>
    if c == ' ' || c == '\t' then lexWith push fuel rest nl out
    else if c == '\n' then lexWith push fuel rest true out
    else if c == '/' then
      match rest with
      | '/' :: rest => lexWith push fuel (skipLine rest) nl out
      | _ => lexWith push fuel rest false (push out ⟨.punct "/", nl⟩)
    else if identStart c then
      let (word, rest') := takeWhile' identRest (c :: rest)
      lexWith push fuel rest' false (push out ⟨.ident (String.ofList word), nl⟩)
    else if isDigit c then
      match lexBigInt (c :: rest) with
      | some (n, rest') => lexWith push fuel rest' false (push out ⟨.big n, nl⟩)
      | none => do
        let (n, rest') ← lexNumber (c :: rest)
        lexWith push fuel rest' false (push out ⟨.num n, nl⟩)
    else if c == '"' then
      let (body, rest') := takeWhile' (fun c => c != '"' && c != '\\' && c != '\n' && c != '\r') rest
      match rest' with
      | '"' :: rest' => lexWith push fuel rest' false (push out ⟨.str (String.ofList body), nl⟩)
      | _ => none
    else
      let three := String.ofList (c :: rest.take 2)
      let two := String.ofList (c :: rest.take 1)
      if puncts3.contains three then lexWith push fuel (rest.drop 2) false (push out ⟨.punct three, nl⟩)
      else if puncts2.contains two then lexWith push fuel (rest.drop 1) false (push out ⟨.punct two, nl⟩)
      else if puncts1.contains c then lexWith push fuel rest false (push out ⟨.punct (String.singleton c), nl⟩)
      else none

-- Expose the original forward-array lexer as a reference for all inputs.
def lex : Nat → List Char → Bool → Array Token → Option (Array Token) :=
  lexWith Array.push

private theorem lexWith_map {α β : Type} (add : α → Token → α) (insert : β → Token → β)
    (f : α → β) (step : ∀ a t, f (add a t) = insert (f a) t)
    (fuel : Nat) (cs : List Char) (nl : Bool) (out : α) :
    (lexWith add fuel cs nl out).map f = lexWith insert fuel cs nl (f out) := by
  induction fuel generalizing cs nl out with
  | zero => rfl
  | succ fuel ih =>
    cases cs with
    | nil => rfl
    | cons c rest =>
      simp only [lexWith]
      repeat' first | rw [ih, step] | exact ih .. | rfl | split
      cases lexNumber (c :: rest) <;> simp [ih, step]

/-- Kernel reduction of Array.push traverses the accumulated tokens each time.
Collect them in reverse and reverse once, preserving every newline flag. -/
def tokenizeChars (cs : List Char) : Option (List Token) :=
  List.reverse <$> lexWith (fun ts t => t :: ts) (cs.length + 1) cs true []

theorem tokenizeChars_eq_array (cs : List Char) :
    tokenizeChars cs = (·.toList) <$> lex (cs.length + 1) cs true #[] := by
  have h := lexWith_map Array.push (fun ts t => t :: ts)
    (fun a => a.toList.reverse) (by intro a t; simp) (cs.length + 1) cs true #[]
  unfold tokenizeChars lex
  rw [show ([] : List Token) = (#[] : Array Token).toList.reverse from rfl, ← h]
  cases e : lexWith Array.push (cs.length + 1) cs true #[] <;> simp [e]

def tokenize (text : String) : Option (List Token) := tokenizeChars text.toList

/-! ## Parsing -/

def reserved : List String :=
  ["break", "case", "catch", "class", "const", "continue", "debugger", "default",
    "delete", "do", "else", "enum", "export", "extends", "false", "finally", "for",
    "function", "if", "import", "in", "instanceof", "new", "null", "return", "super",
    "switch", "this", "throw", "true", "try", "typeof", "var", "void", "while",
    "with", "yield", "let", "static", "implements", "interface", "package",
    "private", "protected", "public", "await", "async", "of", "as", "from", "get",
    "set", "eval", "arguments", "undefined", "NaN", "Infinity", "Number", "BigInt",
    "Uint8Array", "Array", "Error", "TypeError", "RangeError", "Object", "globalThis", "Math",
    "__proto__", "constructor", "prototype"]

abbrev Tokens := List Token

def isPunct (s : String) : Tokens → Bool
  | ⟨.punct p, _⟩ :: _ => p == s
  | _ => false

def isWord (s : String) : Tokens → Bool
  | ⟨.ident w, _⟩ :: _ => w == s
  | _ => false

def punct (s : String) : Tokens → Option Tokens
  | ⟨.punct p, _⟩ :: rest => if p == s then some rest else none
  | _ => none

def word (s : String) : Tokens → Option Tokens
  | ⟨.ident w, _⟩ :: rest => if w == s then some rest else none
  | _ => none

/-- A bindable, non-reserved identifier. -/
def name : Tokens → Option (Name × Tokens)
  | ⟨.ident w, _⟩ :: rest => if reserved.contains w then none else some (w, rest)
  | _ => none

/-- The next token is on the same line. -/
def sameLine : Tokens → Bool
  | t :: _ => !t.newline
  | [] => false

def ctor : String → Option Ctor
  | "Error" => some .error
  | "TypeError" => some .typeError
  | "RangeError" => some .rangeError
  | _ => none

def literal : Tokens → Option (Lit × Tokens)
  | ⟨.num n, _⟩ :: rest => some (.num n, rest)
  | ⟨.str s, _⟩ :: rest => some (.str s, rest)
  | ⟨.big n, _⟩ :: rest => some (.big n, rest)
  | _ => none

/-- A computed property may only spell a name we already accept as a plain key. -/
def fieldName : Tokens → Option (Name × Tokens)
  | ⟨.punct "[", _⟩ :: ⟨.str s, _⟩ :: ⟨.punct "]", _⟩ :: rest => do
      let c :: cs := s.toList | none
      if identStart c && cs.all identRest && !reserved.contains s then some (s, rest) else none
  | ts => name ts

/-- A nonnegative integer literal has a fixed, canonical property key.
Dynamic subscripts still use the typed-array read semantics. -/
def subscript (o : Expr) : Expr → Expr
  | .lit (.num n) => .field o (toString n)
  -- `o["key"]` is `o.key` for a key we accept as a plain name.
  | .lit (.str k) => match k.toList with
    | c :: cs => if identStart c && cs.all identRest && !reserved.contains k then .field o k
      else .index o (.lit (.str k))
    | [] => .index o (.lit (.str k))
  | i => .index o i

/-- Only the immediately enclosing `| 0` erases the sign of a zero remainder.
Both operands are still evaluated exactly once, left to right. -/
def bitOr : Expr → Expr → Expr
  | .bin .rem x y, .lit (.num 0) => .bin .remI32 x y
  | x, y => .bin .bor x y

/-- Fuse only a product immediately followed by a literal positive zero.
    Preserve evaluation order and the distinct semantics of a bare product. -/
def add : Expr → Expr → Expr
  | .bin .mul x y, .lit (.num 0) => .bin .mulAddZero x y
  | x, y => .bin .add x y

def distinctKeys (fields : List (Name × Expr)) : Bool := distinct (fields.map (·.1))

/-- The shared i32 quotient always divides an exact multiple of y. See the
    signed division certificate for the identity, bounds and evaluation proof.
    Read only simple names. Neither re-reading nor sign tests can run JS code.
    Outside the two i32 ranges the denominator is zero, so floorDiv is stuck.
    The final ToInt32 erases a possible minus zero. -/
def signedQuotient (a b : Name) : Expr :=
  let x := Expr.var a
  let y := Expr.var b
  let zero := Expr.lit (.num 0)
  let i32 (u : Expr) := Expr.and (.isInteger u) (.and
    (.bin .ge u (.lit (.num (-2147483648)))) (.bin .le u (.lit (.num 2147483647))))
  let negative (u : Expr) := Expr.bin .lt u zero
  let magnitude (u : Expr) := Expr.cond (negative u) (.bin .sub zero u) u
  let denom := Expr.cond (.and (i32 x) (i32 y)) (magnitude y) zero
  let q := Expr.floorDiv (magnitude x) denom
  let same := Expr.bin .strictEq (negative x) (negative y)
  .bin .bor (.cond same q (.bin .sub zero q)) zero

/-- Exact unsigned quotient in a checked Option. The zero branch
    preserves the original input. Otherwise, on two u32 values with a
    positive divisor, `x - x % y` is an exact multiple of y in [0, x].
    The quotient is an exactly representable integer. The denominator
    guard and `floorDiv` leave out-of-range and negative operands stuck. -/
def unsignedQuotient (a b : Name) : Expr :=
  let x := Expr.var a
  let y := Expr.var b
  let zero := Expr.lit (.num 0)
  let bound := Expr.lit (.num 4294967295)
  let denom := Expr.cond (.and (.bin .le x bound) (.bin .le y bound)) y zero
  .cond (.bin .strictEq x zero) x (.floorDiv x denom)

/-- Only consume one complete final field. Identifiers must match at
    every read and operands may not contain calls or property accesses.
    Leave the brace for the ordinary field parser. -/
def quotientField : Tokens → Option (Expr × Tokens)
  | ⟨.ident z, _⟩ :: ⟨.punct "===", _⟩ :: ⟨.num 0, _⟩ :: ⟨.punct "?", _⟩ ::
    ⟨.ident z', _⟩ :: ⟨.punct ":", _⟩ :: ⟨.punct "(", _⟩ ::
    ⟨.ident x, _⟩ :: ⟨.punct "-", _⟩ :: ⟨.ident x', _⟩ :: ⟨.punct "%", _⟩ ::
    ⟨.ident y, _⟩ :: ⟨.punct ")", _⟩ :: ⟨.punct "/", _⟩ :: ⟨.ident y', _⟩ :: rest =>
      if isPunct "}" rest && z == x && z' == x && x == x' && y == y' &&
          !reserved.contains x && !reserved.contains y then
        some (unsignedQuotient x y, rest)
      else none
  | ⟨.punct "(", _⟩ :: ⟨.ident x, _⟩ :: ⟨.punct "-", _⟩ :: ⟨.ident x', _⟩ ::
    ⟨.punct "%", _⟩ :: ⟨.ident y, _⟩ :: ⟨.punct ")", _⟩ :: ⟨.punct "/", _⟩ ::
    ⟨.ident y', _⟩ :: ⟨.punct "|", _⟩ :: ⟨.num 0, _⟩ :: rest =>
      if isPunct "}" rest && x == x' && y == y' && !reserved.contains x && !reserved.contains y then
        some (signedQuotient x y, rest)
      else none
  | _ => none

mutual
def expr : Nat → Tokens → Option (Expr × Tokens)
  | 0, _ => none
  | f + 1, ts => do
      let (l, ts) ← andExpr f ts
      let (c, ts) ← orTail f l ts
      -- `c ? y : n`, right-associative; `?.` and `??` lex as `?` and fail here.
      match punct "?" ts with
      | some ts => do
          let (y, ts) ← expr f ts
          let ts ← punct ":" ts
          let (n, ts) ← expr f ts
          return (.cond c y n, ts)
      | none => some (c, ts)

def orTail : Nat → Expr → Tokens → Option (Expr × Tokens)
  | 0, _, _ => none
  | f + 1, l, ts =>
      match punct "||" ts with
      | some ts => do let (r, ts) ← andExpr f ts; orTail f (.or l r) ts
      | none => some (l, ts)

def andExpr : Nat → Tokens → Option (Expr × Tokens)
  | 0, _ => none
  | f + 1, ts => do
      let (l, ts) ← borExpr f ts
      andTail f l ts

def andTail : Nat → Expr → Tokens → Option (Expr × Tokens)
  | 0, _, _ => none
  | f + 1, l, ts =>
      match punct "&&" ts with
      | some ts => do let (r, ts) ← borExpr f ts; andTail f (.and l r) ts
      | none => some (l, ts)

/-- `|`, then `^`, then `&`, each binding tighter than the last and looser
than `===`. -/
def borExpr : Nat → Tokens → Option (Expr × Tokens)
  | 0, _ => none
  | f + 1, ts => do
      let (l, ts) ← bxorExpr f ts
      borTail f l ts

def borTail : Nat → Expr → Tokens → Option (Expr × Tokens)
  | 0, _, _ => none
  | f + 1, l, ts =>
      match punct "|" ts with
      | some ts => do let (r, ts) ← bxorExpr f ts; borTail f (bitOr l r) ts
      | none => some (l, ts)

def bxorExpr : Nat → Tokens → Option (Expr × Tokens)
  | 0, _ => none
  | f + 1, ts => do
      let (l, ts) ← bandExpr f ts
      bxorTail f l ts

def bxorTail : Nat → Expr → Tokens → Option (Expr × Tokens)
  | 0, _, _ => none
  | f + 1, l, ts =>
      match punct "^" ts with
      | some ts => do let (r, ts) ← bandExpr f ts; bxorTail f (.bin .bxor l r) ts
      | none => some (l, ts)

def bandExpr : Nat → Tokens → Option (Expr × Tokens)
  | 0, _ => none
  | f + 1, ts => do
      let (l, ts) ← eqExpr f ts
      bandTail f l ts

def bandTail : Nat → Expr → Tokens → Option (Expr × Tokens)
  | 0, _, _ => none
  | f + 1, l, ts =>
      match punct "&" ts with
      | some ts => do let (r, ts) ← eqExpr f ts; bandTail f (.bin .band l r) ts
      | none => some (l, ts)

def eqExpr : Nat → Tokens → Option (Expr × Tokens)
  | 0, _ => none
  | f + 1, ts => do
      let (l, ts) ← relExpr f ts
      eqTail f l ts

def eqTail : Nat → Expr → Tokens → Option (Expr × Tokens)
  | 0, _, _ => none
  | f + 1, l, ts =>
      match punct "===" ts, punct "!==" ts with
      | some ts, _ => do let (r, ts) ← relExpr f ts; eqTail f (.bin .strictEq l r) ts
      | _, some ts => do let (r, ts) ← relExpr f ts; eqTail f (.bin .strictNe l r) ts
      | none, none => some (l, ts)

def relExpr : Nat → Tokens → Option (Expr × Tokens)
  | 0, _ => none
  | f + 1, ts => do
      let (l, ts) ← shiftExpr f ts
      relTail f l ts

def relTail : Nat → Expr → Tokens → Option (Expr × Tokens)
  | 0, _, _ => none
  | f + 1, l, ts =>
      let op : Option (BinOp × Tokens) :=
        match punct "<" ts, punct ">" ts, punct "<=" ts, punct ">=" ts with
        | some ts, _, _, _ => some (.lt, ts)
        | _, some ts, _, _ => some (.gt, ts)
        | _, _, some ts, _ => some (.le, ts)
        | _, _, _, some ts => some (.ge, ts)
        | _, _, _, _ => none
      match op with
      | some (op, ts) => do let (r, ts) ← shiftExpr f ts; relTail f (.bin op l r) ts
      | none =>
        match word "instanceof" ts with
        | some ts => do
            let ts ← word "Uint8Array" ts
            relTail f (.isBytes l) ts
        | none => some (l, ts)

/-- `<<`, `>>` and `>>>` bind tighter than comparisons and looser than `+`. -/
def shiftExpr : Nat → Tokens → Option (Expr × Tokens)
  | 0, _ => none
  | f + 1, ts => do
      let (l, ts) ← addExpr f ts
      shiftTail f l ts

def shiftTail : Nat → Expr → Tokens → Option (Expr × Tokens)
  | 0, _, _ => none
  | f + 1, l, ts =>
      match punct ">>>" ts with
      | some ts => do let (r, ts) ← addExpr f ts; shiftTail f (.bin .ushr l r) ts
      | none => match punct "<<" ts with
        | some ts => do let (r, ts) ← addExpr f ts; shiftTail f (.bin .shl l r) ts
        | none => match punct ">>" ts with
          | some ts => do let (r, ts) ← addExpr f ts; shiftTail f (.bin .shr l r) ts
          | none => some (l, ts)

def addExpr : Nat → Tokens → Option (Expr × Tokens)
  | 0, _ => none
  | f + 1, ts => do
      let (l, ts) ← mulExpr f ts
      addTail f l ts

def addTail : Nat → Expr → Tokens → Option (Expr × Tokens)
  | 0, _, _ => none
  | f + 1, l, ts =>
      match punct "+" ts, punct "-" ts with
      | some ts, _ => do let (r, ts) ← mulExpr f ts; addTail f (add l r) ts
      | _, some ts => do let (r, ts) ← mulExpr f ts; addTail f (.bin .sub l r) ts
      | none, none => some (l, ts)

/-- `%` and `*` bind tighter than `+` and `-`. -/
def mulExpr : Nat → Tokens → Option (Expr × Tokens)
  | 0, _ => none
  | f + 1, ts => do
      let (l, ts) ← unary f ts
      mulTail f l ts

def mulTail : Nat → Expr → Tokens → Option (Expr × Tokens)
  | 0, _, _ => none
  | f + 1, l, ts =>
      match punct "%" ts, punct "*" ts with
      | some ts, _ => do let (r, ts) ← unary f ts; mulTail f (.bin .rem l r) ts
      | _, some ts => do let (r, ts) ← unary f ts; mulTail f (.bin .mul l r) ts
      | none, none => some (l, ts)

def unary : Nat → Tokens → Option (Expr × Tokens)
  | 0, _ => none
  -- Do not run suffixes on this result: `void 0[i]` is not `(void 0)[i]`.
  | _ + 1, ⟨.ident "void", _⟩ :: ⟨.num 0, _⟩ :: rest => some (.undef, rest)
  -- `void Array.prototype.sort.call(e, (a, b) => a - b)`: the only sort read.
  | f + 1, ⟨.ident "void", _⟩ :: ⟨.ident "Array", _⟩ :: ⟨.punct ".", _⟩ :: ⟨.ident "prototype", _⟩ ::
      ⟨.punct ".", _⟩ :: ⟨.ident "sort", _⟩ :: ⟨.punct ".", _⟩ :: ⟨.ident "call", _⟩ ::
      ⟨.punct "(", _⟩ :: rest => do
      let (e, rest) ← expr f rest
      let ⟨.punct ",", _⟩ :: ⟨.punct "(", _⟩ :: ⟨.ident x, _⟩ :: ⟨.punct ",", _⟩ :: ⟨.ident y, _⟩ ::
          ⟨.punct ")", _⟩ :: ⟨.punct "=>", _⟩ :: ⟨.ident x', _⟩ :: ⟨.punct "-", _⟩ :: ⟨.ident y', _⟩ ::
          ⟨.punct ")", _⟩ :: rest := rest | none
      if x = y ∨ reserved.contains x ∨ reserved.contains y then none else
      if x' = x ∧ y' = y then some (.sortNumbers false e, rest) else
      if x' = y ∧ y' = x then some (.sortNumbers true e, rest) else none
  -- `-` before a non-zero number literal is that negative number (no
  -- suffixes either: `-1[0]` is `-(1[0])`). `-0` is a double JsCore does not model.
  | _ + 1, ⟨.punct "-", _⟩ :: ⟨.num n, _⟩ :: rest =>
      if n = 0 then none else some (.lit (.num (-(n : Int))), rest)
  | f + 1, ts =>
      match punct "!" ts, word "typeof" ts with
      | some ts, _ => do let (e, ts) ← unary f ts; return (.not e, ts)
      | _, some ts => do let (e, ts) ← unary f ts; return (.typeOf e, ts)
      | none, none => do
          let (e, ts) ← primary f ts
          suffixes f e ts

def suffixes : Nat → Expr → Tokens → Option (Expr × Tokens)
  | 0, _, _ => none
  | f + 1, e, ts =>
      match punct "." ts, punct "[" ts with
      | some (⟨.ident "isWellFormed", _⟩ :: ⟨.punct "(", _⟩ :: ⟨.punct ")", _⟩ :: rest), _ =>
          suffixes f (.isWellFormed e) rest
      | some (⟨.ident "charCodeAt", _⟩ :: ⟨.punct "(", _⟩ :: rest), _ => do
          let (i, ts) ← expr f rest
          let ts ← punct ")" ts
          suffixes f (.charCodeAt e i) ts
      | some (⟨.ident "get", _⟩ :: ⟨.punct "(", _⟩ :: rest), _ => do
          let (args, rest) ← exprList f ")" rest
          suffixes f (.mapCall .get e args) rest
      | some (⟨.ident "has", _⟩ :: ⟨.punct "(", _⟩ :: rest), _ => do
          let (args, rest) ← exprList f ")" rest
          suffixes f (.mapCall .has e args) rest
      | some (⟨.ident "set", _⟩ :: ⟨.punct "(", _⟩ :: rest), _ => do
          let (args, rest) ← exprList f ")" rest
          suffixes f (.mapCall .set e args) rest
      | some ts, _ => do let (k, ts) ← name ts; suffixes f (.field e k) ts
      | _, some ts => do
          let (i, ts) ← expr f ts
          -- A negative index names no slot we model: refuse it, as before
          -- negative literals were read.
          if i matches .lit (.num (.negSucc _)) then none else
          let ts ← punct "]" ts
          suffixes f (subscript e i) ts
      | none, none => some (e, ts)

def primary : Nat → Tokens → Option (Expr × Tokens)
  | 0, _ => none
  | f + 1, ts =>
    match ts with
    | ⟨.num n, _⟩ :: rest => some (.lit (.num n), rest)
    | ⟨.str s, _⟩ :: rest => some (.lit (.str s), rest)
    | ⟨.big n, _⟩ :: rest => some (.lit (.big n), rest)
    -- `((v, n) => Array(n).fill(v))(a, b)`: the only arrow function read.
    | ⟨.punct "(", _⟩ :: ⟨.punct "(", _⟩ :: ⟨.ident v, _⟩ :: ⟨.punct ",", _⟩ :: ⟨.ident n, _⟩ ::
        ⟨.punct ")", _⟩ :: ⟨.punct "=>", _⟩ :: ⟨.ident "Array", _⟩ :: ⟨.punct "(", _⟩ :: ⟨.ident n', _⟩ ::
        ⟨.punct ")", _⟩ :: ⟨.punct ".", _⟩ :: ⟨.ident "fill", _⟩ :: ⟨.punct "(", _⟩ :: ⟨.ident v', _⟩ ::
        ⟨.punct ")", _⟩ :: ⟨.punct ")", _⟩ :: ⟨.punct "(", _⟩ :: rest => do
        if v = n ∨ v' ≠ v ∨ n' ≠ n ∨ reserved.contains v ∨ reserved.contains n then none else
        let (a, rest) ← expr f rest
        let rest ← punct "," rest
        let (b, rest) ← expr f rest
        let rest ← punct ")" rest
        return (.arrayFill a b, rest)
    | ⟨.punct "(", _⟩ :: rest => do
        let (e, rest) ← expr f rest
        let rest ← punct ")" rest
        return (e, rest)
    | ⟨.punct "{", _⟩ :: rest => do
        let (fields, rest) ← fieldList f rest
        if distinctKeys fields then return (.object .record fields, rest) else none
    | ⟨.punct "[", _⟩ :: rest => do
        let (es, rest) ← exprList f "]" rest
        if es.length > 4294967295 then none else
        return (.object .dense (es.zipIdx.map fun (e, i) => (toString i, e)), rest)
    | ⟨.ident "true", _⟩ :: rest => some (.bool true, rest)
    | ⟨.ident "false", _⟩ :: rest => some (.bool false, rest)
    | ⟨.ident "null", _⟩ :: rest => some (.null, rest)
    | ⟨.ident "undefined", _⟩ :: rest => some (.undef, rest)
    | ⟨.ident "Array", _⟩ :: rest => do
        let rest ← punct "." rest
        let rest ← word "isArray" rest
        let rest ← punct "(" rest
        let (e, rest) ← expr f rest
        let rest ← punct ")" rest
        return (.isArray e, rest)
    -- `Object.is(x, -0)` on a variable: no value JsCore models is `-0`, and
    -- `x !== x` reads `x` the same way and is false for every modelled value.
    | ⟨.ident "Object", _⟩ :: ⟨.punct ".", _⟩ :: ⟨.ident "is", _⟩ :: ⟨.punct "(", _⟩ :: ⟨.ident x, _⟩ ::
        ⟨.punct ",", _⟩ :: ⟨.punct "-", _⟩ :: ⟨.num 0, _⟩ :: ⟨.punct ")", _⟩ :: rest =>
        if reserved.contains x then none else some (.bin .strictNe (.var x) (.var x), rest)
    | ⟨.ident "Object", _⟩ :: ⟨.punct ".", _⟩ :: ⟨.ident "keys", _⟩ :: rest => do
        let rest ← punct "(" rest
        let (e, rest) ← expr f rest
        let rest ← punct ")" rest
        return (.ownKeys e, rest)
    | ⟨.ident "Object", _⟩ :: rest => do
        let rest ← punct "." rest
        let rest ← word "hasOwn" rest
        let rest ← punct "(" rest
        let (e, rest) ← expr f rest
        let rest ← punct "," rest
        let ⟨.str key, _⟩ :: rest := rest | none
        let rest ← punct ")" rest
        return (.hasOwn e key, rest)
    -- General expressions only admit `/` inside `Math.floor(a / b)`.
    -- quotientDecl separately accepts one complete local declaration.
    | ⟨.ident "Math", _⟩ :: ⟨.punct ".", _⟩ :: ⟨.ident "floor", _⟩ :: ⟨.punct "(", _⟩ :: rest => do
        let (a, rest) ← unary f rest
        let rest ← punct "/" rest
        let (b, rest) ← unary f rest
        let rest ← punct ")" rest
        return (.floorDiv a b, rest)
    | ⟨.ident "BigInt", _⟩ :: ⟨.punct "(", _⟩ :: rest => do
        let (e, rest) ← expr f rest
        let rest ← punct ")" rest
        return (.toBigInt e, rest)
    | ⟨.ident "Number", _⟩ :: ⟨.punct "(", _⟩ :: rest => do
        let (e, rest) ← expr f rest
        let rest ← punct ")" rest
        return (.toNumber e, rest)
    | ⟨.ident "Number", _⟩ :: rest => do
        let rest ← punct "." rest
        let rest ← word "isInteger" rest
        let rest ← punct "(" rest
        let (e, rest) ← expr f rest
        let rest ← punct ")" rest
        return (.isInteger e, rest)
    | ⟨.ident "new", _⟩ :: ⟨.ident "Map", _⟩ :: ⟨.punct "(", _⟩ :: ⟨.punct ")", _⟩ :: rest =>
        some (.newMap false, rest)
    | ⟨.ident "new", _⟩ :: ⟨.ident "WeakMap", _⟩ :: ⟨.punct "(", _⟩ :: ⟨.punct ")", _⟩ :: rest =>
        some (.newMap true, rest)
    | ⟨.ident "new", _⟩ :: ⟨.ident c, _⟩ :: rest => do
        let c ← ctor c
        let rest ← punct "(" rest
        let (args, rest) ← exprList f ")" rest
        return (.newError c args, rest)
    | _ => do
        let (n, rest) ← name ts
        match punct "(" rest with
        | some rest => do
            let (args, rest) ← exprList f ")" rest
            return (.call n args, rest)
        | none => return (.var n, rest)

/-- Call arguments or dense literal elements. No holes or trailing commas. -/
def exprList : Nat → String → Tokens → Option (List Expr × Tokens)
  | 0, _, _ => none
  | f + 1, close, ts =>
    match punct close ts with
    | some ts => some ([], ts)
    | none => do
        let (e, ts) ← expr f ts
        match punct "," ts with
        | some ts => do
            if isPunct close ts then none else
            let (rest, ts) ← exprList f close ts
            return (e :: rest, ts)
        | none => do
            let ts ← punct close ts
            return ([e], ts)

/-- Object fields after `{`, through the closing `}`. -/
def fieldList : Nat → Tokens → Option (List (Name × Expr) × Tokens)
  | 0, _ => none
  | f + 1, ts =>
    match punct "}" ts with
    | some ts => some ([], ts)
    | none => do
        let (k, ts) ← fieldName ts
        let ts ← punct ":" ts
        let (e, ts) ← match if k == "value" then quotientField ts else none with
          | some pair => some pair
          | none => expr f ts
        match punct "," ts with
        | some ts => do
            if isPunct "}" ts then none else
            let (rest, ts) ← fieldList f ts
            return ((k, e) :: rest, ts)
        | none => do
            let ts ← punct "}" ts
            return ([(k, e)], ts)
end

def target : Expr → Option Target
  | .var n => some (.var n)
  | .field o k => some (.field o k)
  | _ => none

def isCall : Expr → Bool
  | .call _ _ => true
  | .mapCall _ _ _ => true
  | _ => false

/-- `let`/`const` bindings through the `;`. -/
def bindings (f : Nat) (constant : Bool) : Nat → Tokens → Option (List (Name × Option Expr) × Tokens)
  | 0, _ => none
  | g + 1, ts => do
      let (n, ts) ← name ts
      let (init, ts) ← match punct "=" ts with
        | some ts => do let (e, ts) ← expr f ts; pure (some e, ts)
        | none => if constant then none else pure (none, ts)
      match punct "," ts with
      | some ts => do let (rest, ts) ← bindings f constant g ts; return ((n, init) :: rest, ts)
      | none => do let ts ← punct ";" ts; return ([(n, init)], ts)

/-- Only a whole local `const z = (x - x % y) / y | 0;`. Checking the
    delimiter, repeated identifiers and binding restrictions here avoids
    accepting arbitrary division, effectful operands or different precedence. -/
def quotientDecl : Tokens → Option (Stmt × Tokens)
  | ⟨.ident z, _⟩ :: ⟨.punct "=", _⟩ :: ⟨.punct "(", _⟩ ::
    ⟨.ident x, _⟩ :: ⟨.punct "-", _⟩ :: ⟨.ident x', _⟩ :: ⟨.punct "%", _⟩ ::
    ⟨.ident y, _⟩ :: ⟨.punct ")", _⟩ :: ⟨.punct "/", _⟩ :: ⟨.ident y', _⟩ ::
    ⟨.punct "|", _⟩ :: ⟨.num 0, _⟩ :: ⟨.punct ";", _⟩ :: rest =>
      if x == x' && y == y' && ![z, x, y].any reserved.contains then
        some (.decl true [(z, some (signedQuotient x y))], rest)
      else none
  | _ => none

def endsClause (ts : Tokens) : Bool := isPunct "}" ts || isWord "case" ts || isWord "default" ts

mutual
/-- One statement. `declaration` allows `let`/`const`, which JavaScript only
permits directly in a statement list. -/
def stmt : Nat → Bool → Tokens → Option (Stmt × Tokens)
  | 0, _, _ => none
  | f + 1, declaration, ts =>
    match ts with
    | ⟨.punct "{", _⟩ :: rest => do
        let (body, rest) ← stmtsUntil f (isPunct "}") rest
        let rest ← punct "}" rest
        return (.block body, rest)
    | ⟨.ident "let", _⟩ :: rest =>
        if declaration then do
          let (bs, rest) ← bindings f false (rest.length + 1) rest
          return (.decl false bs, rest)
        else none
    | ⟨.ident "const", _⟩ :: rest =>
        if declaration then
          match quotientDecl rest with
          | some result => some result
          | none => do
            let (bs, rest) ← bindings f true (rest.length + 1) rest
            return (.decl true bs, rest)
        else none
    | ⟨.ident "if", _⟩ :: rest => do
        let rest ← punct "(" rest
        let (c, rest) ← expr f rest
        let rest ← punct ")" rest
        let (yes, rest) ← stmt f false rest
        match word "else" rest with
        | some rest => do
            let (no, rest) ← stmt f false rest
            return (.branch c yes (some no), rest)
        | none => return (.branch c yes none, rest)
    | ⟨.ident "while", _⟩ :: rest => loop f none rest
    | ⟨.ident "switch", _⟩ :: rest => do
        let rest ← punct "(" rest
        let (subject, rest) ← expr f rest
        let rest ← punct ")" rest
        let rest ← punct "{" rest
        let (clauses, rest) ← clauseList f rest
        return (.switch subject clauses, rest)
    | ⟨.ident "break", _⟩ :: rest => jump f .brk rest
    | ⟨.ident "continue", _⟩ :: rest => jump f .cont rest
    | ⟨.ident "return", _⟩ :: rest =>
        if !sameLine rest then none else
        match punct ";" rest with
        | some rest => some (.ret none, rest)
        | none => do
            let (e, rest) ← expr f rest
            let rest ← punct ";" rest
            return (.ret (some e), rest)
    | ⟨.ident "throw", _⟩ :: rest =>
        if !sameLine rest then none else do
        let (e, rest) ← expr f rest
        let rest ← punct ";" rest
        return (.throw e, rest)
    | _ =>
      -- A label applies only to a `while` loop or a block.
      match name ts with
      | some (l, ⟨.punct ":", _⟩ :: ⟨.ident "while", _⟩ :: rest) => loop f (some l) rest
      | some (l, ⟨.punct ":", _⟩ :: rest@(⟨.punct "{", _⟩ :: _)) => do
          let (body, rest) ← stmt f false rest
          return (.labeled l body, rest)
      | _ => do
          let (e, rest) ← expr f ts
          let assignment : Option AssignOp :=
            if isPunct "=" rest then some .set
            else if isPunct "+=" rest then some .add
            else if isPunct "-=" rest then some .sub
            else none
          match assignment with
          | some op => do
              let t ← target e
              let (v, rest) ← expr f (rest.drop 1)
              let rest ← punct ";" rest
              return (.assign t op v, rest)
          | none =>
              if isCall e then do
                let rest ← punct ";" rest
                return (.eval e, rest)
              else none

/-- After `while`: the condition and body. -/
def loop : Nat → Option Name → Tokens → Option (Stmt × Tokens)
  | 0, _, _ => none
  | f + 1, label, ts => do
      let ts ← punct "(" ts
      let (c, ts) ← expr f ts
      let ts ← punct ")" ts
      let (body, ts) ← stmt f false ts
      return (.loop label c body, ts)

/-- After `break` or `continue`: an optional label on the same line, then `;`. -/
def jump : Nat → (Option Name → Stmt) → Tokens → Option (Stmt × Tokens)
  | 0, _, _ => none
  | _ + 1, make, ts =>
    if !sameLine ts then none else
    match punct ";" ts with
    | some ts => some (make none, ts)
    | none => do
        let (l, ts) ← name ts
        let ts ← punct ";" ts
        return (make (some l), ts)

def stmtsUntil : Nat → (Tokens → Bool) → Tokens → Option (List Stmt × Tokens)
  | 0, _, _ => none
  | f + 1, stop, ts =>
    if stop ts then some ([], ts)
    else if ts.isEmpty then none
    else do
      let (s, ts) ← stmt f true ts
      let (rest, ts) ← stmtsUntil f stop ts
      return (s :: rest, ts)

/-- `case`/`default` clauses through the switch's closing `}`. -/
def clauseList : Nat → Tokens → Option (List (Option Lit × List Stmt) × Tokens)
  | 0, _ => none
  | f + 1, ts =>
    match punct "}" ts with
    | some ts => some ([], ts)
    | none => do
        let (label, ts) ← match word "case" ts, word "default" ts with
          | some ts, _ => do let (l, ts) ← literal ts; pure (some l, ts)
          | _, some ts => pure (none, ts)
          | none, none => none
        let ts ← punct ":" ts
        let (body, ts) ← stmtsUntil f endsClause ts
        let (rest, ts) ← clauseList f ts
        return ((label, body) :: rest, ts)
end

/-- `a`, `a as b` lists inside braces, through the closing `}`. -/
def specifiers : Nat → Tokens → Option (List (Name × Name) × Tokens)
  | 0, _ => none
  | f + 1, ts => do
      let (n, ts) ← name ts
      let (alias, ts) ← match word "as" ts with
        | some ts => name ts
        | none => pure (n, ts)
      match punct "," ts with
      | some ts => do let (rest, ts) ← specifiers f ts; return ((n, alias) :: rest, ts)
      | none => do let ts ← punct "}" ts; return ([(n, alias)], ts)

def params : Nat → Tokens → Option (List Name × Tokens)
  | 0, _ => none
  | f + 1, ts =>
    match punct ")" ts with
    | some ts => some ([], ts)
    | none => do
        let (n, ts) ← name ts
        match punct "," ts with
        | some ts => do
            if isPunct ")" ts then none else
            let (rest, ts) ← params f ts
            return (n :: rest, ts)
        | none => do let ts ← punct ")" ts; return ([n], ts)

def function (f : Nat) (ts : Tokens) : Option (Function × Tokens) := do
  let ts ← word "function" ts
  let (n, ts) ← name ts
  let ts ← punct "(" ts
  let (ps, ts) ← params (ts.length + 1) ts
  let ts ← punct "{" ts
  let (body, ts) ← stmtsUntil f (isPunct "}") ts
  let ts ← punct "}" ts
  return (⟨n, ps, body⟩, ts)

/-! Module constants: a name a module declares with a top-level `const`
denotes that constant wherever no local of the same name is in scope, and
`Module.wellFormed` refuses any local of that name. So every variable read
of such a name becomes `Expr.global`. Exhausted fuel refuses the module. -/
mutual
def globalE (gs : List Name) : Nat → Expr → Option Expr
  | 0, _ => none
  | f + 1, e =>
    match e with
    | .var n => some (if gs.contains n then .global n else .var n)
    | .lit _ | .bool _ | .undef | .null | .global _ | .newMap _ => some e
    | .field o k => do return .field (← globalE gs f o) k
    | .index o i => do return .index (← globalE gs f o) (← globalE gs f i)
    | .object kind fields => do return .object kind (← globalFs gs f fields)
    | .call c args => do return .call c (← globalEs gs f args)
    | .isInteger a => do return .isInteger (← globalE gs f a)
    | .isBytes a => do return .isBytes (← globalE gs f a)
    | .newError c args => do return .newError c (← globalEs gs f args)
    | .typeOf a => do return .typeOf (← globalE gs f a)
    | .not a => do return .not (← globalE gs f a)
    | .bin op l r => do return .bin op (← globalE gs f l) (← globalE gs f r)
    | .and l r => do return .and (← globalE gs f l) (← globalE gs f r)
    | .or l r => do return .or (← globalE gs f l) (← globalE gs f r)
    | .toBigInt a => do return .toBigInt (← globalE gs f a)
    | .toNumber a => do return .toNumber (← globalE gs f a)
    | .isWellFormed a => do return .isWellFormed (← globalE gs f a)
    | .isArray a => do return .isArray (← globalE gs f a)
    | .hasOwn a k => do return .hasOwn (← globalE gs f a) k
    | .ownKeys a => do return .ownKeys (← globalE gs f a)
    | .cond c y n => do return .cond (← globalE gs f c) (← globalE gs f y) (← globalE gs f n)
    | .floorDiv a b => do return .floorDiv (← globalE gs f a) (← globalE gs f b)
    | .mapCall op r args => do return .mapCall op (← globalE gs f r) (← globalEs gs f args)
    | .charCodeAt a i => do return .charCodeAt (← globalE gs f a) (← globalE gs f i)
    | .arrayFill a n => do return .arrayFill (← globalE gs f a) (← globalE gs f n)
    | .sortNumbers d a => do return .sortNumbers d (← globalE gs f a)
def globalEs (gs : List Name) : Nat → List Expr → Option (List Expr)
  | 0, _ => none
  | _ + 1, [] => some []
  | f + 1, e :: rest => do return (← globalE gs f e) :: (← globalEs gs f rest)
def globalFs (gs : List Name) : Nat → List (Name × Expr) → Option (List (Name × Expr))
  | 0, _ => none
  | _ + 1, [] => some []
  | f + 1, (k, e) :: rest => do return (k, ← globalE gs f e) :: (← globalFs gs f rest)
end

mutual
def globalS (gs : List Name) : Nat → Stmt → Option Stmt
  | 0, _ => none
  | f + 1, s =>
    match s with
    | .decl c bindings => do return .decl c (← globalBs gs f bindings)
    | .assign (.var n) op e => do return .assign (.var n) op (← globalE gs f e)
    | .assign (.field o k) op e => do return .assign (.field (← globalE gs f o) k) op (← globalE gs f e)
    | .eval e => do return .eval (← globalE gs f e)
    | .block body => do return .block (← globalSs gs f body)
    | .branch c yes no => do
        let no ← match no with
          | some n => some (some (← globalS gs f n))
          | none => some none
        return .branch (← globalE gs f c) (← globalS gs f yes) no
    | .loop l c body => do return .loop l (← globalE gs f c) (← globalS gs f body)
    | .switch subject clauses => do return .switch (← globalE gs f subject) (← globalCs gs f clauses)
    | .brk l => some (.brk l)
    | .cont l => some (.cont l)
    | .ret none => some (.ret none)
    | .ret (some e) => do return .ret (some (← globalE gs f e))
    | .throw e => do return .throw (← globalE gs f e)
    | .labeled l body => do return .labeled l (← globalS gs f body)
def globalSs (gs : List Name) : Nat → List Stmt → Option (List Stmt)
  | 0, _ => none
  | _ + 1, [] => some []
  | f + 1, s :: rest => do return (← globalS gs f s) :: (← globalSs gs f rest)
def globalBs (gs : List Name) : Nat → List (Name × Option Expr) → Option (List (Name × Option Expr))
  | 0, _ => none
  | _ + 1, [] => some []
  | f + 1, (n, none) :: rest => do return (n, none) :: (← globalBs gs f rest)
  | f + 1, (n, some e) :: rest => do return (n, some (← globalE gs f e)) :: (← globalBs gs f rest)
def globalCs (gs : List Name) : Nat → List (Option Lit × List Stmt) → Option (List (Option Lit × List Stmt))
  | 0, _ => none
  | _ + 1, [] => some []
  | f + 1, (l, body) :: rest => do return (l, ← globalSs gs f body) :: (← globalCs gs f rest)
end

/-- Read the module's constant names as `Expr.global` in its functions and
in later constants' initialisers. A module without constants is unchanged. -/
def globalize (fuel : Nat) (m : Module) : Option Module :=
  if m.consts.isEmpty then some m else do
  let gs := m.consts.map (·.1)
  let functions ← m.functions.mapM fun fn => do
    return { fn with body := ← globalSs gs fuel fn.body }
  let consts ← m.consts.mapM fun (n, e) => do return (n, ← globalE gs fuel e)
  return { m with functions, consts }

def items : Nat → Nat → Module → Tokens → Option Module
  | 0, _, _, _ => none
  | _ + 1, _, m, [] => some { m with
      imports := m.imports.reverse, functions := m.functions.reverse }
  | g + 1, f, m, ts =>
    match word "import" ts, word "export" ts with
    | some ts, _ => do
        let ts ← punct "{" ts
        let (names, ts) ← specifiers (ts.length + 1) ts
        let ts ← word "from" ts
        let ⟨.str source, _⟩ :: ts := ts | none
        let ts ← punct ";" ts
        items g f { m with imports := ⟨source, names⟩ :: m.imports } ts
    | _, some ts =>
        match punct "{" ts with
        | some ts => do
            let (names, ts) ← specifiers (ts.length + 1) ts
            let ts ← punct ";" ts
            items g f { m with exports := m.exports ++ names } ts
        | none => do
            let (fn, ts) ← function f ts
            items g f { m with
              functions := fn :: m.functions, exports := m.exports ++ [(fn.name, fn.name)] } ts
    | none, none =>
      match ts with
      | ⟨.ident "const", _⟩ :: ts => do
          let (n, ts) ← name ts
          let ts ← punct "=" ts
          let (e, ts) ← expr f ts
          let ts ← punct ";" ts
          items g f { m with consts := m.consts ++ [(n, e)] } ts
      | _ => do
        let (fn, ts) ← function f ts
        items g f { m with functions := fn :: m.functions } ts

/-- Parse a module given as its characters. The kernel can evaluate this
directly, without decoding a `String`. -/
def parseModuleChars (cs : List Char) : Option Module := do
  let ts ← tokenizeChars cs
  let fuel := 16 * ts.length + 64
  let m ← items (ts.length + 1) fuel ⟨[], [], [], [], []⟩ ts
  globalize fuel m

def parseModule (text : String) : Option Module := parseModuleChars text.toList

/-- Parse every module and check JavaScript's load-time errors. -/
def parseProgramChars (modules : List (String × List Char)) : Option Program := do
  let p ← modules.mapM fun (path, cs) => do return (path, ← parseModuleChars cs)
  if Program.wellFormed p then some p else none

def parseProgram (modules : List (String × String)) : Option Program :=
  parseProgramChars (modules.map fun (path, text) => (path, text.toList))

end JsCore.Parse
