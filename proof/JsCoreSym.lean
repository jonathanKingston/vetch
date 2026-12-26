import JsCoreScalar
import JsCoreParseHelper

/-!
# A symbolic executor for emitted JavaScript

`symExport` runs an exported JsCore function symbolically and returns the
scalar `Tree` it computes, or `none` when the code leaves the forms it
understands. It follows what the emitters print:

* `let` and `const` locals, including locals declared without a value and
  assigned later (`v0 = ...`), with JavaScript's block scoping;
* `if` with or without `else`, where a branch may fall through to the
  statements after it;
* calls to any function of the program, local or imported, which are
  inlined (the checked `u32` helpers and the entry guards are recognised by
  shape instead);
* object and dense array literals, field reads and field writes, tracked in
  a symbolic heap. Dense arrays have fixed own slots indexed by literal keys;
* `Uint8Array` arguments: their `length` and in-range byte reads;
* `+=` on `u32` locals whose result stays in range;
* `switch` on a `u32` with numeric cases, `default` and fall-through;
* labelled or unlabelled `while` loops with `break` and `continue`. A loop is
  summarised once: every mutable scalar local becomes part of the loop state,
  locals not yet assigned may hold anything, and the body must leave every
  other local and the heap as it found them.

`symExport_sound` (in `JsCoreSymSound.lean`) proves once, for every program,
that calling the export behaves exactly as the computed tree. A certificate
then only has to compare that tree with the one Aeneas exports for the Rust
source (`Tree.canon` puts both in one normal form) or prove a property of it.

The executor is fail-closed: anything it does not model makes it return
`none`.
-/
namespace JsCore.Sym
open JsCore JsCore.Scalar

/-! ## Recognised helpers -/

/-- `throw new C("message")`, alone or as the only statement of a block. -/
def isThrow : Stmt → Bool
  | .throw (.newError _ [.lit (.str _)]) => true
  | .block [.throw (.newError _ [.lit (.str _)])] => true
  | _ => false

def isEmptyElse : Option Stmt → Bool
  | none => true
  | some (.block []) => true
  | _ => false

/-- A checked `u32` helper: `const s = l op r; if (s out of range) throw ...; return s;` -/
def helper? (fn : Function) : Option Op :=
  match fn.params, fn.body with
  | [l, r], [.decl true [(s, some (.bin bop (.var l') (.var r')))],
      .branch (.bin cop (.var s1) (.lit (.num bound))) yes no, .ret (some (.var s2))] =>
    if l' = l ∧ r' = r ∧ s1 = s ∧ s2 = s ∧ l ≠ r ∧ s ≠ l ∧ s ≠ r ∧ isThrow yes = true ∧
        isEmptyElse no = true then
      if bop = .add ∧ cop = .gt ∧ bound = 4294967295 then some .add
      else if bop = .sub ∧ cop = .lt ∧ bound = 0 then some .sub
      else if bop = .mul ∧ cop = .gt ∧ bound = 4294967295 then some .mul
      else none
    else none
  -- `if (r === 0) throw ...; return Math.floor(l / r);` (or `l % r`).
  | [l, r], [.branch (.bin .strictEq (.var r') (.lit (.num 0))) yes no, .ret (some e)] =>
    if r' = r ∧ l ≠ r ∧ isThrow yes = true ∧ isEmptyElse no = true then
      match e with
      | .floorDiv (.var l1) (.var r1) => if l1 = l ∧ r1 = r then some .div else none
      | .bin .rem (.var l1) (.var r1) => if l1 = l ∧ r1 = r then some .rem else none
      | _ => none
    else none
  | _, _ => none

/-- A checked `u64` helper on BigInts:
`const s = l op r; if (s out of range) throw ...; return s;` for `+`, `-` and `*`. -/
def helper64? (fn : Function) : Option Op :=
  match fn.params, fn.body with
  | [l, r], [.decl true [(s, some (.bin bop (.var l') (.var r')))],
      .branch (.bin cop (.var s1) (.lit (.big bound))) yes no, .ret (some (.var s2))] =>
    if l' = l ∧ r' = r ∧ s1 = s ∧ s2 = s ∧ l ≠ r ∧ s ≠ l ∧ s ≠ r ∧ isThrow yes = true ∧
        isEmptyElse no = true then
      if bop = .add ∧ cop = .gt ∧ bound = 18446744073709551615 then some .add
      else if bop = .sub ∧ cop = .lt ∧ bound = 0 then some .sub
      else if bop = .mul ∧ cop = .gt ∧ bound = 18446744073709551615 then some .mul
      else none
    else none
  | _, _ => none

/-- A checked BigInt shift. Recognise the count guard before the shift and
the exact reduction to the low 64 bits on a left shift. -/
def shift64? (fn : Function) : Option Bool :=
  match fn.params, fn.body with
  | [l, r], [.branch (.bin .le (.lit (.big 64)) (.var r')) yes no, .ret (some e)] =>
    if r' = r ∧ l ≠ r ∧ isThrow yes = true ∧ isEmptyElse no = true then
      match e with
      | .bin .rem (.bin .shl (.var a) (.var b)) (.lit (.big 18446744073709551616)) =>
        if a = l ∧ b = r then some true else none
      | .bin .shr (.var a) (.var b) => if a = l ∧ b = r then some false else none
      | _ => none
    else none
  | _, _ => none

/-- The shared cast helper also accepts a pointer-width Number. Here the
symbolic argument must be a checked `u64`. Check both moduli, the type
test and the temporary carrying the reduced value to `Number`. -/
def narrow64? (fn : Function) : Option Nat :=
  match fn.params, fn.body with
  | [v], [.branch (.bin .strictEq (.typeOf (.var a)) (.lit (.str "bigint")))
        (.block [.decl true [(r, some (.bin .rem (.var b) (.lit (.big m))))],
          .ret (some (.toNumber (.var s)))]) (some (.block [])),
      .ret (some (.bin .rem (.var c) (.lit (.num k))))] =>
    if a = v ∧ b = v ∧ c = v ∧ s = r ∧ r ≠ v ∧ k = m ∧ (m = 256 ∨ m = 4294967296)
    then some m.toNat else none
  | _, _ => none

/-- An entry guard, in the shapes the emitters print. -/
def guardTy? (fn : Function) : Option Ty :=
  match fn.params, fn.body with
  | [v], [.branch (.isInteger (.var v1))
      (.block [.branch (.bin .lt (.var v2) (.lit (.num 0))) t1 none,
               .branch (.bin .gt (.var v3) (.lit (.num 4294967295))) t2 none]) (some t3)] =>
    if v1 = v ∧ v2 = v ∧ v3 = v ∧ isThrow t1 = true ∧ isThrow t2 = true ∧ isThrow t3 = true then
      some .u32 else none
  | [v], [.branch (.or (.or (.not (.isInteger (.var v1))) (.bin .lt (.var v2) (.lit (.num 0))))
      (.bin .gt (.var v3) (.lit (.num 4294967295)))) t none] =>
    if v1 = v ∧ v2 = v ∧ v3 = v ∧ isThrow t = true then some .u32 else none
  | [v], [.branch (.bin .strictNe (.typeOf (.var v1)) (.lit (.str "boolean"))) t none] =>
    if v1 = v ∧ isThrow t = true then some .bool else none
  | [v], [.branch (.or (.not (.isBytes (.var v1)))
      (.bin .gt (.field (.var v2) "length") (.lit (.num 4294967295)))) t none] =>
    if v1 = v ∧ v2 = v ∧ isThrow t = true then some .bytes else none
  | [v], [.branch (.or (.or (.bin .strictNe (.typeOf (.var v1)) (.lit (.str "bigint")))
      (.bin .lt (.var v2) (.lit (.big 0)))) (.bin .gt (.var v3) (.lit (.big 18446744073709551615)))) t none] =>
    if v1 = v ∧ v2 = v ∧ v3 = v ∧ isThrow t = true then some .u64 else none
  -- `!Number.isInteger(v) || v < -0x80000000 || v > 0x7fffffff || Object.is(v, -0)`;
  -- the parser reads `Object.is(v, -0)` as `v !== v`.
  | [v], [.branch (.or (.or (.or (.not (.isInteger (.var v1))) (.bin .lt (.var v2) (.lit (.num (-2147483648)))))
      (.bin .gt (.var v3) (.lit (.num 2147483647)))) (.bin .strictNe (.var v4) (.var v5))) t none] =>
    if v1 = v ∧ v2 = v ∧ v3 = v ∧ v4 = v ∧ v5 = v ∧ isThrow t = true then some .i32 else none
  | _, _ => none

/-- The string check the default emitter prints:
`return typeof v === "string" && v.isWellFormed();` -/
def textGuard? (fn : Function) : Bool :=
  match fn.params, fn.body with
  | [v], [.ret (some (.and (.bin .strictEq (.typeOf (.var v1)) (.lit (.str "string")))
      (.isWellFormed (.var v2))))] => v1 = v ∧ v2 = v
  | _, _ => false

/-- The `$maps` record of the module at `path`, when its instance has one. -/
def mapsRec? (p : Program) (path : String) : Option Nat :=
  match p.lookup path with
  | some m => match m.globals.lookup "$maps" with
    | some (.ref r) => some r
    | _ => none
  | none => none

/-- `$mapOption(old)`: `return old === undefined ? null : { value: old };` -/
def mapOption? (fn : Function) : Bool :=
  match fn.params, fn.body with
  | [v], [.ret (some (.cond (.bin .strictEq (.var v1) .undef) .null (.object .record [("value", .var v2)])))] =>
    v1 = v ∧ v2 = v
  | _, _ => false

/-- `$mapInsert(map, key, value)`: `const old = map.get(key); map.set(key, value);
return opt(old);` where `opt` is `$mapOption`. -/
def mapInsert? (p : Program) (path : String) (fn : Function) : Bool :=
  match fn.params, fn.body with
  | [m, k, v], [.decl true [(o, some (.mapCall .get (.var m1) [.var k1]))],
      .eval (.mapCall .set (.var m2) [.var k2, .var v2]), .ret (some (.call g [.var o1]))] =>
    decide (m1 = m ∧ k1 = k ∧ m2 = m ∧ k2 = k ∧ v2 = v ∧ o1 = o ∧ m ≠ k ∧ m ≠ v ∧ k ≠ v ∧ o ≠ m ∧ o ≠ k ∧ o ≠ v) &&
      match resolve p (p.length + 1) path g with
      | some (_, opt) => mapOption? opt
      | none => false
  | _, _ => false

/-- The `u8` guard the emitters print for a parameter, which returns its
argument: `if (Number.isInteger(v)) { if (v < 0) throw; if (v > 255) throw }
else throw; return v;`. -/
def u8Guard? (fn : Function) : Bool :=
  match fn.params, fn.body with
  | [v], [.branch (.isInteger (.var v1))
      (.block [.branch (.bin .lt (.var v2) (.lit (.num 0))) t1 none,
               .branch (.bin .gt (.var v3) (.lit (.num 255))) t2 none]) (some t3),
      .ret (some (.var v4))] =>
    v1 = v ∧ v2 = v ∧ v3 = v ∧ v4 = v ∧ isThrow t1 = true ∧ isThrow t2 = true ∧ isThrow t3 = true
  | _, _ => false

/-- `typeof v === "bigint"`: false for every value JsCore models. -/
def bigintTest? : Expr → Option Name
  | .bin .strictEq (.typeOf (.var v)) (.lit (.str "bigint")) => some v
  | _ => none

/-- The index guard the compact emitter prints before a byte read:
`!(typeof v === "bigint" || Number.isInteger(v)) || v < 0 || v >= b`. -/
def indexGuard? : Expr → Option (Name × Int)
  | .or (.or (.not (.or t (.isInteger (.var v2)))) (.bin .lt (.var v3) (.lit (.num 0))))
      (.bin .ge (.var v4) (.lit (.num b))) =>
    match bigintTest? t with
    | some v => if v2 = v ∧ v3 = v ∧ v4 = v then some (v, b) else none
    | none => none
  | _ => none

/-- A payload enum argument's tag test, as the emitter prints it:
`q["$tag"] === "Variant"`. -/
def tagTest? : Expr → Option (Name × String)
  | .bin .strictEq (.field (.var q) "$tag") (.lit (.str name)) => some (q, name)
  | _ => none

/-! ## Symbolic state -/

inductive SVal where
  | scalar (s : SExpr) (t : Ty)
  | undef
  /-- An object created by the code itself: index into the symbolic heap. -/
  | ref (address : Nat)
  /-- The byte array passed as argument `param`. -/
  | bytes (param : Nat)
  /-- A local whose value is not tracked (one not yet assigned on entry to a
  loop). Reading it is refused. -/
  | havoc
  /-- JavaScript `null`, as the emitters print for Rust's `None`. -/
  | null
  /-- A string literal (only stored in returned objects). -/
  | str (s : String)
  /-- The object passed as argument `param`, with these field types. It is
  only read, never written. -/
  | pobj (param : Nat) (fields : List (Name × FTy))
  /-- The payload enum object passed as argument `param`: its `$tag` names one of
  these variants, and it has that variant's fields. A tag test refines it. -/
  | ppay (param : Nat) (variants : List (Name × List (Name × FTy)))
  /-- The token passed as argument `param`: a key of the `WeakMap` at `store`
  that holds a `Map`, where the `$maps` record at `rec` names that store. -/
  | ptoken (rec store param : Nat)
  /-- The `Map` that the `WeakMap` at `store` holds for the token argument `param`. -/
  | pmap (store param : Nat)
  /-- What `$parse_decimal(text, signed)` returned: the integer `text` reads
  as, or `undefined`. -/
  | parsed (signed : Bool) (text : SExpr)
  /-- The cell record passed as argument `param` (Rust's `&mut String`). -/
  | pcell (param : Nat)
  deriving DecidableEq, Repr

structure Slot where
  name : Name
  constant : Bool
  value : SVal
  deriving Repr

abbrev SEnv := List Slot
abbrev SRecord := List (Name × SVal)
structure SObject where
  kind : ObjectKind
  fields : SRecord
  deriving DecidableEq, Repr

/-- Writes to the `Map` that argument `param`'s token names in the `WeakMap`
store at address `store`: (key, value) locals, in order. -/
structure MapLog where
  store : Nat
  param : Nat
  writes : List (Nat × Nat)
  deriving DecidableEq, Repr

/-- The objects allocated since the call began, in order, and the writes to
a caller's `Map`. -/
structure SHeap where
  objs : List SObject
  log : Option MapLog
  /-- The cell argument the code wrote, and the string it now holds. -/
  cell : Option (Nat × SExpr)
  deriving DecidableEq, Repr

structure St where
  env : SEnv
  heap : SHeap
  /-- Number of checked results bound so far (the tree's locals). -/
  n : Nat
  deriving Repr

/-- What a statement can end in. -/
inductive Out where
  | next (st : St)
  | ret (value : SVal) (heap : SHeap) (n : Nat)
  | brk (label : Option Name) (st : St)
  | cont (label : Option Name) (st : St)
  deriving Repr

/-- Symbolic results: a tree of branches and checked operations whose
leaves are the possible results. -/
inductive STree (α : Type) where
  | leaf (a : α)
  | panic
  | branch (c : SExpr) (yes no : STree α)
  | bind (op : Op) (a b : SExpr) (body : STree α)
  /-- Bind a value that may be undefined (then the tree is stuck). -/
  | let_ (e : SExpr) (body : STree α)
  /-- A summarised loop, then the rest. -/
  | loop (init : List SExpr) (body : Tree) (after : STree α)
  deriving Repr

def STree.graft {α β : Type} : STree α → (α → Option (STree β)) → Option (STree β)
  | .leaf a, k => k a
  | .panic, _ => some .panic
  | .branch c y n, k => do return .branch c (← y.graft k) (← n.graft k)
  | .bind op a b t, k => do return .bind op a b (← t.graft k)
  | .let_ e t, k => do return .let_ e (← t.graft k)
  | .loop i b a, k => do return .loop i b (← a.graft k)

def lookupS (env : SEnv) (x : Name) : Option SVal := (env.find? (·.name == x)).map (·.value)

/-- Replace the value of the slot `lookupS` reads (a refinement, not an assignment). -/
def refineS : SEnv → Name → SVal → SEnv
  | [], _, _ => []
  | b :: rest, x, v => if b.name == x then { b with value := v } :: rest else b :: refineS rest x v

/-- A payload enum argument where its tag is `name`: an object of that variant's fields. -/
def tagYes (i : Nat) (vars : List (Name × List (Name × FTy))) (name : String) : SVal :=
  match vars.lookup name with
  | some fs => .pobj i fs
  | none => .ppay i []

/-- A payload enum argument where its tag is not `name`. -/
def tagNo (i : Nat) (vars : List (Name × List (Name × FTy))) (name : String) : SVal :=
  .ppay i (vars.filter (·.1 ≠ name))

/-- Assign a declared, non-`const` local. -/
def storeS : SEnv → Name → SVal → Option SEnv
  | [], _, _ => none
  | b :: rest, x, v =>
    if b.name == x then
      if b.constant then none else some ({ b with value := v } :: rest)
    else (b :: ·) <$> storeS rest x v

def setFieldS : SRecord → Name → SVal → SRecord
  | [], k, v => [(k, v)]
  | (k', v') :: rest, k, v => if k' == k then (k, v) :: rest else (k', v') :: setFieldS rest k v

/-! ## Expressions without effects -/

/-- A literal condition: its arm is the only one run (a `null` test whose
answer is known on this path). -/
def litBool : SExpr → Option Bool
  | .boolean b => some b
  -- `!r[0]` on a result whose arm is known on this path.
  | .not (.boolean b) => some (!b)
  -- `(x & k) >>> 0 >= m` with `k < m`: the count guard of a wrapping shift,
  -- whose count was masked to five bits just before.
  | .greaterEq (.toU32 (.bit .and _ (.lit k))) (.lit m) => if k < m then some false else none
  -- `r[0] === k` on a payload record whose tag is known on this path.
  | .equal (.lit x) (.lit y) => if (x : Int) ≤ u32Max ∧ (y : Int) ≤ u32Max then some (x == y) else none
  | _ => none

/-- Whether a value known to be `null` or an object is `null`. -/
def nullTest : SVal → Option Bool
  | .null => some true
  | .ref _ => some false
  | _ => none

/-- A type whose values are 32-bit integers, signed or not. -/
def _root_.JsCore.Scalar.Ty.word (t : Ty) : Prop := t = .u32 ∨ t = .i32

instance (t : Ty) : Decidable t.word := inferInstanceAs (Decidable (_ ∨ _))

/-- JavaScript `+` of operands of these types concatenates: one is a string and
the other a string, a 32-bit integer (whose decimal text is joined) or a Boolean
("true" or "false"). -/
def _root_.JsCore.Scalar.Ty.concat (a b : Ty) : Prop :=
  (a = .text ∧ (b = .text ∨ b.word ∨ b = .bool)) ∨ ((a.word ∨ a = .bool) ∧ b = .text)

instance (a b : Ty) : Decidable (a.concat b) := by unfold JsCore.Scalar.Ty.concat; exact inferInstance

/-- The shared emitter multiplies the low and high 16-bit halves separately,
then keeps the low 32 bits. Neither product can be rounded as a Number.
Read only this complete expression, with both operands repeated verbatim.
For BigInts, require the exact product and reduction modulo 2^64. -/
def wrappingMul (env : SEnv) : Expr → Option SVal
  | .bin .ushr (.bin .add
      (.bin .mul (.bin .band (.var a) (.lit (.num 65535))) (.var b))
      (.bin .shl (.bin .mul (.bin .ushr (.var x) (.lit (.num 16))) (.var y)) (.lit (.num 16))))
      (.lit (.num 0)) =>
    if a = x ∧ b = y then
      match lookupS env a, lookupS env b with
      | some (.scalar s .u32), some (.scalar t .u32) => some (.scalar (.toU32 (.sum .mul s t)) .u32)
      | _, _ => none
    else none
  | .bin .rem (.bin .mul (.var a) (.var b)) (.lit (.big 18446744073709551616)) =>
    match lookupS env a, lookupS env b with
    | some (.scalar s .u64), some (.scalar t .u64) =>
      some (.scalar (.rem (.sum .mul s t) (.big 18446744073709551616)) .u64)
    | _, _ => none
  | _ => none

/-- The string cell argument `i` holds: the last one written, else its own
(none after a write to another cell). -/
def cellNow (sh : SHeap) (i : Nat) : Option SExpr :=
  match sh.cell with
  | some (j, e) => if j = i then some e else none
  | none => some (.pfield i "value")

def pureE (env : SEnv) (sh : SHeap) : Expr → Option SVal
  | .var x => lookupS env x
  | .lit (.num n) => if 0 ≤ n ∧ n ≤ u32Max then some (.scalar (.lit n.toNat) .u32) else none
  | .lit (.big n) => if 0 ≤ n ∧ n ≤ u64Max then some (.scalar (.big n.toNat) .u64) else none
  | .bool b => some (.scalar (.boolean b) .bool)
  | .undef => some .undef
  | .null => some .null
  | .lit (.str s) => some (.str s)
  | .field o k => match pureE env sh o with
    | some (.ref a) => match sh.objs[a]? with
      | some r => r.fields.lookup k
      | none => none
    -- Other caller objects are read only while no cell has been written.
    | some (.bytes i) => if k = "length" ∧ sh.cell = none then some (.scalar (.byteLen i) .u32) else none
    | some (.pobj i fs) => if sh.cell = none then (fs.lookup k).map fun t => .scalar (.pfield i k) t.slotTy
      else none
    | some (.pcell i) => if k = "value" then (cellNow sh i).map (.scalar · .text) else none
    | _ => none
  | .toBigInt a => match pureE env sh a with
    | some (.scalar s .u32) => some (.scalar (.toBig s) .u64)
    | _ => none
  | .not a => match pureE env sh a with
    | some (.scalar s .bool) => some (.scalar (.not s) .bool)
    | _ => none
  | .bin op a b => match pureE env sh a, pureE env sh b with
    | some (.scalar sa ta), some (.scalar sb tb) =>
      match op with
      | .strictEq => if ta = tb then some (.scalar (.equal sa sb) .bool) else none
      | .strictNe => if ta = tb then some (.scalar (.different sa sb) .bool) else none
      | .lt => if (ta = .u32 ∧ tb = .u32) ∨ (ta = .u64 ∧ tb = .u64) then some (.scalar (.less sa sb) .bool) else none
      | .gt => if (ta = .u32 ∧ tb = .u32) ∨ (ta = .u64 ∧ tb = .u64) then some (.scalar (.greater sa sb) .bool) else none
      | .le => if (ta = .u32 ∧ tb = .u32) ∨ (ta = .u64 ∧ tb = .u64) then some (.scalar (.lessEq sa sb) .bool) else none
      | .ge => if (ta = .u32 ∧ tb = .u32) ∨ (ta = .u64 ∧ tb = .u64) then some (.scalar (.greaterEq sa sb) .bool) else none
      -- Only by a positive literal, so the remainder is defined.
      | .rem => match sb with
        | .lit m => if ta = .u32 ∧ tb = .u32 ∧ 0 < m then some (.scalar (.rem sa sb) .u32) else none
        | _ => none
      -- Preserve the existing symbolic reading of unsigned `(x % literal) | 0`.
      | .remI32 => match sb with
        | .lit m => if ta = .u32 ∧ tb = .u32 ∧ 0 < m then
            some (.scalar (.bit .or (.rem sa sb) (.lit 0)) .i32) else none
        | _ => none
      -- Bitwise operators on 32-bit operands give a signed 32-bit result.
      | .band => if ta.word ∧ tb.word then some (.scalar (.bit .and sa sb) .i32) else none
      | .bor => if ta.word ∧ tb.word then some (.scalar (.bit .or sa sb) .i32) else none
      | .bxor => if ta.word ∧ tb.word then some (.scalar (.bit .xor sa sb) .i32)
        else if ta = .u64 ∧ tb = .u64 then some (.scalar (.bit .xor sa sb) .u64) else none
      -- `x >>> 0` reads an integer below `2^34` back as a u32; other counts shift a word.
      | .ushr => match sb with
        | .lit 0 => if (ta.word ∨ ta = .wide) ∧ tb = .u32 then some (.scalar (.toU32 sa) .u32) else none
        | _ => if ta.word ∧ tb = .u32 then some (.scalar (.shr sa sb) .u32) else none
      | .shl => if ta.word ∧ tb = .u32 then some (.scalar (.shl sa sb) .i32) else none
      -- Exact sums and differences of 32-bit integers (wrapping arithmetic).
      | .add => if ta.word ∧ tb.word then some (.scalar (.sum .add sa sb) .wide)
        else if ta.concat tb then some (.scalar (.concat sa sb) .text) else none
      | .sub => if ta.word ∧ tb.word then some (.scalar (.sum .sub sa sb) .wide) else none
      | .mul | .mulAddZero | .shr => none
    -- `"..." + x`: a string literal joined with a string or a 32-bit integer.
    | some (.str sa), some (.scalar sb tb) =>
      if op = .add ∧ Ty.concat .text tb then some (.scalar (.concat (.str sa) sb) .text) else none
    | some (.scalar sa ta), some (.str sb) =>
      if op = .add ∧ ta.concat .text then some (.scalar (.concat sa (.str sb)) .text) else none
    -- `x === null` where `x` is known to be `null` or an object.
    | some x, some .null => match op, nullTest x with
      | .strictEq, some b => some (.scalar (.boolean b) .bool)
      | .strictNe, some b => some (.scalar (.boolean !b) .bool)
      | _, _ => none
    | _, _ => wrappingMul env (.bin op a b)
  | _ => none

def pureFields (env : SEnv) (sh : SHeap) : List (Name × Expr) → Option SRecord
  | [] => some []
  | (k, e) :: rest => do return (k, ← pureE env sh e) :: (← pureFields env sh rest)

def pureList (env : SEnv) (sh : SHeap) : List Expr → Option (List SVal)
  | [] => some []
  | e :: rest => do return (← pureE env sh e) :: (← pureList env sh rest)

def paramSlots : List Name → List SVal → SEnv
  | p :: ps, v :: vs => ⟨p, false, v⟩ :: paramSlots ps vs
  | _, _ => []

/-- The writes logged so far to the `Map` of token argument `i` in the store
at `s`: none when the code wrote to another map. -/
def logWrites (sh : SHeap) (s i : Nat) : Option (List (Nat × Nat)) :=
  match sh.log with
  | none => some []
  | some l => if l.store = s ∧ l.param = i then some l.writes else none

/-- `$maps.u32.get(t)` for a token `t`, or a local holding such a `Map`: the
store and the token's argument. -/
def mapRefOf (p : Program) (path : String) (env : SEnv) (sh : SHeap) : Expr → Option (Nat × Nat)
  | .mapCall .get (.field (.global "$maps") "u32") [tok] => match pureE env sh tok with
    | some (.ptoken r s i) => if mapsRec? p path = some r ∧ sh.cell = none then some (s, i) else none
    | _ => none
  | .var x => match lookupS env x with
    | some (.pmap s i) => if sh.cell = none then some (s, i) else none
    | _ => none
  | _ => none

/-- A value and the heap and local count after computing it. -/
abbrev VOut := SVal × SHeap × Nat

def endCall : Out → Option (STree VOut)
  | .next st => some (.leaf (.undef, st.heap, st.n))
  | .ret v sh n => some (.leaf (v, sh, n))
  | _ => none

/-- Leave a block or `switch` whose scope began with `n` locals. -/
def closeScope (n : Nat) : Out → Out
  | .next st => .next { st with env := st.env.take n }
  | .brk l st => .brk l { st with env := st.env.take n }
  | .cont l st => .cont l { st with env := st.env.take n }
  | o => o

/-- What a block labelled `l` hands on: `break l` ends it. -/
def endLabel (l : Name) : Out → Out
  | .brk (some l') st => if l' = l then .next st else .brk (some l') st
  | o => o

/-- What a `switch` hands on: an unlabelled `break` ends it. -/
def endSwitch : Out → Out
  | .brk none st => .next st
  | o => o

/-- The `case` tests of a `switch` on the `u32` value `s`, in order. `run j`
runs the statements from clause `j` on; `dflt` runs when no case matches. -/
def switchChain (run : Nat → Option (STree Out)) (s : SExpr) (dflt : Option (STree Out)) :
    Nat → List (Option Lit × List Stmt) → Option (STree Out)
  | _, [] => dflt
  | j, (some (.num n), _) :: rest =>
    if 0 ≤ n ∧ n ≤ u32Max then do
      return .branch (.equal s (.lit n.toNat)) (← run j) (← switchChain run s dflt (j + 1) rest)
    else none
  | j, (none, _) :: rest => switchChain run s dflt (j + 1) rest
  | _, (some (.str _), _) :: _ => none
  | _, (some (.big _), _) :: _ => none

/-! ## Loops -/

mutual
/-- The locals a statement may assign (a superset is fine: anything assigned
that is not listed is caught when the iteration's end state is compared). -/
def assignedIn : Stmt → List Name
  | .assign (.var x) _ _ => [x]
  | .block body => assignedList body
  | .branch _ y none => assignedIn y
  | .branch _ y (some n) => assignedIn y ++ assignedIn n
  | .loop _ _ b => assignedIn b
  | .labeled _ b => assignedIn b
  | .switch _ cs => assignedClauses cs
  | _ => []
def assignedList : List Stmt → List Name
  | [] => []
  | s :: rest => assignedIn s ++ assignedList rest
def assignedClauses : List (Option Lit × List Stmt) → List Name
  | [] => []
  | (_, ss) :: rest => assignedList ss ++ assignedClauses rest
end

/-- The state at the head of a loop: each mutable scalar local becomes a
fresh tree local (numbered from `n`), and each mutable local still
`undefined` may hold anything. A local in `pin` keeps its value: every
iteration must end with it unchanged. Returns the new locals and the initial
state. -/
def generalizeEnv (as pin : List Name) : Nat → SEnv → SEnv × List SExpr
  | _, [] => ([], [])
  | n, b :: rest =>
    if b.constant then
      let r := generalizeEnv as pin n rest
      (b :: r.1, r.2)
    else match b.value with
      | .scalar s t =>
        if as.contains b.name then
          if pin.contains b.name then
            let r := generalizeEnv as pin n rest
            (b :: r.1, r.2)
          else
            let r := generalizeEnv as pin (n + 1) rest
            ({ b with value := .scalar (.local n) t } :: r.1, s :: r.2)
        else
          -- Never assigned in the loop: it keeps its value, and is treated as constant.
          let r := generalizeEnv as pin n rest
          ({ b with constant := true } :: r.1, r.2)
      | .undef =>
        let r := generalizeEnv as pin n rest
        ({ b with value := .havoc } :: r.1, r.2)
      | _ =>
        let r := generalizeEnv as pin n rest
        (b :: r.1, r.2)

/-- A slot of the loop state: mutable, scalar at the loop head, and not pinned. -/
def isState (pin : List Name) (b : Slot) : Bool :=
  !b.constant && !pin.contains b.name && match b.value with
    | .scalar _ _ => true
    | _ => false

/-- The new loop state at the end of an iteration: the head `env` and the
locals `env'` there must agree except in state slots (same type) and
untracked ones. -/
def loopVals (pin : List Name) : SEnv → SEnv → Option (List SExpr)
  | [], [] => some []
  | a :: as, b :: bs =>
    if a.name = b.name ∧ a.constant = b.constant then
      if isState pin a then match a.value, b.value with
        | .scalar _ t, .scalar s t' => if t = t' then (s :: ·) <$> loopVals pin as bs else none
        | _, _ => none
      else if a.value = .havoc then loopVals pin as bs
      else if a.value = b.value then loopVals pin as bs
      else none
    else none
  | _, _ => none

def loopVars (n m : Nat) : List SExpr := (List.range m).map fun i => .local (n + i)

/-- How an iteration of the loop labelled `label`, with head state `head`,
ends. -/
def loopLeaf (pin : List Name) (label : Option Name) (head : St) : Out → Option Tree
  | .next st => if st.heap = head.heap then .next <$> loopVals pin head.env st.env else none
  | .cont l st =>
    if (l = none ∨ l = label) ∧ st.heap = head.heap then .next <$> loopVals pin head.env st.env else none
  | .brk l st =>
    if (l = none ∨ l = label) ∧ st.heap = head.heap then .exit <$> loopVals pin head.env st.env else none
  | .ret _ _ _ => none

/-- Turn a symbolic tree into a `Tree`, ending each path as `leaf` says. -/
def finishWith (leaf : Out → Option Tree) : STree Out → Option Tree
  | .leaf o => leaf o
  | .panic => some .panic
  | .branch c y n => do return .branch (.atom c) (← finishWith leaf y) (← finishWith leaf n)
  | .bind op a b t => do return .bind op a b (← finishWith leaf t)
  | .let_ e t => do return .let_ e (← finishWith leaf t)
  | .loop i b a => do return .loop i b (← finishWith leaf a)

def finishLoop (pin : List Name) (label : Option Name) (head : St) : STree Out → Option Tree :=
  finishWith (loopLeaf pin label head)

/-- Locals below `b` only. -/
def SExpr.below (b : Nat) : SExpr → Bool
  | .param _ => true
  | .local i => decide (i < b)
  | .lit _ => true
  | .boolean _ => true
  | .less x y | .greater x y | .lessEq x y | .greaterEq x y | .equal x y | .different x y | .plus x y
  | .rem x y | .bit _ x y | .sum _ x y | .shl x y | .shr x y | .concat x y | .parseOr _ x y =>
    SExpr.below b x && SExpr.below b y
  | .not x | .toU32 x | .toBig x | .narrowBig _ x => SExpr.below b x
  | .byteLen _ => true
  | .byteAt _ x => SExpr.below b x
  | .null | .undef | .str _ | .pfield _ _ | .tagIs _ _ | .big _ => true
  | .mapHas _ _ w x | .mapGet _ _ w x => w.all (fun (k, v) => decide (k < b) && decide (v < b)) && SExpr.below b x
  | .mapSize _ _ w => w.all fun (k, v) => decide (k < b) && decide (v < b)

def SVal.below (b : Nat) : SVal → Bool
  | .scalar s _ => SExpr.below b s
  | .parsed _ s => SExpr.below b s
  | _ => true

def MapLog.below (b : Nat) (l : MapLog) : Bool :=
  l.writes.all fun (k, v) => decide (k < b) && decide (v < b)

def SHeap.below (b : Nat) (sh : SHeap) : Bool :=
  (sh.objs.all fun o => o.fields.all fun (_, v) => SVal.below b v) && (sh.log.all (MapLog.below b)) &&
    (sh.cell.all fun (_, e) => SExpr.below b e)

/-- The first `return` a symbolic tree reaches, if any. -/
def firstRet : STree Out → Option (SVal × SHeap)
  | .leaf (.ret v sh _) => some (v, sh)
  | .leaf _ => none
  | .panic => none
  | .branch _ y n => (firstRet y).or (firstRet n)
  | .bind _ _ _ t | .let_ _ t | .loop _ _ t => firstRet t

def isTrue : Expr → Bool
  | .bool true => true
  | _ => false

/-- How an iteration of `while (true)` that is left only by `return v` ends.
The returned value must depend only on the state at the head of the
iteration (the tree locals from `n`, `m` of them), which is then the exit
state. -/
def retLeaf (pin : List Name) (label : Option Name) (head : St) (v : SVal) (sh : SHeap) (n m : Nat) :
    Out → Option Tree
  | .ret v' sh' _ => if v' = v ∧ sh' = sh then some (.exit (loopVars n m)) else none
  | .brk _ _ => none
  | o => loopLeaf pin label head o

mutual
/-- How a statement sets locals: `(x, some y)` when `x` is set to a copy of
`y` (or declared `undefined`, written `(x, some x)`), `(x, none)` otherwise. -/
def copiesIn : Stmt → List (Name × Option Name)
  | .assign (.var x) .set (.var y) => [(x, some y)]
  | .assign (.var x) _ _ => [(x, none)]
  | .decl _ bs => bs.map fun
    | (x, none) | (x, some .undef) => (x, some x)
    | (x, some (.var y)) => (x, some y)
    | (x, some _) => (x, none)
  | .block body => copiesList body
  | .branch _ y none => copiesIn y
  | .branch _ y (some n) => copiesIn y ++ copiesIn n
  | .loop _ _ b | .labeled _ b => copiesIn b
  | .switch _ cs => copiesClauses cs
  | _ => []
def copiesList : List Stmt → List (Name × Option Name)
  | [] => []
  | s :: rest => copiesIn s ++ copiesList rest
def copiesClauses : List (Option Lit × List Stmt) → List (Name × Option Name)
  | [] => []
  | (_, ss) :: rest => copiesList ss ++ copiesClauses rest
end

/-- Drop every name set from something other than itself or a kept name. -/
def keepCopies (es : List (Name × Option Name)) : Nat → List Name → List Name
  | 0, ps => ps
  | k + 1, ps =>
    let ps' := ps.filter fun x => es.all fun (x', src) => x' != x || match src with
      | some y => y == x || ps.contains y
      | none => false
    if ps'.length == ps.length then ps else keepCopies es k ps'

/-- Loop locals that are only ever set to copies of each other (often through
a join): every iteration leaves them as it found them, so they need not be
loop state. Any choice is sound: each iteration's end is checked. -/
def pinned (body : Stmt) : List Name :=
  let es := copiesIn body
  keepCopies es (es.length + 1) (es.map (·.1))

/-- A string, as a symbolic expression. -/
def textOf : Option SVal → Option SExpr
  | some (.scalar t .text) => some t
  | some (.str s) => some (.str s)
  | _ => none

/-- A string the code holds: symbolic text or a literal. -/
def isText : Option SVal → Bool
  | some (.scalar _ .text) => true
  | some (.str _) => true
  | _ => false

/-- A guard in an inlined callee that passes on what the caller handed it:
`if (!$text(q)) throw ...` on a string, and the string cell guard on a fresh
record whose `value` is a string. -/
def guardPasses (p : Program) (path : String) (st : St) : Expr → Bool
  | .not (.call g [.var q]) => match resolve p (p.length + 1) path g with
    | some (_, fn) => textGuard? fn && isText (lookupS st.env q)
    | none => false
  | .or (.or (.bin .strictEq (.var q1) .null) (.bin .strictNe (.typeOf (.var q2)) (.lit (.str "object"))))
      (.not (.call g [.field (.var q3) "value"])) =>
    match resolve p (p.length + 1) path g, lookupS st.env q1 with
    | some (_, fn), some (.ref a) => match st.heap.objs[a]? with
      | some r => textGuard? fn && q1 == q2 && q2 == q3 && r.kind == .record && isText (r.fields.lookup "value")
      | none => false
    | _, _ => false
  | _ => false

/-- `cell.value = e` for cell argument `i`. -/
def cellWrite (st : St) (i : Nat) (key : Name) (e : Expr) : Option (STree Out) := do
  let t ← textOf (pureE st.env st.heap e)
  if key = "value" ∧ (st.heap.cell.all fun (j, _) => j = i) then
    return .leaf (.next { st with heap := { st.heap with cell := some (i, t) } })
  else none

/-- `o.key = e`: a field of a fresh object, or the cell argument's `value`. -/
def fieldAssign (st : St) (o : Expr) (key : Name) (e : Expr) : Option (STree Out) :=
  match pureE st.env st.heap o with
  -- `cell.value = text`: the only write to a caller's object.
  | some (.pcell i) => cellWrite st i key e
  | _ => do
    let .ref a ← pureE st.env st.heap o | none
    let r ← st.heap.objs[a]?
    let v ← pureE st.env st.heap e
    if r.kind = .record ∨ (r.fields.lookup key).isSome = true then
      let updated := { r with fields := setFieldS r.fields key v }
      return .leaf (.next { st with heap := { st.heap with objs := st.heap.objs.set a updated } })
    else none

/-- A loop whose body `sym` reads, from state `st`, with the locals `pin` pinned. -/
def symLoop (sym : St → Option (STree Out)) (st : St) (label : Option Name) (c : Expr) (as : List Name)
    (pin : List Name) : Option (STree Out) := do
  let g := generalizeEnv as pin st.n st.env
  let head : St := ⟨g.1, st.heap, st.n + g.2.length⟩
  let .scalar cs .bool ← pureE head.env head.heap c | none
  let b ← sym head
  match firstRet b with
  | none =>
    let bt ← finishLoop pin label head b
    return .loop g.2 (.branch (.atom cs) bt (.exit (loopVars st.n g.2.length))) (.leaf (.next head))
  | some (v, sh) =>
    -- Only `while (true)`: the loop is left by `return` alone.
    if isTrue c = true ∧ v.below head.n = true ∧ SHeap.below head.n sh = true then
      let bt ← finishWith (retLeaf pin label head v sh st.n g.2.length) b
      return .loop g.2 (.branch (.atom cs) bt (.exit (loopVars st.n g.2.length))) (.leaf (.ret v sh head.n))
    else none

/-! ## Statements -/

/-- Arguments that may call functions, left to right, each read by `rhs`. -/
def symArgs (rhs : St → Expr → Option (STree VOut)) (env : SEnv) :
    SHeap → Nat → List Expr → Option (STree (List SVal × SHeap × Nat))
  | sh, n, [] => some (.leaf ([], sh, n))
  | sh, n, e :: rest => do
    let t ← rhs ⟨env, sh, n⟩ e
    t.graft fun (v, sh', n') => do
      let r ← symArgs rhs env sh' n' rest
      r.graft fun (vs, sh'', n'') => some (.leaf (v :: vs, sh'', n''))

mutual
def symCall : Nat → Program → String → SHeap → Nat → Name → List SVal → Option (STree VOut)
  | 0, _, _, _, _, _, _ => none
  | k + 1, p, path, sh, n, g, args =>
    match resolve p (p.length + 1) path g with
    | none => none
    | some (path', fn) =>
      match helper? fn, helper64? fn, shift64? fn, args with
      | some op, _, _, [.scalar a .u32, .scalar b .u32] =>
        some (.bind op a b (.leaf (.scalar (.local n) .u32, sh, n + 1)))
      | _, some op, _, [.scalar a .u64, .scalar b .u64] =>
        some (.bind op a b (.leaf (.scalar (.local n) .u64, sh, n + 1)))
      | _, _, some shl, [.scalar a .u64, .scalar b .u64] =>
        some (.branch (.lessEq (.big 64) b) .panic
          (.leaf (.scalar (if shl then .shl a b else .shr a b) .u64, sh, n)))
      | _, _, _, [.pmap s i, .scalar key .text, .scalar val .u32] =>
        if mapInsert? p path' fn = true ∧ sh.cell = none then do
          let w ← logWrites sh s i
          let log : MapLog := ⟨s, i, w ++ [(n, n + 1)]⟩
          return .let_ key (.let_ val (.branch (.mapHas s i w (.local n))
            (.let_ (.mapGet s i w (.local n))
              (.leaf (.ref sh.objs.length,
                ⟨sh.objs ++ [⟨.record, [("value", .scalar (.local (n + 2)) .u32)]⟩], some log, sh.cell⟩, n + 3)))
            (.leaf (.null, { sh with log := some log }, n + 2))))
        else none
      | _, _, _, _ =>
      -- The decimal parsing helpers: the first local only makes the tree stuck
      -- on texts too long for the helper's index arithmetic.
      match ParseHelper.parseHelper? fn, ParseHelper.parsedOrHelper? fn, args with
      | true, _, [.scalar t .text, .scalar (.boolean sg) .bool] =>
        some (.let_ (.parseOr sg t (.lit 0)) (.leaf (.parsed sg t, sh, n + 1)))
      | _, true, [.parsed sg t, .scalar f ty] =>
        if ty = (if sg then .i32 else .u32) then
          some (.let_ (.parseOr sg t f) (.leaf (.scalar (.local n) ty, sh, n + 1)))
        else none
      | _, _, _ => match guardTy? fn, narrow64? fn, args with
        | some t, _, [.scalar _ t'] => if t = t' then some (.leaf (.undef, sh, n)) else none
        | _, some m, [.scalar a .u64] => some (.leaf (.scalar (.narrowBig m a) .u32, sh, n))
        | _, _, _ =>
          if fn.params.length = args.length then do
            let body ← symList k p path' ⟨paramSlots fn.params args, sh, n⟩ fn.body
            body.graft endCall
          else none

/-- A right-hand side: a call, an object literal, or an expression without effects. -/
def symRhs : Nat → Program → String → St → Expr → Option (STree VOut)
  | 0, _, _, _, _ => none
  | k + 1, p, path, st, e =>
    match e with
    | .call g args =>
      match pureList st.env st.heap args with
      | some vs => symCall k p path st.heap st.n g vs
      | none => do
        let t ← symArgs (symRhs k p path) st.env st.heap st.n args
        t.graft fun (vs, sh, n) => symCall k p path sh n g vs
    | .object kind fields =>
      match pureFields st.env st.heap fields with
      | some r => some (.leaf (.ref st.heap.objs.length, { st.heap with objs := st.heap.objs ++ [⟨kind, r⟩] }, st.n))
      | none => do
        -- Fields that call functions (a nested record's conversion), left to right.
        let t ← symArgs (symRhs k p path) st.env st.heap st.n (fields.map (·.2))
        t.graft fun (vs, sh, n) =>
          some (.leaf (.ref sh.objs.length, { sh with objs := sh.objs ++ [⟨kind, (fields.map (·.1)).zip vs⟩] }, n))
    | .index o i => do
      let .bytes j ← pureE st.env st.heap o | none
      let .scalar s .u32 ← pureE st.env st.heap i | none
      if st.heap.cell.isSome then none
      return .let_ (.byteAt j s) (.leaf (.scalar (.local st.n) .u32, st.heap, st.n + 1))
    -- `c ? y : n` with a Boolean `c`: each arm on its own path.
    | .cond c y n => do
      let .scalar s .bool ← pureE st.env st.heap c | none
      return .branch s (← symRhs k p path st y) (← symRhs k p path st n)
    -- `$maps.u32.get(t)`: the token's `Map`.
    | .mapCall .get (.field (.global "$maps") "u32") [tok] => do
      let (s, i) ← mapRefOf p path st.env st.heap (.mapCall .get (.field (.global "$maps") "u32") [tok])
      return .leaf (.pmap s i, st.heap, st.n)
    -- `m.has(key)` for a string key.
    | .mapCall .has m [key] => do
      let (s, i) ← mapRefOf p path st.env st.heap m
      let w ← logWrites st.heap s i
      let .scalar kx .text ← pureE st.env st.heap key | none
      return .leaf (.scalar (.mapHas s i w kx) .bool, st.heap, st.n)
    -- `m.size`, bound as a `u32` (stuck past `u32::MAX`).
    | .field m "size" => match mapRefOf p path st.env st.heap m with
      | some (s, i) => do
        let w ← logWrites st.heap s i
        return .let_ (.mapSize s i w) (.leaf (.scalar (.local st.n) .u32, st.heap, st.n + 1))
      | none => do return .leaf (← pureE st.env st.heap (.field m "size"), st.heap, st.n)
    | e => do return .leaf (← pureE st.env st.heap e, st.heap, st.n)

def symDecl : Nat → Program → String → Bool → St → List (Name × Option Expr) → Option (STree Out)
  | 0, _, _, _, _, _ => none
  | _ + 1, _, _, _, st, [] => some (.leaf (.next st))
  | k + 1, p, path, c, st, (x, init) :: rest =>
    if st.env.any (·.name == x) then none else
    match init with
    | none => symDecl k p path c { st with env := st.env ++ [⟨x, c, .undef⟩] } rest
    | some e => do
      let t ← symRhs k p path st e
      t.graft fun (v, sh, n) => symDecl k p path c ⟨st.env ++ [⟨x, c, v⟩], sh, n⟩ rest

def symStmt : Nat → Program → String → St → Stmt → Option (STree Out)
  | 0, _, _, _, _ => none
  | k + 1, p, path, st, s =>
    match s with
    | .decl c bindings => symDecl k p path c st bindings
    | .assign (.var x) .set e => do
      let _ ← lookupS st.env x
      let t ← symRhs k p path st e
      t.graft fun (v, sh, n) => do return .leaf (.next ⟨← storeS st.env x v, sh, n⟩)
    | .assign (.var x) .add e => do
      let .scalar a .u32 ← lookupS st.env x | none
      let .scalar b .u32 ← pureE st.env st.heap e | none
      let env ← storeS st.env x (.scalar (.local st.n) .u32)
      return .let_ (.plus a b) (.leaf (.next ⟨env, st.heap, st.n + 1⟩))
    | .assign (.field o key) .set e => fieldAssign st o key e
    | .eval e => do
      let t ← symRhs k p path st e
      t.graft fun (_, sh, n) => some (.leaf (.next ⟨st.env, sh, n⟩))
    | .block body => do
      let t ← symList k p path st body
      t.graft fun o => some (.leaf (closeScope st.env.length o))
    | .branch c yes no =>
      match indexGuard? c, bigintTest? c with
      | some (v, b), _ => do
        let .scalar s .u32 ← lookupS st.env v | none
        if isThrow yes = true ∧ isEmptyElse no = true ∧ 0 ≤ b ∧ b ≤ u32Max then
          return .branch (.greaterEq s (.lit b.toNat)) .panic (.leaf (.next st))
        else none
      | none, some v => do
        let .scalar _ t ← lookupS st.env v | none
        if t = .u64 then none else
        match no with
        | some no => symStmt k p path st no
        | none => some (.leaf (.next st))
      | none, none => match tagTest? c with
      | some (q, name) => do
        -- A payload enum argument: the yes side has the variant's fields, the
        -- no side one variant fewer (none left: unreachable for typed arguments).
        let .ppay i vars ← lookupS st.env q | none
        if st.heap.cell.isSome then none
        let y ← symStmt k p path ⟨refineS st.env q (tagYes i vars name), st.heap, st.n⟩ yes
        let n ← match no with
          | some no => symStmt k p path ⟨refineS st.env q (tagNo i vars name), st.heap, st.n⟩ no
          | none => some (.leaf (.next ⟨refineS st.env q (tagNo i vars name), st.heap, st.n⟩))
        return .branch (.tagIs i name) y n
      | none =>
        if isThrow yes && no.isNone && guardPasses p path st c then some (.leaf (.next st)) else do
        let .scalar s .bool ← pureE st.env st.heap c | none
        match litBool s with
        | some true => symStmt k p path st yes
        | some false => match no with
          | some no => symStmt k p path st no
          | none => some (.leaf (.next st))
        | none => do
          let y ← symStmt k p path st yes
          let n ← match no with
            | some no => symStmt k p path st no
            | none => some (.leaf (.next st))
          return .branch s y n
    | .ret none => some (.leaf (.ret .undef st.heap st.n))
    | .ret (some e) => do
      let t ← symRhs k p path st e
      t.graft fun (v, sh, n) => some (.leaf (.ret v sh n))
    | .throw e => if isThrow (.throw e) = true then some .panic else none
    | .brk l => some (.leaf (.brk l st))
    | .cont l => some (.leaf (.cont l st))
    | .switch subject clauses => do
      let .scalar s .u32 ← pureE st.env st.heap subject | none
      let run := fun j => symList k p path st ((clauses.drop j).flatMap (·.2))
      let dflt := match clauses.findIdx? (·.1.isNone) with
        | some j => run j
        | none => some (.leaf (.next st))
      let t ← switchChain run s dflt 0 clauses
      t.graft fun o => some (.leaf (endSwitch (closeScope st.env.length o)))
    | .labeled l body => do
      let t ← symStmt k p path st body
      t.graft fun o => some (.leaf (endLabel l o))
    | .loop label c body =>
      -- First with the copied locals pinned, then with none. Locals the body
      -- never assigns are pinned too (not made constant), so code after the
      -- loop, such as an enclosing loop's next step, may still assign them.
      let sym := fun st' => symStmt k p path st' body
      let as := assignedIn body
      let kept := (st.env.map (·.name)).filter fun x => !as.contains x
      (symLoop sym st label c (as ++ kept) (pinned body ++ kept)).or
        (symLoop sym st label c (as ++ kept) kept)
    | _ => none

def symList : Nat → Program → String → St → List Stmt → Option (STree Out)
  | 0, _, _, _, _ => none
  | _ + 1, _, _, st, [] => some (.leaf (.next st))
  | k + 1, p, path, st, s :: rest => do
    let t ← symStmt k p path st s
    t.graft fun o => match o with
      | .next st' => symList k p path st' rest
      | o => some (.leaf o)
end

/-! ## Entry -/

/-- An object parameter `q` is checked field by field, in order:
`checkU32(q["w"]); checkBool(q["flag"]);`. A field of another type, a missing
field or a non-object makes the field's guard throw. -/
def fieldGuards (p : Program) (path : String) (q : Name) :
    List (Name × FTy) → List Stmt → Option (List Stmt)
  | [], rest => some rest
  | (k, t) :: fs, .eval (.call g [.field (.var q') k']) :: rest =>
    match resolve p (p.length + 1) path g with
    | some (_, fn) =>
      if q' = q ∧ k' = k ∧ t ≠ .u8 ∧ guardTy? fn = some t.ty then fieldGuards p path q fs rest else none
    | none => none
  | _, _ => none

/-- Every parameter is checked by its guard, in order. `seen` holds the names
already bound (the parameters, and locals the guards declared). -/
def checkGuards (p : Program) (path : String) (seen : List Name) :
    List Name → List Ty → List Stmt → Option (List Stmt)
  | [], [], rest => some rest
  | q :: qs, .obj fs :: ts, rest => do
    checkGuards p path seen qs ts (← fieldGuards p path q fs rest)
  -- A payload enum argument is checked where the body tests its tag.
  | _ :: qs, .pay _ :: ts, rest => checkGuards p path seen qs ts rest
  | q :: qs, t :: ts, .eval (.call g [.var q']) :: rest =>
    match resolve p (p.length + 1) path g with
    | some (_, fn) => if q' = q ∧ guardTy? fn = some t then checkGuards p path seen qs ts rest else none
    | none => none
  -- `const x = checkU8(q)`: the guard returns `q`, so the rest reads `const x = q`.
  | q :: qs, .u8 :: ts, .decl true [(x, some (.call g [.var q']))] :: rest =>
    match resolve p (p.length + 1) path g with
    | some (_, fn) =>
      if q' = q ∧ u8Guard? fn = true ∧ seen.contains x = false then
        (.decl true [(x, some (.var q))] :: ·) <$> checkGuards p path (x :: seen) qs ts rest
      else none
    | none => none
  -- `if (!$text(q)) throw ...`
  | q :: qs, .text :: ts, .branch (.not (.call g [.var q'])) yes none :: rest =>
    match resolve p (p.length + 1) path g with
    | some (_, fn) =>
      if q' = q ∧ textGuard? fn = true ∧ isThrow yes = true then checkGuards p path seen qs ts rest else none
    | none => none
  -- `if (q === null || typeof q !== "object" || !$text(q.value)) throw ...`
  | q :: qs, .cell :: ts,
      .branch (.or (.or (.bin .strictEq (.var q1) .null) (.bin .strictNe (.typeOf (.var q2)) (.lit (.str "object"))))
        (.not (.call g [.field (.var q3) "value"]))) yes none :: rest =>
    match resolve p (p.length + 1) path g with
    | some (_, fn) =>
      if q1 = q ∧ q2 = q ∧ q3 = q ∧ textGuard? fn = true ∧ isThrow yes = true then
        checkGuards p path seen qs ts rest
      else none
    | none => none
  -- `if (!$maps.u32.has(q)) throw ...`
  | q :: qs, .mapToken r _ :: ts,
      .branch (.not (.mapCall .has (.field (.global "$maps") "u32") [.var q'])) yes none :: rest =>
    if q' = q ∧ mapsRec? p path = some r ∧ isThrow yes = true then checkGuards p path seen qs ts rest else none
  | q :: qs, t :: ts, s :: rest =>
    if guardTy? ⟨"", [q], [s]⟩ = some t then checkGuards p path seen qs ts rest else none
  | _, _, _ => none

def initialSlots : Nat → List Name → List Ty → SEnv
  | i, q :: qs, .bytes :: ts => ⟨q, false, .bytes i⟩ :: initialSlots (i + 1) qs ts
  -- A `u8` is a number in `u32` range.
  | i, q :: qs, .u8 :: ts => ⟨q, false, .scalar (.param i) .u32⟩ :: initialSlots (i + 1) qs ts
  | i, q :: qs, .obj fs :: ts => ⟨q, false, .pobj i fs⟩ :: initialSlots (i + 1) qs ts
  | i, q :: qs, .pay vs :: ts => ⟨q, false, .ppay i vs⟩ :: initialSlots (i + 1) qs ts
  | i, q :: qs, .mapToken r s :: ts => ⟨q, false, .ptoken r s i⟩ :: initialSlots (i + 1) qs ts
  | i, q :: qs, .cell :: ts => ⟨q, false, .pcell i⟩ :: initialSlots (i + 1) qs ts
  | i, q :: qs, t :: ts => ⟨q, false, .scalar (.param i) t⟩ :: initialSlots (i + 1) qs ts
  | _, _, _ => []

def scalarFields : SRecord → Option (List (Name × SExpr))
  | [] => some []
  | (k, .scalar s _) :: rest => do return (k, s) :: (← scalarFields rest)
  | (k, .str t) :: rest => do return (k, .str t) :: (← scalarFields rest)
  | _ => none

/-- A record's fields as returned values: scalars, or records of such. The
fuel `d` bounds the fields read. -/
def objFields (sh : SHeap) : Nat → SRecord → Option RFields
  | 0, _ => none
  | _ + 1, [] => some .nil
  | d + 1, (k, .scalar s _) :: rest => do return .cons k (.val s) (← objFields sh d rest)
  -- `None` in a returned record (Core's packed `Result` slots) is `null`.
  | d + 1, (k, .null) :: rest => do return .cons k (.val .null) (← objFields sh d rest)
  | d + 1, (k, .str t) :: rest => do return .cons k (.val (.str t)) (← objFields sh d rest)
  | d + 1, (k, .ref b) :: rest => match sh.objs[b]? with
    | some ⟨.record, fs⟩ => do return .cons k (.obj (← objFields sh d fs)) (← objFields sh d rest)
    | _ => none
  | _, _ => none

/-- A finished body returns a scalar, `null` or a fresh record of scalars
(or of records). -/
def finishRet : Out → Option Tree
  | .ret (.scalar s _) _ _ => some (.ret s)
  | .ret .null _ _ => some (.ret .null)
  | .ret .undef _ _ => some (.ret .undef)
  | .ret (.ref a) sh _ => match sh.objs[a]? with
    | some ⟨.record, fs⟩ => match scalarFields fs with
      | some sf => some (.record sf)
      | none => .obj <$> objFields sh 1000 fs
    | some ⟨.dense, fs⟩ => .dense <$> scalarFields fs
    | _ => none
  | _ => none

/-- `finishRet`, and with the writes to a caller's `Map`, if any. -/
def finishMap (o : Out) : Option Tree := do
  let t ← finishRet o
  match o with
  | .ret _ sh _ => match sh.log with
    | none => some t
    | some l => some (.wrote l.store l.param l.writes t)
  | _ => none

/-- A body ending `x = ((v, n) => Array(n).fill(v))(a, b); return x;`: the
statements before, `x`, `a` and `b`. -/
def fillTail? (body : List Stmt) : Option (List Stmt × Name × Expr × Expr) :=
  match body.reverse with
  | .ret (some (.var y)) :: .assign (.var x) .set (.arrayFill a b) :: rpre =>
    if x = y then some (rpre.reverse, x, a, b) else none
  | _ => none

/-- How the statements before such a tail end: normally, with no caller `Map`
written, `x` a non-constant local, `a` a scalar and `b` a `u32`. -/
def fillLeaf (x : Name) (a b : Expr) : Out → Option Tree
  | .next st => match st.heap.log, st.heap.cell with
    | none, none => do
      let _ ← lookupS st.env x
      let _ ← storeS st.env x .havoc
      let .scalar sa _ ← pureE st.env st.heap a | none
      let .scalar sb .u32 ← pureE st.env st.heap b | none
      some (.fill sa sb)
    | _, _ => none
  | _ => none

/-- `finishMap`, and with the string a cell argument now holds, if it was written. -/
def finishLeaf (o : Out) : Option Tree := do
  let t ← finishMap o
  match o with
  | .ret _ sh _ => match sh.cell with
    | none => some t
    | some (i, e) => some (.cell i e t)
  | _ => none

def finishTree : STree Out → Option Tree := finishWith finishLeaf

/-- At most one cell argument, and then every other argument a primitive:
written cells are never read as other arguments. -/
def cellsAlone (tys : List Ty) : Bool :=
  !tys.contains .cell ||
    ((tys.filter (· = .cell)).length = 1 &&
      tys.all fun t => t = .cell ∨ t = .u32 ∨ t = .bool ∨ t = .u8 ∨ t = .i32 ∨ t = .u64 ∨ t = .text)

/-- The tree computed by the function `path` exports as `exported`, whose
parameters are guarded to `tys`. -/
def symExport (k : Nat) (p : Program) (path : String) (exported : Name) (tys : List Ty) : Option Tree := do
  let m ← p.lookup path
  let (localName, _) ← m.exports.find? (·.2 == exported)
  let fn ← m.function? localName
  if fn.params.length = tys.length ∧ distinct fn.params = true ∧ cellsAlone tys = true then
    let rest ← checkGuards p path fn.params fn.params tys fn.body
    match fillTail? rest with
    | some (pre, x, a, b) =>
      let t ← symList k p path ⟨initialSlots 0 fn.params tys, ⟨[], none, none⟩, 0⟩ pre
      finishWith (fillLeaf x a b) t
    | none =>
      let t ← symList k p path ⟨initialSlots 0 fn.params tys, ⟨[], none, none⟩, 0⟩ rest
      finishTree t
  else none

/-! ## A normal form for trees -/

def _root_.JsCore.Scalar.SExpr.canon : SExpr → SExpr
  | .greater a b => .less b.canon a.canon
  | .greaterEq a b => .lessEq b.canon a.canon
  | .less a b => .less a.canon b.canon
  | .lessEq a b => .lessEq a.canon b.canon
  -- `a === false` is `!a`: both are stuck unless `a` is a Boolean.
  | .equal a (.boolean false) => .not a.canon
  | .equal a b => .equal a.canon b.canon
  | .different a b => .different a.canon b.canon
  | .not a => .not a.canon
  | .plus a b => .plus a.canon b.canon
  | .rem a b => .rem a.canon b.canon
  | .bit op a b => .bit op a.canon b.canon
  | .toU32 a => .toU32 a.canon
  | .toBig a => .toBig a.canon
  | .narrowBig m a => .narrowBig m a.canon
  | .sum op a b => .sum op a.canon b.canon
  | .shl a b => .shl a.canon b.canon
  | .shr a b => .shr a.canon b.canon
  | .concat a b => .concat a.canon b.canon
  | .parseOr sg a b => .parseOr sg a.canon b.canon
  | .byteAt i a => .byteAt i a.canon
  | e => e

/-- Comparisons face one way, conditions are plain expressions, and a checked
operation whose result is returned at once is an `arith` leaf. `n` is the
number of locals bound above. -/
def _root_.JsCore.Scalar.Tree.canonAt : Nat → Tree → Tree
  | _, .ret e => .ret e.canon
  | _, .arith op a b => .arith op a.canon b.canon
  | n, .branch c y f => .branch (.atom c.expr.canon) (canonAt n y) (canonAt n f)
  | n, .bind op a b body =>
    match body with
    | .ret (.local i) => if i = n then .arith op a.canon b.canon else .bind op a.canon b.canon (.ret (.local i))
    | body => .bind op a.canon b.canon (canonAt (n + 1) body)
  | _, .panic => .panic
  | n, .let_ e body => .let_ e.canon (canonAt (n + 1) body)
  | _, t => t

/-- Local `k` once local `n` is read as local `i` and the locals above `n` move down one. -/
def _root_.JsCore.Scalar.SExpr.unbindIdx (n i k : Nat) : Nat :=
  if k = n then i else if n < k then k - 1 else k

/-- A map write log with local `n` unbound. -/
def _root_.JsCore.Scalar.SExpr.unbindWrites (n i : Nat) (w : List (Nat × Nat)) : List (Nat × Nat) :=
  w.map fun (k, v) => (JsCore.Scalar.SExpr.unbindIdx n i k, JsCore.Scalar.SExpr.unbindIdx n i v)

/-- `e` with local `n` read as local `i` (an earlier local holding the same value)
and the locals above `n` moved down one: local `n` is no longer bound. -/
def _root_.JsCore.Scalar.SExpr.unbind (n i : Nat) : SExpr → SExpr
  | .local k => if k = n then .local i else if n < k then .local (k - 1) else .local k
  | .mapHas s q w a => .mapHas s q (JsCore.Scalar.SExpr.unbindWrites n i w) (a.unbind n i)
  | .mapGet s q w a => .mapGet s q (JsCore.Scalar.SExpr.unbindWrites n i w) (a.unbind n i)
  | .mapSize s q w => .mapSize s q (JsCore.Scalar.SExpr.unbindWrites n i w)
  | .less a b => .less (a.unbind n i) (b.unbind n i)
  | .greater a b => .greater (a.unbind n i) (b.unbind n i)
  | .lessEq a b => .lessEq (a.unbind n i) (b.unbind n i)
  | .greaterEq a b => .greaterEq (a.unbind n i) (b.unbind n i)
  | .equal a b => .equal (a.unbind n i) (b.unbind n i)
  | .different a b => .different (a.unbind n i) (b.unbind n i)
  | .not a => .not (a.unbind n i)
  | .plus a b => .plus (a.unbind n i) (b.unbind n i)
  | .byteAt p a => .byteAt p (a.unbind n i)
  | .rem a b => .rem (a.unbind n i) (b.unbind n i)
  | .bit op a b => .bit op (a.unbind n i) (b.unbind n i)
  | .toU32 a => .toU32 (a.unbind n i)
  | .toBig a => .toBig (a.unbind n i)
  | .narrowBig m a => .narrowBig m (a.unbind n i)
  | .sum op a b => .sum op (a.unbind n i) (b.unbind n i)
  | .shl a b => .shl (a.unbind n i) (b.unbind n i)
  | .shr a b => .shr (a.unbind n i) (b.unbind n i)
  | .concat a b => .concat (a.unbind n i) (b.unbind n i)
  | .parseOr sg a b => .parseOr sg (a.unbind n i) (b.unbind n i)
  | e => e

/-- A tree with local `n` unbound (`SExpr.unbind`); none for loops and records. -/
def _root_.JsCore.Scalar.Tree.unbind (n i : Nat) : Tree → Option Tree
  | .ret e => some (.ret (e.unbind n i))
  | .arith op a b => some (.arith op (a.unbind n i) (b.unbind n i))
  | .branch c y f => match unbind n i y, unbind n i f with
    | some y', some f' => some (.branch (.atom (c.expr.unbind n i)) y' f')
    | _, _ => none
  | .bind op a b body => (unbind n i body).map (.bind op (a.unbind n i) (b.unbind n i))
  | .let_ e body => (unbind n i body).map (.let_ (e.unbind n i))
  | .panic => some .panic
  | _ => none

/-- The local bound earlier by the same checked operation, if any. -/
def _root_.JsCore.Scalar.Tree.cseFind (op : Op) (a b : SExpr) : List (Op × SExpr × SExpr × Nat) → Option Nat
  | [] => none
  | (o, x, y, i) :: rest => if o = op ∧ x = a ∧ y = b then some i else cseFind op a b rest

/-- A checked operation repeated on the same operands (the emitter calls a pure
helper twice where Aeneas binds its result once) reuses the earlier local: the
first run succeeded, so the second has the same value. `av` lists the
operations bound above, `n` the number of locals, `f` bounds the passes. -/
def _root_.JsCore.Scalar.Tree.cseAt : Nat → Nat → List (Op × SExpr × SExpr × Nat) → Tree → Tree
  | 0, _, _, t => t
  | f + 1, n, av, .bind op a b body =>
    match JsCore.Scalar.Tree.cseFind op a b av with
    | some i => match body.unbind n i with
      | some body' => cseAt f n av body'
      | none => .bind op a b (cseAt f (n + 1) ((op, a, b, n) :: av) body)
    | none => .bind op a b (cseAt f (n + 1) ((op, a, b, n) :: av) body)
  | f + 1, n, av, .branch c y no => .branch c (cseAt f n av y) (cseAt f n av no)
  | f + 1, n, av, .let_ e body => .let_ e (cseAt f (n + 1) av body)
  | _ + 1, _, _, t => t

def _root_.JsCore.Scalar.Tree.canon (t : Tree) : Tree := t.canonAt 0

/-- Repeated checked operations reuse their first local (`cseAt`). -/
def _root_.JsCore.Scalar.Tree.reuse (t : Tree) : Tree := t.cseAt 100000 0 []

end JsCore.Sym
