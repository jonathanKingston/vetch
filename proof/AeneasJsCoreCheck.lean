import AeneasJsCoreRead
import AeneasCalls
import AeneasLoop
import JsCoreScalarFuel

/-!
# A relational checker for Aeneas trees against JsCore trees

`AeneasJsCoreRead.readT` turns an Aeneas tree into the one JsCore tree that
emitted code must compute. This file instead checks an Aeneas tree against a
given JsCore tree (`chkT`), which lets one Aeneas step match more than one
JavaScript form, and adds what the scanner needs:

* records: an Aeneas local may hold a record whose fields are JavaScript
  expressions, a field read is resolved while checking, and a returned record
  is a fresh JavaScript object with the field names of the unit's record table;
* loops: an Aeneas loop is a JsCore `loop`, every `continue` a `next` and every
  `done` an `exit`. The exit preserves the state or stores its computed
  scalar result in the first slot and preserves the remaining slots. The
  checker requires the continuation to read the same value after the loop.
* calls to a function whose body is a loop, inlined with its parameters read
  as the caller's argument expressions;
* when the unit allows it (`lax`), a checked Aeneas `u32` addition may be an
  unchecked JavaScript `+`. JavaScript then gives a number above `u32` where
  Rust panics, so an integer overflow carries no claim.

`chkT_sound` is proved once for every tree. Loops are proved by fixpoint
induction (`AeneasLoop.loop_pc`), so they need no measure; JavaScript loop
fuel is existential (`Ev`): every outcome is reached for all large enough fuel.
-/
set_option Aeneas.customDoElab false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedSectionVars false

namespace AeneasJsCoreCheck
open Aeneas Aeneas.Std
open JsCore JsCore.Scalar JsCore.Sym
open AeneasJsCoreRead (Enc numOf enc_num equal_enc cmp_enc less_cases greater_cases lessEqual_cases
  greaterEqual_cases equal_cases different_cases cast_usize_val cast_u32_u8_val cast_u32_u32_val u32_val_le
  cast_u8_u32_val cast_u8_u8_val)

abbrev AValue := AeneasScalar.Value
abbrev AExpr := AeneasScalar.ScalarExpr

/-! ## What an Aeneas local is, seen from JavaScript -/

mutual
/-- A record whose fields may be records: a scalar, or a record of these. -/
inductive NRec where
  | val (s : SExpr)
  | node (id : Nat) (fields : NRecs)
inductive NRecs where
  | nil
  | cons (x : NRec) (rest : NRecs)
end
deriving instance DecidableEq for NRec, NRecs
deriving instance Repr for NRec, NRecs

/-- A scalar JavaScript expression, or a record of them. -/
inductive Ent where
  | scalar (s : SExpr)
  | record (id : Nat) (fields : List SExpr)
  /-- Rust's `None`, and `Some` of a scalar. Which one is known on this path. -/
  | none_
  | some_ (s : SExpr)
  /-- A record with a record field (nested records). -/
  | nested (r : NRec)
  /-- Rust's `Ok` and `Err` of a scalar. Which one is known on this path. -/
  | ok_ (s : SExpr)
  | err_ (s : SExpr)
  /-- An `i32` parameter: a JavaScript number from -2^31 to 2^31 - 1. Only
  `to_string` reads it so far (`signedParam?`); `readE` refuses it. -/
  | signed (s : SExpr)
  /-- A `&str` parameter: a JavaScript string of its (UTF-8 decoded) text.
  Only `format!` reads it so far (`textParam?`). -/
  | text (s : SExpr)
  deriving DecidableEq, Repr

/-- Scalar fields as nested-record leaves. -/
def leafNs : List SExpr → NRecs
  | [] => .nil
  | s :: ss => .cons (.val s) (leafNs ss)

/-- The `k`-th field of a nested record. -/
def nthN : NRecs → Nat → Option NRec
  | .nil, _ => none
  | .cons x _, 0 => some x
  | .cons _ rest, k + 1 => nthN rest k

/-- A parameter or local seen as a nested record (or a scalar leaf). -/
def entNode : Option Ent → Option NRec
  | some (.record id ss) => some (.node id (leafNs ss))
  | some (.nested r) => some r
  | _ => none

/-- A record place: a record parameter or local, or a field of one (which may
itself be a record). -/
def readNode (penv : List Ent) (env : List Ent) : AExpr → Option NRec
  | .param i => entNode penv[i]?
  | .local i => entNode env[i]?
  | .field id k e => match readNode penv env e with
    | some (.node id' fs) => if id' = id then nthN fs k else none
    | _ => none
  | _ => none

/-- The JavaScript operator of a Rust bitwise operator. -/
def wordBit : AeneasScalar.WordOp → BitOp
  | .and => .and
  | .or => .or
  | .xor => .xor

theorem toUint32_nat (n : Nat) (h : n < 4294967296) : toUint32 (n : Int) = n := by
  simp only [toUint32]; omega

theorem toUint32_ofInt32Bits (n : Nat) (h : n < 4294967296) : toUint32 (ofInt32Bits n) = n := by
  simp only [toUint32, ofInt32Bits]; split <;> omega

/-- A Rust bitwise operator on `u32` is JavaScript's on the operands, read back by `>>> 0`. -/
theorem word_js (op : AeneasScalar.WordOp) (x y : U32) :
    (match bitwise (wordBit op).bits (x.val : Int) (y.val : Int) with
      | .num n => some (Value.num (toUint32 n)) | _ => none) = some (.num (op.apply x y).val) := by
  have hx : x.val < 4294967296 := by have := x.hBounds; simpa using this
  have hy : y.val < 4294967296 := by have := y.hBounds; simpa using this
  have hb : (wordBit op).bits x.val y.val < 4294967296 := by
    cases op
    · exact Nat.and_lt_two_pow (n := 32) _ hy
    · exact Nat.or_lt_two_pow (n := 32) hx hy
    · exact Nat.xor_lt_two_pow (n := 32) hx hy
  simp only [bitwise, toUint32_nat _ hx, toUint32_nat _ hy, Nat.mod_eq_of_lt hb, toUint32_ofInt32Bits _ hb]
  cases op <;> simp [wordBit, BitOp.bits, AeneasScalar.WordOp.apply]

/-- A `u64` comparison is JavaScript's on two BigInts. -/
def longCmpJs : AeneasScalar.LongCmp → SExpr → SExpr → SExpr
  | .lt, a, b => .less a b
  | .gt, a, b => .greater a b
  | .le, a, b => .lessEq a b
  | .ge, a, b => .greaterEq a b

/-- Only the unsigned operations with a checked compact JS correspondence.
Wrapping shifts mask the count to five bits before shifting. -/
def wrapJs : AeneasScalar.WrapOp → SExpr → SExpr → Option SExpr
  | .add, a, b => some (.toU32 (.sum .add a b))
  | .sub, a, b => some (.toU32 (.sum .sub a b))
  | .shl, a, b => some (.toU32 (.shl a (.toU32 (.bit .and b (.lit 31)))))
  | .shr, a, b => some (.shr a (.toU32 (.bit .and b (.lit 31))))
  | .mul, a, b => some (.toU32 (.sum .mul a b))

theorem wrap_add_js (x y : U32) : toUint32 ((x.val : Int) + y.val) = (core.num.U32.wrapping_add x y).val := by
  rw [core.num.U32.wrapping_add_val_eq]; simp only [toUint32, UScalar.size]; simp; omega

theorem wrap_sub_js (x y : U32) : toUint32 ((x.val : Int) - y.val) = (core.num.U32.wrapping_sub x y).val := by
  have hy : y.val < 4294967296 := by have := y.hBounds; simpa using this
  rw [core.num.U32.wrapping_sub_val_eq]; simp only [toUint32, UScalar.size]; simp; omega

/-- The symbolic product represents the exact 16-bit limb expansion
proved in JsCoreSymSound. The outer unsigned conversion retains 32 bits. -/
theorem wrap_mul_js (x y : U32) :
    toUint32 ((x.val : Int) * y.val) = (core.num.U32.wrapping_mul x y).val := by
  rw [core.num.U32.wrapping_mul_val_eq, ← Int.natCast_mul]
  unfold toUint32
  rw [show (4294967296 : Int) = (↑(UScalar.size .U32) : Int) by rw [UScalar.size_def]; rfl, ← Int.natCast_emod]
  exact Int.toNat_natCast _

theorem mask_val (y : Nat) (hy : y < 4294967296) :
    toUint32 (ofInt32Bits ((toUint32 (y : Int) &&& toUint32 ((31 : Nat) : Int)) % 4294967296)) = y % 32 := by
  have hb : (y &&& 31) % 4294967296 = y % 32 := by
    have : y &&& 31 = y % 32 := by
      have := Nat.and_two_pow_sub_one_eq_mod y 5; simpa using this
    rw [this]; omega
  rw [toUint32_nat _ hy, toUint32_nat _ (by decide), hb, toUint32_ofInt32Bits _ (by omega)]

theorem wrap_shl_js (x y : U32) :
    toUint32 (ofInt32Bits ((toUint32 (x.val : Int) <<< (toUint32 (ofInt32Bits ((toUint32 (y.val : Int) &&&
      toUint32 ((31 : Nat) : Int)) % 4294967296)) % 32)) % 4294967296)) = (core.num.U32.wrapping_shl x y).val := by
  have hx : x.val < 4294967296 := by have := x.hBounds; simpa using this
  have hy : y.val < 4294967296 := by have := y.hBounds; simpa using this
  rw [mask_val _ hy, toUint32_nat _ hx, Nat.mod_mod, toUint32_ofInt32Bits _ (Nat.mod_lt _ (by decide))]
  have h1 : (core.num.U32.wrapping_shl x y).val = (x.bv.shiftLeft (y.val % 32)).toNat := rfl
  have h3 : (x.bv.shiftLeft (y.val % 32)).toNat = x.bv.toNat <<< (y.val % 32) % 2 ^ 32 := BitVec.toNat_shiftLeft
  rw [h1, h3]; rfl

theorem wrap_shr_js (x y : U32) :
    toUint32 (x.val : Int) >>> (toUint32 (ofInt32Bits ((toUint32 (y.val : Int) &&&
      toUint32 ((31 : Nat) : Int)) % 4294967296)) % 32) = (core.num.U32.wrapping_shr x y).val := by
  have hx : x.val < 4294967296 := by have := x.hBounds; simpa using this
  have hy : y.val < 4294967296 := by have := y.hBounds; simpa using this
  rw [mask_val _ hy, toUint32_nat _ hx, Nat.mod_mod]
  have h1 : (core.num.U32.wrapping_shr x y).val = (x.bv.ushiftRight (y.val % 32)).toNat := rfl
  have h3 : (x.bv.ushiftRight (y.val % 32)).toNat = x.bv.toNat >>> (y.val % 32) :=
    BitVec.toNat_ushiftRight x.bv (y.val % 32)
  rw [h1, h3]; rfl
theorem toUint32_idem (z : Int) : toUint32 ((toUint32 z : Nat) : Int) = toUint32 z := by
  unfold toUint32; omega

/-- `wrap_shl_js` in the form `evalE` leaves it. -/
theorem wrap_shl_eval (x y : U32) :
    some (Value.num (toUint32 (ofInt32Bits (toUint32 (x.val : Int) <<< (toUint32 ((toUint32 (ofInt32Bits
      ((toUint32 (y.val : Int)).land (toUint32 ((31 : Nat) : Int)) % 4294967296)) : Nat) : Int) % 32) %
        4294967296)) : Int)) = some (Value.num ((core.num.U32.wrapping_shl x y).val : Int)) := by
  rw [toUint32_idem]; exact congrArg (fun n : Nat => some (Value.num (n : Int))) (wrap_shl_js x y)

/-- `wrap_shr_js` in the form `evalE` leaves it. -/
theorem wrap_shr_eval (x y : U32) :
    some (Value.num ((toUint32 (x.val : Int) >>> (toUint32 ((toUint32 (ofInt32Bits
      ((toUint32 (y.val : Int)).land (toUint32 ((31 : Nat) : Int)) % 4294967296)) : Nat) : Int) % 32) : Nat) : Int))
      = some (Value.num ((core.num.U32.wrapping_shr x y).val : Int)) := by
  rw [toUint32_idem]; exact congrArg (fun n : Nat => some (Value.num (n : Int))) (wrap_shr_js x y)

/-- `!x` on a u32 is `(x ^ 0xffffffff) >>> 0`. -/
theorem complement_js (x : U32) :
    (match bitwise BitOp.xor.bits (x.val : Int) (4294967295 : Nat) with
      | .num n => some (Value.num (toUint32 n)) | _ => none) = some (.num (~~~x).val) := by
  have hx : x.val < 4294967296 := by have := x.hBounds; simpa using this
  have hn : (~~~x).val = x.val ^^^ 4294967295 := by
    have h1 : (~~~x).val = (~~~x.bv).toNat := rfl
    have h2 : x.val = x.bv.toNat := rfl
    rw [h1, h2, ← BitVec.xor_allOnes, BitVec.toNat_xor, BitVec.toNat_allOnes]
  have hb : Nat.xor x.val 4294967295 < 4294967296 := Nat.xor_lt_two_pow (n := 32) hx (by decide)
  simp only [bitwise, BitOp.bits, toUint32_nat _ hx, toUint32_nat _ (by decide : (4294967295 : Nat) < 4294967296),
    Nat.mod_eq_of_lt hb, toUint32_ofInt32Bits _ hb, hn]
  rfl

/-- The JavaScript value of a Rust shift on `u32` whose count is below 32:
`(a << b) >>> 0` or `a >>> b`. -/
def shiftJs : AeneasScalar.ShiftOp → SExpr → SExpr → SExpr
  | .shl, a, b => .toU32 (.shl a b)
  | .shr, a, b => .shr a b

theorem shift_fail (op : AeneasScalar.ShiftOp) (x y : U32) (hy : 32 ≤ y.val) :
    op.apply x y = .fail .integerOverflow := by
  have : ¬ y.val < 32 := by omega
  cases op
  · show UScalar.shiftLeft_UScalar x y = _
    simp [UScalar.shiftLeft_UScalar, UScalar.shiftLeft, this]
  · show UScalar.shiftRight_UScalar x y = _
    simp [UScalar.shiftRight_UScalar, UScalar.shiftRight, this]

/-- A Rust shift by fewer than 32 bits is JavaScript's on the operands. -/
theorem shift_js (op : AeneasScalar.ShiftOp) (x y : U32) (hy : y.val < 32) {ctx : Ctx} {JL : List Value}
    {sa sb : SExpr} (ha : evalE ctx JL sa = some (.num x.val)) (hb : evalE ctx JL sb = some (.num y.val)) :
    ∃ z : U32, op.apply x y = .ok z ∧ evalE ctx JL (shiftJs op sa sb) = some (.num z.val) := by
  have hx : x.val < 4294967296 := by have := x.hBounds; simpa using this
  have hy' : y.val < 4294967296 := by omega
  cases op
  · refine ⟨⟨x.bv.shiftLeft y.val⟩, ?_, ?_⟩
    · show UScalar.shiftLeft_UScalar x y = _
      simp [UScalar.shiftLeft_UScalar, UScalar.shiftLeft, hy]
    · have hm := Nat.mod_lt (x.val <<< y.val) (by decide : 4294967296 > 0)
      simp only [shiftJs, evalE, ha, hb, toUint32_nat _ hx, toUint32_nat _ hy', Nat.mod_eq_of_lt hy,
        toUint32_ofInt32Bits _ hm]
      have h1 : (UScalar.mk (ty := .U32) (x.bv.shiftLeft y.val)).val = (x.bv.shiftLeft y.val).toNat := rfl
      have h2 : x.val = x.bv.toNat := rfl
      have h3 : (x.bv.shiftLeft y.val).toNat = x.bv.toNat <<< y.val % 2 ^ 32 := BitVec.toNat_shiftLeft
      rw [h1, h2, h3]
      rfl
  · refine ⟨⟨x.bv.ushiftRight y.val⟩, ?_, ?_⟩
    · show UScalar.shiftRight_UScalar x y = _
      simp [UScalar.shiftRight_UScalar, UScalar.shiftRight, hy]
    · simp only [shiftJs, evalE, ha, hb, toUint32_nat _ hx, toUint32_nat _ hy', Nat.mod_eq_of_lt hy]
      have h1 : (UScalar.mk (ty := .U32) (x.bv.ushiftRight y.val)).val = (x.bv.ushiftRight y.val).toNat := rfl
      have h2 : x.val = x.bv.toNat := rfl
      have h3 : (x.bv.ushiftRight y.val).toNat = x.bv.toNat >>> y.val :=
        BitVec.toNat_ushiftRight x.bv y.val
      rw [h1, h2, h3]

/-- BigInt keeps all shifted bits. The checked left helper then keeps the low 64. -/
def shift64Js : AeneasScalar.ShiftOp → SExpr → SExpr → SExpr
  | .shl, a, b => .shl a b
  | .shr, a, b => .shr a b

theorem shift64_fail (op : AeneasScalar.ShiftOp) (x y : U64) (hy : 64 ≤ y.val) :
    (AeneasScalar.LongOp.shift op).apply x y = .fail .integerOverflow := by
  have : ¬ y.val < 64 := by omega
  cases op
  · show UScalar.shiftLeft_UScalar x y = _
    simp [UScalar.shiftLeft_UScalar, UScalar.shiftLeft, this]
  · show UScalar.shiftRight_UScalar x y = _
    simp [UScalar.shiftRight_UScalar, UScalar.shiftRight, this]

theorem shift64_js (op : AeneasScalar.ShiftOp) (x y : U64) (hy : y.val < 64)
    {ctx : Ctx} {JL : List Value} {sa sb : SExpr}
    (ha : evalE ctx JL sa = some (.big x.val)) (hb : evalE ctx JL sb = some (.big y.val)) :
    ∃ z : U64, (AeneasScalar.LongOp.shift op).apply x y = .ok z ∧
      evalE ctx JL (shift64Js op sa sb) = some (.big z.val) := by
  have hcond : 0 ≤ (x.val : Int) ∧ 0 ≤ (y.val : Int) ∧ (y.val : Int) < 64 := by omega
  cases op
  · refine ⟨⟨x.bv.shiftLeft y.val⟩, ?_, ?_⟩
    · show UScalar.shiftLeft_UScalar x y = _
      simp [UScalar.shiftLeft_UScalar, UScalar.shiftLeft, hy]
    · simp only [shift64Js, evalE, ha, hb, ite_eq_left hcond, Int.toNat_natCast]
      have h1 : (UScalar.mk (ty := .U64) (x.bv.shiftLeft y.val)).val = (x.bv.shiftLeft y.val).toNat := rfl
      have h2 : x.val = x.bv.toNat := rfl
      have h3 : (x.bv.shiftLeft y.val).toNat = x.bv.toNat <<< y.val % 2 ^ 64 := BitVec.toNat_shiftLeft
      rw [h1, h2, h3]
      rfl
  · refine ⟨⟨x.bv.ushiftRight y.val⟩, ?_, ?_⟩
    · show UScalar.shiftRight_UScalar x y = _
      simp [UScalar.shiftRight_UScalar, UScalar.shiftRight, hy]
    · simp only [shift64Js, evalE, ha, hb, ite_eq_left hcond, Int.toNat_natCast]
      have h1 : (UScalar.mk (ty := .U64) (x.bv.ushiftRight y.val)).val = (x.bv.ushiftRight y.val).toNat := rfl
      have h2 : x.val = x.bv.toNat := rfl
      have h3 : (x.bv.ushiftRight y.val).toNat = x.bv.toNat >>> y.val :=
        BitVec.toNat_ushiftRight x.bv y.val
      rw [h1, h2, h3]

/-- Read an Aeneas expression. Parameter `i` is `penv[i]`, local `i` is `env[i]`. -/
def readE (penv : List Ent) (env : List Ent) : AExpr → Option SExpr
  | .param i => match penv[i]? with
    | some (.scalar s) => some s
    | _ => none
  | .local i => match env[i]? with
    | some (.scalar s) => some s
    | _ => none
  | .literal v => some (.lit v.val)
  | .byteLiteral v => some (.lit v.val)
  | .enumLiteral _ tag => some (.lit tag.val)
  | .boolean b => some (.boolean b)
  | .unit => some .undef
  | .less a b => return .less (← readE penv env a) (← readE penv env b)
  | .greater a b => return .greater (← readE penv env a) (← readE penv env b)
  | .lessEqual a b => return .lessEq (← readE penv env a) (← readE penv env b)
  | .greaterEqual a b => return .greaterEq (← readE penv env a) (← readE penv env b)
  | .equal a b => return .equal (← readE penv env a) (← readE penv env b)
  | .different a b => return .different (← readE penv env a) (← readE penv env b)
  | .not a => return .not (← readE penv env a)
  | .cast .usize a => readE penv env a
  | .cast .u32 a => readE penv env a
  | .cast .u8 a => return .rem (← readE penv env a) (.lit 256)
  | .cast .u64 a => return .toBig (← readE penv env a)
  | .narrowLong .u8 a => return .narrowBig 256 (← readE penv env a)
  | .narrowLong .u32 a => return .narrowBig 4294967296 (← readE penv env a)
  -- A field-less enum is its discriminant, so `e as u32` reads as `e`.
  | .enumTag _ a => readE penv env a
  | .byteSliceLength (.param i) => match penv[i]? with
    | some (.scalar (.param j)) => some (.byteLen j)
    | _ => none
  | .field id k e => match readNode penv env (.field id k e) with
    | some (.val s) => some s
    | _ => none
  -- `(a op b) >>> 0`: JavaScript's signed bitwise result read back as a u32.
  | .word op a b => return .toU32 (.bit (wordBit op) (← readE penv env a) (← readE penv env b))
  -- Only wrapping operations with a checked encoding can be read.
  | .wrap op a b => do wrapJs op (← readE penv env a) (← readE penv env b)
  -- `!a` is `(a ^ 0xffffffff) >>> 0`.
  | .complement a => return .toU32 (.bit .xor (← readE penv env a) (.lit 4294967295))
  | .longLiteral v => some (.big v.val)
  | .longCmp op a b => return longCmpJs op (← readE penv env a) (← readE penv env b)
  | _ => none

def readEs (penv : List Ent) (env : List Ent) (es : List AExpr) : Option (List SExpr) :=
  es.mapM (readE penv env)

mutual
/-- Read a record literal whose fields may be record literals or record locals. -/
def readN (penv : List Ent) (env : List Ent) : AExpr → Option NRec
  | .record id es => return .node id (← readNs penv env es)
  | e => (readNode penv env e).or ((readE penv env e).map .val)
def readNs (penv : List Ent) (env : List Ent) : List AExpr → Option NRecs
  | [] => some .nil
  | e :: es => return .cons (← readN penv env e) (← readNs penv env es)
end

/-- A nested-record reading as a value. -/
def nEnt : NRec → Ent
  | .val s => .scalar s
  | r => .nested r

/-- Read a value: a record literal, a parameter or local (scalar or record), a
record field, or a scalar. -/
def readR (penv : List Ent) (env : List Ent) (e : AExpr) : Option Ent :=
  match e with
  | .record id es => match readEs penv env es with
    | some ss => some (.record id ss)
    | none => (readN penv env e).map .nested
  | .local i => env[i]?
  | .param i => penv[i]?
  | .field id k b => (readNode penv env (.field id k b)).map nEnt
  | .none _ => some .none_
  | .some a => return .some_ (← readE penv env a)
  | .resultOk _ a => return .ok_ (← readE penv env a)
  | .resultErr _ a => return .err_ (← readE penv env a)
  | _ => (readE penv env e).map Ent.scalar

/-- A JavaScript expression and an Aeneas value it stands for. -/
def Den (ctx : Ctx) (JL : List Value) (s : SExpr) (v : AValue) : Prop :=
  ∃ w, evalE ctx JL s = some w ∧ Enc ctx v w

mutual
def NRel (ctx : Ctx) (JL : List Value) : NRec → AValue → Prop
  | .val s, v => Den ctx JL s v
  | .node id fs, v => ∃ vs, v = .record id vs ∧ NsRel ctx JL fs vs
def NsRel (ctx : Ctx) (JL : List Value) : NRecs → List AValue → Prop
  | .nil, vs => vs = []
  | .cons x rest, vs => ∃ v vs', vs = v :: vs' ∧ NRel ctx JL x v ∧ NsRel ctx JL rest vs'
end

def EntRel (ctx : Ctx) (JL : List Value) : Ent → AValue → Prop
  | .scalar s, v => Den ctx JL s v
  | .record id fs, v => ∃ vs, v = .record id vs ∧ List.Forall₂ (Den ctx JL) fs vs
  | .none_, v => v = .optNone
  | .some_ s, v => ∃ x, v = .optSome x ∧ Den ctx JL s x
  | .nested r, v => NRel ctx JL r v
  | .ok_ s, v => ∃ x, v = .resOk x ∧ Den ctx JL s x
  | .err_ s, v => ∃ x, v = .resErr x ∧ Den ctx JL s x
  | .signed s, v => ∃ x : I32, v = .signed x ∧ evalE ctx JL s = some (.num x.val)
  -- Below ECMAScript's longest string (2^53 - 1 code units).
  | .text s, v => ∃ view, v = .str view ∧ (utf16 ((AeneasBorrowedText.decode view).getD "")).length < 9007199254740992 ∧
      evalE ctx JL s = some (.str ((AeneasBorrowedText.decode view).getD ""))

def ParamsRel (ctx : Ctx) (JL : List Value) (penv : List Ent) (P : List AValue) : Prop :=
  ∀ (i : Nat) v e, P[i]? = some v → penv[i]? = some e → EntRel ctx JL e v

/-- Read call arguments as values (scalars or records). -/
def readRs (penv : List Ent) (env : List Ent) (es : List AExpr) : Option (List Ent) :=
  es.mapM (readR penv env)

def LocalsRel (ctx : Ctx) (JL : List Value) (env : List Ent) (L : List AValue) : Prop :=
  env.length = L.length ∧ ∀ (i : Nat) v e, L[i]? = some v → env[i]? = some e → EntRel ctx JL e v

section
variable (ctx : Ctx) (P : List AValue) (JL : List Value) (penv : List Ent) (env : List Ent) (L : List AValue)

theorem leafNs_rel (ss : List SExpr) (vs : List AValue) (h : List.Forall₂ (Den ctx JL) ss vs) :
    NsRel ctx JL (leafNs ss) vs := by
  induction h with
  | nil => rfl
  | cons hd _ ih => exact ⟨_, _, rfl, hd, ih⟩

theorem nthN_rel : ∀ (fs : NRecs) (vs : List AValue) (k : Nat) (r : NRec) (v : AValue),
    NsRel ctx JL fs vs → nthN fs k = some r → vs[k]? = some v → NRel ctx JL r v
  | .nil, _, _, _, _, _, h, _ => by simp [nthN] at h
  | .cons x rest, vs, 0, r, v, ⟨v0, vs', hvs, hx, _⟩, h, hv => by
    subst hvs; simp only [nthN, Option.some.injEq] at h; simp at hv; subst h hv; exact hx
  | .cons x rest, vs, k + 1, r, v, ⟨v0, vs', hvs, _, hr⟩, h, hv => by
    subst hvs; simp only [nthN] at h; simp at hv; exact nthN_rel rest vs' k r v hr h hv

theorem entNode_sound {e : Ent} {v : AValue} (h : EntRel ctx JL e v) {r : NRec}
    (hr : entNode (some e) = some r) : NRel ctx JL r v := by
  cases e <;> simp [entNode] at hr
  · obtain ⟨vs, rfl, hf⟩ := h; subst hr; exact ⟨vs, rfl, leafNs_rel ctx JL _ vs hf⟩
  · subst hr; exact h

theorem readNode_sound (hP : ParamsRel ctx JL penv P) (hL : LocalsRel ctx JL env L) :
    ∀ (e : AExpr) (r : NRec), readNode penv env e = some r → ∀ v,
      AeneasScalar.evalExpr P L e = some v → NRel ctx JL r v
  | .param i, r, hr, v, hv => by
    simp only [readNode] at hr
    simp only [AeneasScalar.evalExpr] at hv
    cases hpi : penv[i]? with
    | none => simp [hpi, entNode] at hr
    | some e => rw [hpi] at hr; exact entNode_sound ctx JL (hP i v e hv hpi) hr
  | .local i, r, hr, v, hv => by
    simp only [readNode] at hr
    simp only [AeneasScalar.evalExpr] at hv
    cases hei : env[i]? with
    | none => simp [hei, entNode] at hr
    | some e => rw [hei] at hr; exact entNode_sound ctx JL (hL.2 i v e hv hei) hr
  | .field id k x, r, hr, v, hv => by
    simp only [readNode] at hr
    cases hx : readNode penv env x with
    | none => simp [hx] at hr
    | some rx =>
      cases rx with
      | val s => simp [hx] at hr
      | node id' fs =>
        simp only [hx] at hr
        by_cases hid : id' = id
        · subst hid
          simp only [↓reduceIte] at hr
          simp only [AeneasScalar.evalExpr] at hv
          cases hvx : AeneasScalar.evalExpr P L x with
          | none => simp [hvx] at hv
          | some vx =>
            obtain ⟨vs, rfl, hfs⟩ := readNode_sound hP hL x _ hx vx hvx
            simp [hvx] at hv
            exact nthN_rel ctx JL fs vs k r v hfs hr hv
        · simp [hid] at hr
  | .unit, _, hr, _, _ | .literal .., _, hr, _, _ | .boolean .., _, hr, _, _
  | .equal .., _, hr, _, _ | .different .., _, hr, _, _ | .less .., _, hr, _, _
  | .greater .., _, hr, _, _ | .not .., _, hr, _, _ | .record .., _, hr, _, _
  | .narrowLong .., _, hr, _, _
  | .byteLiteral .., _, hr, _, _ | .cast .., _, hr, _, _ | .lessEqual .., _, hr, _, _
  | .greaterEqual .., _, hr, _, _ | .byteSliceLength .., _, hr, _, _ | .vectorEmpty .., _, hr, _, _
  | .enumLiteral .., _, hr, _, _ | .optionalU32None .., _, hr, _, _ | .optionalU32Some .., _, hr, _, _
  | .vectorLength .., _, hr, _, _ | .enumResultOk .., _, hr, _, _ | .enumResultErr .., _, hr, _, _
  | .strLiteral .., _, hr, _, _ | .optionalRecordNone .., _, hr, _, _ | .optionalRecordSome .., _, hr, _, _
  | .enumTag .., _, hr, _, _ | .none .., _, hr, _, _ | .some .., _, hr, _, _
  | .signedLiteral .., _, hr, _, _
  | .word .., _, hr, _, _ | .wrap .., _, hr, _, _ | .complement .., _, hr, _, _
  | .resultOk .., _, hr, _, _ | .resultErr .., _, hr, _, _ => by simp [readNode] at hr

theorem readE_sound (hP : ParamsRel ctx JL penv P) (hL : LocalsRel ctx JL env L) :
    ∀ (e : AExpr) (s : SExpr), readE penv env e = some s → ∀ v,
      AeneasScalar.evalExpr P L e = some v → Den ctx JL s v
  | .param i, s, hs, v, hv => by
    simp only [readE] at hs
    simp only [AeneasScalar.evalExpr] at hv
    cases hpi : penv[i]? with
    | none => simp [hpi] at hs
    | some e =>
      cases e <;> simp [hpi] at hs
      subst hs
      exact hP i v _ hv hpi
  | .local i, s, hs, v, hv => by
    simp only [readE] at hs
    simp only [AeneasScalar.evalExpr] at hv
    cases he : env[i]? with
    | none => simp [he] at hs
    | some e =>
      cases e <;> simp [he] at hs
      subst hs
      exact hL.2 i v _ hv he
  | .literal n, s, hs, v, hv => by
    simp only [readE, Option.some.injEq] at hs; subst hs
    simp only [AeneasScalar.evalExpr, Option.some.injEq] at hv; subst hv
    have : ((n.val : Nat) : Int) ≤ u32Max := by have := n.isLt; unfold u32Max; omega
    exact ⟨.num (n.val : Nat), by simp [evalE, this], by simp [Enc]⟩
  | .byteLiteral n, s, hs, v, hv => by
    simp only [readE, Option.some.injEq] at hs; subst hs
    simp only [AeneasScalar.evalExpr, Option.some.injEq] at hv; subst hv
    have : ((n.val : Nat) : Int) ≤ u32Max := by have := n.isLt; unfold u32Max; omega
    exact ⟨.num (n.val : Nat), by simp [evalE, this], by simp [Enc]⟩
  | .boolean b, s, hs, v, hv => by
    simp only [readE, Option.some.injEq] at hs; subst hs
    simp only [AeneasScalar.evalExpr, Option.some.injEq] at hv; subst hv
    exact ⟨_, by simp [evalE], rfl⟩
  | .longLiteral n, s, hs, v, hv => by
    simp only [readE, Option.some.injEq] at hs; subst hs
    simp only [AeneasScalar.evalExpr, Option.some.injEq] at hv; subst hv
    exact ⟨.big (n.val : Nat), by simp [evalE], by simp [Enc]⟩
  | .longCmp op a b, s, hs, v, hv => by
    cases ha : readE penv env a <;> cases hb : readE penv env b <;> simp [readE, ha, hb] at hs
    subst hs; rename_i sa sb
    simp only [AeneasScalar.evalExpr] at hv
    cases hva : AeneasScalar.evalExpr P L a with
    | none => simp [hva] at hv
    | some va =>
    cases hvb : AeneasScalar.evalExpr P L b with
    | none => cases va <;> simp [hva, hvb] at hv
    | some vb =>
    obtain ⟨wa, ewa, ea⟩ := readE_sound hP hL a sa ha va hva
    obtain ⟨wb, ewb, eb⟩ := readE_sound hP hL b sb hb vb hvb
    cases va <;> cases vb <;> simp [hva, hvb] at hv
    rename_i x y
    subst hv
    simp only [Enc] at ea eb; subst ea eb
    cases op
    · exact ⟨.bool (decide ((x.val : Int) < y.val)), by simp [longCmpJs, evalE, ewa, ewb, compareNum], by
        simp [Enc, AeneasScalar.LongCmp.apply, UScalar.lt_equiv]⟩
    · exact ⟨.bool (decide ((x.val : Int) > y.val)), by simp [longCmpJs, evalE, ewa, ewb, compareNum], by
        simp [Enc, AeneasScalar.LongCmp.apply, UScalar.lt_equiv, GT.gt]⟩
    · exact ⟨.bool (decide ((x.val : Int) ≤ y.val)), by simp [longCmpJs, evalE, ewa, ewb, compareNum], by
        simp [Enc, AeneasScalar.LongCmp.apply, UScalar.le_equiv]⟩
    · exact ⟨.bool (decide ((x.val : Int) ≥ y.val)), by simp [longCmpJs, evalE, ewa, ewb, compareNum], by
        simp [Enc, AeneasScalar.LongCmp.apply, UScalar.le_equiv, GE.ge]⟩
  | .word op a b, s, hs, v, hv => by
    cases ha : readE penv env a <;> cases hb : readE penv env b <;> simp [readE, ha, hb] at hs
    subst hs; rename_i sa sb
    simp only [AeneasScalar.evalExpr] at hv
    cases hva : AeneasScalar.evalExpr P L a with
    | none => simp [hva] at hv
    | some va =>
    cases hvb : AeneasScalar.evalExpr P L b with
    | none => cases va <;> simp [hva, hvb] at hv
    | some vb =>
    obtain ⟨wa, ewa, ea⟩ := readE_sound hP hL a sa ha va hva
    obtain ⟨wb, ewb, eb⟩ := readE_sound hP hL b sb hb vb hvb
    cases va <;> try exact False.elim ea
    all_goals cases vb <;> simp [hva, hvb] at hv
    subst hv
    simp only [Enc] at ea eb; subst ea eb
    exact ⟨_, by simp only [evalE, ewa, ewb]; exact word_js op _ _, rfl⟩
  | .wrap op a b, s, hs, v, hv => by
    cases op <;> cases ha : readE penv env a <;> cases hb : readE penv env b <;>
      simp [readE, wrapJs, ha, hb] at hs
    all_goals
      subst hs; rename_i sa sb
      simp only [AeneasScalar.evalExpr] at hv
      cases hva : AeneasScalar.evalExpr P L a with
      | none => simp [AeneasScalar.evalWrapping, hva] at hv
      | some va =>
      cases hvb : AeneasScalar.evalExpr P L b with
      | none => cases va <;> simp [AeneasScalar.evalWrapping, hva, hvb] at hv
      | some vb =>
      obtain ⟨wa, ewa, ea⟩ := readE_sound hP hL a sa ha va hva
      obtain ⟨wb, ewb, eb⟩ := readE_sound hP hL b sb hb vb hvb
      cases va <;> try exact False.elim ea
      all_goals cases vb <;> simp [AeneasScalar.evalWrapping, hva, hvb] at hv
      subst hv
      simp only [Enc] at ea eb; subst ea eb
      refine ⟨_, ?_, rfl⟩
      have h31 : ((31 : Nat) : Int) ≤ u32Max := by unfold u32Max; decide
      simp only [evalE, ewa, ewb, wrap_add_js, wrap_sub_js, wrap_mul_js, h31, ↓reduceIte, bitwise, BitOp.bits] <;>
        first | exact wrap_shl_eval _ _ | exact wrap_shr_eval _ _
  | .complement a, s, hs, v, hv => by
    cases ha : readE penv env a <;> simp [readE, ha] at hs
    subst hs; rename_i sa
    simp only [AeneasScalar.evalExpr] at hv
    cases hva : AeneasScalar.evalExpr P L a with
    | none => simp [hva] at hv
    | some va =>
    obtain ⟨wa, ewa, ea⟩ := readE_sound hP hL a sa ha va hva
    cases va <;> simp [hva] at hv
    all_goals try exact False.elim ea
    subst hv
    simp only [Enc] at ea; subst ea
    refine ⟨_, ?_, rfl⟩
    have hl : evalE ctx JL (.lit 4294967295) = some (.num ((4294967295 : Nat) : Int)) := by
      simp [evalE, u32Max]
    simp only [evalE, ewa, hl]; exact complement_js _
  | .not a, s, hs, v, hv => by
    cases ha : readE penv env a <;> simp [readE, ha] at hs
    subst hs
    rename_i sa
    simp only [AeneasScalar.evalExpr] at hv
    cases hva : AeneasScalar.evalExpr P L a with
    | none => simp [hva] at hv
    | some va =>
      obtain ⟨wa, ewa, enc⟩ := readE_sound hP hL a sa ha va hva
      cases va <;> simp [hva] at hv
      subst hv
      simp [Enc] at enc; subst enc
      exact ⟨_, by simp [evalE, ewa], rfl⟩
  | .less a b, s, hs, v, hv => by
    cases ha : readE penv env a <;> cases hb : readE penv env b <;> simp [readE, ha, hb] at hs
    subst hs; rename_i sa sb
    obtain ⟨va, vb, n, m, hva, hvb, hn, hm, rfl⟩ := less_cases
      (AeneasJsCoreRead.excludes_signed (readE_sound hP hL a sa ha)) hv
    obtain ⟨wa, ewa, ea⟩ := readE_sound hP hL a sa ha va hva
    obtain ⟨wb, ewb, eb⟩ := readE_sound hP hL b sb hb vb hvb
    refine ⟨_, ?_, rfl⟩
    rw [evalE.eq_5, ewa, ewb, cmp_enc _ ea eb hn hm]; simp
  | .greater a b, s, hs, v, hv => by
    cases ha : readE penv env a <;> cases hb : readE penv env b <;> simp [readE, ha, hb] at hs
    subst hs; rename_i sa sb
    obtain ⟨va, vb, n, m, hva, hvb, hn, hm, rfl⟩ := greater_cases hv
    obtain ⟨wa, ewa, ea⟩ := readE_sound hP hL a sa ha va hva
    obtain ⟨wb, ewb, eb⟩ := readE_sound hP hL b sb hb vb hvb
    refine ⟨_, ?_, rfl⟩
    rw [evalE.eq_6, ewa, ewb, cmp_enc _ ea eb hn hm]; simp
  | .lessEqual a b, s, hs, v, hv => by
    cases ha : readE penv env a <;> cases hb : readE penv env b <;> simp [readE, ha, hb] at hs
    subst hs; rename_i sa sb
    obtain ⟨va, vb, n, m, hva, hvb, hn, hm, rfl⟩ := lessEqual_cases
      (AeneasJsCoreRead.excludes_signed (readE_sound hP hL a sa ha)) hv
    obtain ⟨wa, ewa, ea⟩ := readE_sound hP hL a sa ha va hva
    obtain ⟨wb, ewb, eb⟩ := readE_sound hP hL b sb hb vb hvb
    refine ⟨_, ?_, rfl⟩
    rw [evalE.eq_7, ewa, ewb, cmp_enc _ ea eb hn hm]; simp
  | .greaterEqual a b, s, hs, v, hv => by
    cases ha : readE penv env a <;> cases hb : readE penv env b <;> simp [readE, ha, hb] at hs
    subst hs; rename_i sa sb
    obtain ⟨va, vb, n, m, hva, hvb, hn, hm, rfl⟩ := greaterEqual_cases hv
    obtain ⟨wa, ewa, ea⟩ := readE_sound hP hL a sa ha va hva
    obtain ⟨wb, ewb, eb⟩ := readE_sound hP hL b sb hb vb hvb
    refine ⟨_, ?_, rfl⟩
    rw [evalE.eq_8, ewa, ewb, cmp_enc _ ea eb hn hm]; simp
  | .equal a b, s, hs, v, hv => by
    cases ha : readE penv env a <;> cases hb : readE penv env b <;> simp [readE, ha, hb] at hs
    subst hs; rename_i sa sb
    obtain ⟨va, vb, q, hva, hvb, hq, rfl⟩ := equal_cases hv
    obtain ⟨wa, ewa, ea⟩ := readE_sound hP hL a sa ha va hva
    obtain ⟨wb, ewb, eb⟩ := readE_sound hP hL b sb hb vb hvb
    refine ⟨_, ?_, rfl⟩
    rw [evalE.eq_9, ewa, ewb, equal_enc ea eb hq true]; simp
  | .different a b, s, hs, v, hv => by
    cases ha : readE penv env a <;> cases hb : readE penv env b <;> simp [readE, ha, hb] at hs
    subst hs; rename_i sa sb
    obtain ⟨va, vb, q, hva, hvb, hq, rfl⟩ := different_cases hv
    obtain ⟨wa, ewa, ea⟩ := readE_sound hP hL a sa ha va hva
    obtain ⟨wb, ewb, eb⟩ := readE_sound hP hL b sb hb vb hvb
    refine ⟨_, ?_, rfl⟩
    rw [evalE.eq_10, ewa, ewb, equal_enc ea eb hq false]; simp
  | .cast t a, s, hs, v, hv => by
    cases t <;> try (simp [readE] at hs; done)
    case u8 =>
      simp only [readE, Bind.bind, Option.bind] at hs
      cases hsa : readE penv env a with
      | none => simp [hsa] at hs
      | some sa =>
      simp only [hsa, Pure.pure, Option.some.injEq] at hs; subst hs
      simp only [AeneasScalar.evalExpr, Bind.bind, Option.bind] at hv
      cases hva : AeneasScalar.evalExpr P L a with
      | none => simp [hva] at hv
      | some va =>
        obtain ⟨wa, ewa, ea⟩ := readE_sound hP hL a sa hsa va hva
        cases va <;> simp [hva, AeneasScalar.castValue] at hv <;> subst hv <;> simp [Enc] at ea <;> subst ea
        case uint x =>
          refine ⟨.num (UScalar.cast .U8 x).val, ?_, rfl⟩
          simp [evalE, ewa, u32Max, cast_u8_u32_val]
        case byte x =>
          refine ⟨.num (UScalar.cast .U8 x).val, ?_, rfl⟩
          have hb := x.hBounds; simp at hb
          simp [evalE, ewa, u32Max, cast_u8_u8_val]; omega
    case u64 =>
      cases hsa : readE penv env a <;> simp [readE, hsa] at hs
      subst hs
      rename_i sa
      cases hva : AeneasScalar.evalExpr P L a <;> simp [AeneasScalar.evalExpr, hva] at hv
      rename_i va
      obtain ⟨_, ewa, ea⟩ := readE_sound hP hL a sa hsa va hva
      cases va <;> simp [AeneasScalar.castValue] at hv <;> subst hv <;> simp [Enc] at ea <;> subst ea
      case uint x =>
        refine ⟨.big (UScalar.cast .U64 x).val, ?_, rfl⟩
        simp [evalE, ewa, u32_val_le, (AeneasScalar.wordToLong x).2]
      case byte x =>
        refine ⟨.big (UScalar.cast .U64 x).val, ?_, rfl⟩
        have hb := x.hBounds; simp at hb
        simp [evalE, ewa, u32Max, (AeneasScalar.byteToLong x).2]; omega
    all_goals
      simp only [readE] at hs
      simp only [AeneasScalar.evalExpr, Bind.bind, Option.bind] at hv
      cases hva : AeneasScalar.evalExpr P L a with
      | none => simp [hva] at hv
      | some va =>
        obtain ⟨wa, ewa, ea⟩ := readE_sound hP hL a s hs va hva
        cases va <;> simp [hva, AeneasScalar.castValue] at hv <;> subst hv <;> simp [Enc] at ea <;>
          (try obtain ⟨ea, hle⟩ := ea) <;> (try subst ea)
        all_goals refine ⟨_, ewa, ?_⟩
        all_goals simp [Enc, cast_u32_u32_val, cast_u32_u8_val, cast_usize_val, u32_val_le]
        all_goals (simp only [u32Max] at hle; omega)
  | .narrowLong t a, s, hs, v, hv => by
    cases t <;> try (simp [readE] at hs; done)
    all_goals
      cases hsa : readE penv env a <;> simp [readE, hsa] at hs
      subst hs
      rename_i sa
      cases hva : AeneasScalar.evalExpr P L a <;> simp [AeneasScalar.evalExpr, hva] at hv
      rename_i va
      obtain ⟨_, ewa, ea⟩ := readE_sound hP hL a sa hsa va hva
      cases va <;> simp [AeneasScalar.narrowLongValue] at hv
      subst hv; simp [Enc] at ea; subst ea
      rename_i x
    · refine ⟨.num (UScalar.cast .U32 x).val, ?_, rfl⟩
      simp [evalE, ewa, (AeneasScalar.longToWord x).2]
    · refine ⟨.num (UScalar.cast .U8 x).val, ?_, rfl⟩
      simp [evalE, ewa, (AeneasScalar.longToByte x).2]
  | .byteSliceLength x, s, hs, v, hv => by
    cases x <;> try (simp [readE] at hs; done)
    rename_i i
    simp only [readE] at hs
    cases hpi : penv[i]? with
    | none => simp [hpi] at hs
    | some sp =>
    cases sp <;> simp [hpi] at hs
    rename_i sx
    cases sx <;> simp at hs
    subst hs
    rename_i j
    simp only [AeneasScalar.evalExpr] at hv
    cases hvi : P[i]? with
    | none => simp [hvi] at hv
    | some pv =>
      obtain ⟨w, hw, ew⟩ := hP i pv _ hvi hpi
      cases pv <;> simp [hvi] at hv
      subst hv
      rename_i sl
      obtain ⟨a, rfl, ha, hlen⟩ := ew
      simp only [evalE] at hw
      refine ⟨.num sl.val.length, ?_, ?_⟩
      · simp [evalE, bytesOf, hw, ha, hlen]
      · simp [Enc, Slice.len_val, hlen]
  | .field id k x, s, hs, v, hv => by
    simp only [readE] at hs
    cases hn : readNode penv env (.field id k x) with
    | none => simp [hn] at hs
    | some r =>
      cases r <;> simp [hn] at hs
      subst hs
      exact readNode_sound ctx P JL penv env L hP hL _ _ hn v hv
  | .unit, _, hs, v, hv => by
    simp only [readE, Option.some.injEq] at hs; subst hs
    simp only [AeneasScalar.evalExpr, Option.some.injEq] at hv; subst hv
    exact ⟨.undef, rfl, rfl⟩
  | .record .., _, hs, _, _ => by simp [readE] at hs
  | .checked .., _, hs, _, _ => by simp [readE] at hs
  | .vectorEmpty .., _, hs, _, _ => by simp [readE] at hs
  | .enumLiteral id tag, s, hs, v, hv => by
    simp only [readE, Option.some.injEq] at hs; subst hs
    simp only [AeneasScalar.evalExpr, Option.some.injEq] at hv; subst hv
    have : ((tag.val : Nat) : Int) ≤ u32Max := by have := tag.isLt; unfold u32Max; omega
    exact ⟨.num (tag.val : Nat), by simp [evalE, this], by simp [Enc, U32.ofNatCore]⟩
  | .optionalU32None .., _, hs, _, _ => by simp [readE] at hs
  | .optionalU32Some .., _, hs, _, _ => by simp [readE] at hs
  | .vectorLength .., _, hs, _, _ => by simp [readE] at hs
  | .enumResultOk .., _, hs, _, _ => by simp [readE] at hs
  | .enumResultErr .., _, hs, _, _ => by simp [readE] at hs
  | .strLiteral .., _, hs, _, _ => by simp [readE] at hs
  | .optionalRecordNone .., _, hs, _, _ => by simp [readE] at hs
  | .optionalRecordSome .., _, hs, _, _ => by simp [readE] at hs
  | .enumTag id a, s, hs, v, hv => by
    simp only [readE] at hs
    simp only [AeneasScalar.evalExpr] at hv
    cases hva : AeneasScalar.evalExpr P L a with
    | none => simp [hva] at hv
    | some va =>
      obtain ⟨wa, ewa, enc⟩ := readE_sound hP hL a s hs va hva
      cases va <;> simp [hva, AeneasScalar.evalEnumTag] at hv
      obtain ⟨-, rfl⟩ := hv
      simp [Enc] at enc; subst enc
      exact ⟨_, ewa, by simp [Enc]⟩
  | .none .., _, hs, _, _ => by simp [readE] at hs
  | .some .., _, hs, _, _ => by simp [readE] at hs
  | .resultOk .., _, hs, _, _ => by simp [readE] at hs
  | .resultErr .., _, hs, _, _ => by simp [readE] at hs
  | .signedLiteral .., _, hs, _, _ => by simp [readE] at hs

theorem readEs_sound (hP : ParamsRel ctx JL penv P) (hL : LocalsRel ctx JL env L) :
    ∀ (es : List AExpr) (ss : List SExpr), readEs penv env es = some ss → ∀ vs,
      AeneasScalar.evalArguments P L es = some vs → List.Forall₂ (Den ctx JL) ss vs
  | [], ss, hs, vs, hv => by
    simp [readEs] at hs; simp [AeneasScalar.evalArguments] at hv; subst hs hv; exact .nil
  | e :: es, ss, hs, vs, hv => by
    simp only [readEs, List.mapM_cons, Bind.bind, Option.bind] at hs
    cases he : readE penv env e <;> simp [he] at hs
    cases hes : es.mapM (readE penv env) <;> simp [hes] at hs
    subst hs
    simp only [AeneasScalar.evalArguments, Bind.bind, Option.bind] at hv
    cases hve : AeneasScalar.evalExpr P L e <;> simp [hve] at hv
    cases hves : AeneasScalar.evalArguments P L es <;> simp [hves, Pure.pure] at hv
    subst hv
    exact .cons (readE_sound ctx P JL penv env L hP hL e _ he _ hve)
      (readEs_sound hP hL es _ hes _ hves)

theorem mapM_eval (es : List AExpr) : es.mapM (AeneasScalar.evalExpr P L) = AeneasScalar.evalArguments P L es := by
  induction es with
  | nil => rfl
  | cons e es ih => simp [List.mapM_cons, AeneasScalar.evalArguments, ih]

mutual
theorem readN_sound (hP : ParamsRel ctx JL penv P) (hL : LocalsRel ctx JL env L)
    (e : AExpr) (r : NRec) (hr : readN penv env e = some r) (v : AValue)
    (hv : AeneasScalar.evalExpr P L e = some v) : NRel ctx JL r v := by
  by_cases hrec : ∃ id es, e = .record id es
  · obtain ⟨id, es, he⟩ := hrec
    rw [he] at hr hv
    simp only [readN, Bind.bind, Option.bind] at hr
    cases hs : readNs penv env es <;> simp [hs, Pure.pure] at hr
    subst hr
    simp only [AeneasScalar.evalExpr, Bind.bind, Option.bind, mapM_eval] at hv
    cases hvs : AeneasScalar.evalArguments P L es <;> simp [hvs, Pure.pure] at hv
    subst hv
    exact ⟨_, rfl, readNs_sound hP hL es _ hs _ hvs⟩
  · rw [readN.eq_2 _ _ _ (fun id es h => hrec ⟨id, es, h⟩)] at hr
    cases hl : readNode penv env e with
    | some r' =>
      simp only [hl, Option.some_or, Option.some.injEq] at hr; subst hr
      exact readNode_sound ctx P JL penv env L hP hL e _ hl v hv
    | none =>
    simp only [hl, Option.none_or] at hr
    cases hs : readE penv env e <;> simp [hs] at hr
    subst hr
    exact readE_sound ctx P JL penv env L hP hL e _ hs v hv
termination_by sizeOf e
decreasing_by all_goals (subst_vars; simp_wf)

theorem readNs_sound (hP : ParamsRel ctx JL penv P) (hL : LocalsRel ctx JL env L)
    (es : List AExpr) (rs : NRecs) (hr : readNs penv env es = some rs) (vs : List AValue)
    (hv : AeneasScalar.evalArguments P L es = some vs) : NsRel ctx JL rs vs := by
  match es, hr, hv with
  | [], hr, hv =>
    simp only [readNs, Option.some.injEq] at hr; subst hr
    simp only [AeneasScalar.evalArguments, Option.some.injEq] at hv; subst hv
    rfl
  | e :: es, hr, hv =>
    simp only [readNs, Bind.bind, Option.bind] at hr
    cases h1 : readN penv env e <;> simp [h1] at hr
    cases h2 : readNs penv env es <;> simp [h2, Pure.pure] at hr
    subst hr
    simp only [AeneasScalar.evalArguments, Bind.bind, Option.bind] at hv
    cases hve : AeneasScalar.evalExpr P L e <;> simp [hve] at hv
    cases hves : AeneasScalar.evalArguments P L es <;> simp [hves, Pure.pure] at hv
    subst hv
    exact ⟨_, _, rfl, readN_sound hP hL e _ h1 _ hve, readNs_sound hP hL es _ h2 _ hves⟩
termination_by sizeOf es
end

theorem readR_sound (hP : ParamsRel ctx JL penv P) (hL : LocalsRel ctx JL env L)
    (e : AExpr) (r : Ent) (hr : readR penv env e = some r) (v : AValue)
    (hv : AeneasScalar.evalExpr P L e = some v) : EntRel ctx JL r v := by
  unfold readR at hr
  split at hr
  · rename_i id es
    cases hs : readEs penv env es with
    | some ss =>
      simp only [hs, Option.some.injEq] at hr
      subst hr
      simp only [AeneasScalar.evalExpr, Bind.bind, Option.bind, mapM_eval] at hv
      cases hvs : AeneasScalar.evalArguments P L es <;> simp [hvs, Pure.pure] at hv
      subst hv
      exact ⟨_, rfl, readEs_sound ctx P JL penv env L hP hL es _ hs _ hvs⟩
    | none =>
      simp only [hs] at hr
      cases hn : readN penv env (.record id es) <;> simp [hn] at hr
      subst hr
      exact readN_sound ctx P JL penv env L hP hL _ _ hn v hv
  · rename_i i
    simp only [AeneasScalar.evalExpr] at hv
    exact hL.2 i v r hv hr
  · rename_i i
    simp only [AeneasScalar.evalExpr] at hv
    exact hP i v r hv hr
  · rename_i id k b
    cases hn : readNode penv env (.field id k b) with
    | none => simp [hn] at hr
    | some n =>
      simp only [hn, Option.map_some, Option.some.injEq] at hr
      subst hr
      have := readNode_sound ctx P JL penv env L hP hL _ _ hn v hv
      cases n <;> exact this
  · simp only [Option.some.injEq] at hr; subst hr
    simp only [AeneasScalar.evalExpr, Option.some.injEq] at hv; subst hv
    rfl
  · rename_i a
    cases hs : readE penv env a <;> simp [hs] at hr
    subst hr
    simp only [AeneasScalar.evalExpr, Bind.bind, Option.bind] at hv
    cases hva : AeneasScalar.evalExpr P L a <;> simp [hva, Pure.pure] at hv
    subst hv
    exact ⟨_, rfl, readE_sound ctx P JL penv env L hP hL a _ hs _ hva⟩
  all_goals try (
    rename_i a
    cases hs : readE penv env a <;> simp [hs] at hr
    subst hr
    simp only [AeneasScalar.evalExpr, Bind.bind, Option.bind] at hv
    cases hva : AeneasScalar.evalExpr P L a <;> simp [hva, Pure.pure] at hv
    subst hv
    exact ⟨_, rfl, readE_sound ctx P JL penv env L hP hL a _ hs _ hva⟩)
  · cases hs : readE penv env e <;> simp [hs] at hr
    subst hr
    exact readE_sound ctx P JL penv env L hP hL e _ hs v hv


theorem readRs_sound (hP : ParamsRel ctx JL penv P) (hL : LocalsRel ctx JL env L) :
    ∀ (es : List AExpr) (rs : List Ent), readRs penv env es = some rs → ∀ vs,
      AeneasScalar.evalArguments P L es = some vs → List.Forall₂ (EntRel ctx JL) rs vs
  | [], rs, hs, vs, hv => by
    simp [readRs] at hs; simp [AeneasScalar.evalArguments] at hv; subst hs hv; exact .nil
  | e :: es, rs, hs, vs, hv => by
    simp only [readRs, List.mapM_cons, Bind.bind, Option.bind] at hs
    cases he : readR penv env e <;> simp [he] at hs
    cases hes : es.mapM (readR penv env) <;> simp [hes] at hs
    subst hs
    simp only [AeneasScalar.evalArguments, Bind.bind, Option.bind] at hv
    cases hve : AeneasScalar.evalExpr P L e <;> simp [hve] at hv
    cases hves : AeneasScalar.evalArguments P L es <;> simp [hves, Pure.pure] at hv
    subst hv
    exact .cons (readR_sound ctx P JL penv env L hP hL e _ he _ hve)
      (readRs_sound hP hL es _ hes _ hves)
end

/-! ## Locals that survive new JavaScript locals, and locals below a bound -/

/-- Every JavaScript local the expression reads is below `b`. -/
def below (b : Nat) : SExpr → Bool
  | .param _ => true
  | .local i => decide (i < b)
  | .lit _ => true
  | .boolean _ => true
  | .less x y | .greater x y | .lessEq x y | .greaterEq x y | .equal x y | .different x y | .plus x y
  | .rem x y | .bit _ x y | .sum _ x y | .shl x y | .shr x y | .concat x y
  | .parseOr _ x y =>
    below b x && below b y
  | .not x | .toU32 x | .toBig x | .narrowBig _ x => below b x
  | .byteLen _ => true
  | .byteAt _ x => below b x
  | .null | .undef | .str _ | .pfield _ _ | .tagIs _ _ | .big _ => true
  | e@(.mapHas ..) | e@(.mapGet ..) | e@(.mapSize ..) => JsCore.Sym.SExpr.below b e

def Ent.below (b : Nat) : Ent → Bool
  | .scalar s => AeneasJsCoreCheck.below b s
  | .record _ fs => fs.all (AeneasJsCoreCheck.below b)
  | .none_ => true
  | .some_ s => AeneasJsCoreCheck.below b s
  -- Nested records are only returned, never carried out of a loop.
  | .nested _ => false
  | .ok_ s | .err_ s => AeneasJsCoreCheck.below b s
  | .signed s | .text s => AeneasJsCoreCheck.below b s

theorem evalE_prefix (ctx : Ctx) (X Y : List Value) :
    ∀ s, below X.length s = true → evalE ctx (X ++ Y) s = evalE ctx X s := by
  intro s
  induction s with
  | param i => intro _; rfl
  | «local» i =>
    intro h
    simp only [below, decide_eq_true_eq] at h
    simp only [evalE, List.getElem?_append_left h]
  | lit n => intro _; rfl
  | boolean b => intro _; rfl
  | less a b iha ihb | greater a b iha ihb | lessEq a b iha ihb | greaterEq a b iha ihb
  | equal a b iha ihb | different a b iha ihb | plus a b iha ihb | rem a b iha ihb
  | bit _ a b iha ihb | sum _ a b iha ihb | shl a b iha ihb | shr a b iha ihb | concat a b iha ihb
  | parseOr _ a b iha ihb =>
    intro h
    simp only [below, Bool.and_eq_true] at h
    simp only [evalE, iha h.1, ihb h.2]
  | not a iha | toU32 a iha | toBig a iha | narrowBig _ a iha =>
    intro h; simp only [below] at h; simp only [evalE, iha h]
  | byteLen i => intro _; rfl
  | null => intro _; rfl
  | undef => intro _; rfl
  | str _ => intro _; rfl
  | pfield _ _ => intro _; rfl
  | tagIs _ _ => intro _; rfl
  | big _ => intro _; rfl
  | byteAt i e ih => intro h; simp only [below] at h; simp only [evalE, ih h]
  | mapHas _ _ _ _ _ | mapGet _ _ _ _ _ | mapSize _ _ _ =>
    intro h; simp only [below] at h; exact JsCore.Sym.evalE_below X Y _ h

section
variable {ctx : Ctx} {JL : List Value}

theorem den_append {s : SExpr} {v : AValue} (X : List Value) (h : Den ctx JL s v) : Den ctx (JL ++ X) s v := by
  obtain ⟨w, hw, e⟩ := h
  exact ⟨w, AeneasJsCoreRead.evalE_append ctx JL X s w hw, e⟩

theorem den_prefix {s : SExpr} {v : AValue} (X : List Value) (hb : below JL.length s = true)
    (h : Den ctx (JL ++ X) s v) : Den ctx JL s v := by
  obtain ⟨w, hw, e⟩ := h
  exact ⟨w, by rw [← evalE_prefix ctx JL X s hb]; exact hw, e⟩

mutual
theorem nRel_append {r : NRec} {v : AValue} (X : List Value) (h : NRel ctx JL r v) :
    NRel ctx (JL ++ X) r v := by
  match r, h with
  | .val s, h => exact den_append X h
  | .node id fs, ⟨vs, hv, hf⟩ => exact ⟨vs, hv, nsRel_append X hf⟩
theorem nsRel_append {r : NRecs} {vs : List AValue} (X : List Value) (h : NsRel ctx JL r vs) :
    NsRel ctx (JL ++ X) r vs := by
  match r, h with
  | .nil, h => exact h
  | .cons x rest, ⟨v, vs', hv, hx, hr⟩ => exact ⟨v, vs', hv, nRel_append X hx, nsRel_append X hr⟩
end

theorem entRel_append {r : Ent} {v : AValue} (X : List Value) (h : EntRel ctx JL r v) :
    EntRel ctx (JL ++ X) r v := by
  cases r with
  | scalar s => exact den_append X h
  | record id fs =>
    obtain ⟨vs, rfl, hf⟩ := h
    exact ⟨vs, rfl, hf.imp fun _ _ => den_append X⟩
  | none_ => exact h
  | some_ s =>
    obtain ⟨x, rfl, hx⟩ := h
    exact ⟨x, rfl, den_append X hx⟩
  | nested r => exact nRel_append X h
  | ok_ s | err_ s =>
    obtain ⟨x, rfl, hx⟩ := h
    exact ⟨x, rfl, den_append X hx⟩
  | signed s =>
    obtain ⟨x, rfl, hx⟩ := h
    exact ⟨x, rfl, AeneasJsCoreRead.evalE_append ctx JL X s _ hx⟩
  | text s =>
    obtain ⟨x, rfl, hl, hx⟩ := h
    exact ⟨x, rfl, hl, AeneasJsCoreRead.evalE_append ctx JL X s _ hx⟩

theorem entRel_prefix {r : Ent} {v : AValue} (X : List Value) (hb : r.below JL.length = true)
    (h : EntRel ctx (JL ++ X) r v) : EntRel ctx JL r v := by
  cases r with
  | scalar s => exact den_prefix X hb h
  | record id fs =>
    obtain ⟨vs, rfl, hf⟩ := h
    simp only [Ent.below, List.all_eq_true] at hb
    refine ⟨vs, rfl, ?_⟩
    induction hf with
    | nil => exact .nil
    | cons h _ ih =>
      exact .cons (den_prefix X (hb _ (by simp)) h) (ih fun x hx => hb x (by simp [hx]))
  | none_ => exact h
  | some_ s =>
    obtain ⟨x, rfl, hx⟩ := h
    exact ⟨x, rfl, den_prefix X hb hx⟩
  | nested r => simp [Ent.below] at hb
  | ok_ s | err_ s =>
    obtain ⟨x, rfl, hx⟩ := h
    exact ⟨x, rfl, den_prefix X hb hx⟩
  | signed s =>
    obtain ⟨x, rfl, hx⟩ := h
    simp only [Ent.below] at hb
    exact ⟨x, rfl, by rw [← evalE_prefix ctx JL X s hb]; exact hx⟩
  | text s =>
    obtain ⟨x, rfl, hl, hx⟩ := h
    simp only [Ent.below] at hb
    exact ⟨x, rfl, hl, by rw [← evalE_prefix ctx JL X s hb]; exact hx⟩

theorem paramsRel_append {penv : List Ent} {P : List AValue} (X : List Value)
    (h : ParamsRel ctx JL penv P) : ParamsRel ctx (JL ++ X) penv P :=
  fun i v s hv hs => entRel_append X (h i v s hv hs)

theorem localsRel_append {env : List Ent} {L : List AValue} (X : List Value)
    (h : LocalsRel ctx JL env L) : LocalsRel ctx (JL ++ X) env L :=
  ⟨h.1, fun i v e hv he => entRel_append X (h.2 i v e hv he)⟩

theorem localsRel_push {env : List Ent} {L : List AValue} (h : LocalsRel ctx JL env L)
    {r : Ent} {v : AValue} (hr : EntRel ctx JL r v) : LocalsRel ctx JL (env ++ [r]) (L ++ [v]) := by
  refine ⟨by simp [h.1], fun i u t hu ht => ?_⟩
  by_cases hi : i < L.length
  · rw [List.getElem?_append_left hi] at hu
    rw [List.getElem?_append_left (by rw [h.1]; exact hi)] at ht
    exact h.2 i u t hu ht
  · have hi' : i = L.length := by
      have := (List.getElem?_eq_some_iff.mp hu).1; simp at this; omega
    subst hi'
    simp at hu
    rw [← h.1] at ht; simp at ht
    subst hu ht
    exact hr

end

/-! ## The checker -/

/-- What the checker needs from the unit. -/
structure Tab where
  /-- The field names of record `id`, in order. -/
  names : Nat → Option (List Name)
  /-- Callees that may be inlined (their bodies must be loops). -/
  fns : String → Option AeneasScalar.Tree
  /-- Allow an unchecked JavaScript `+` for a checked Aeneas `u32` addition. -/
  lax : Bool
  /-- For a record that stands for a payload enum (field 0 the variant's tag):
  each variant's name and its JavaScript fields with the record slot each reads. -/
  views : Nat → Option (List (Name × List (Name × Nat))) := fun _ => none
  /-- For such a record: what each slot holds when the variant does not use it
  (`0` or `false`), as the exporter encodes it. -/
  defaults : Nat → Option (List SExpr) := fun _ => none

/-- The JavaScript locals `base, …, base + k - 1`. -/
def stateVars (base k : Nat) : List SExpr := (List.range k).map fun i => .local (base + i)

def stateEnv (base k : Nat) : List Ent := (stateVars base k).map Ent.scalar

/-- A read expression matches a JavaScript one up to `SExpr.canon` (comparisons
facing one way), which keeps the value. -/
def eqc (o : Option SExpr) (s : SExpr) : Bool := o.map SExpr.canon == some s.canon

def eqcs (o : Option (List SExpr)) (ss : List SExpr) : Bool :=
  o.map (·.map SExpr.canon) == some (ss.map SExpr.canon)

theorem eqc_spec {o : Option SExpr} {s : SExpr} (h : eqc o s = true) :
    ∃ s0, o = some s0 ∧ ∀ ps lv, evalE ps lv s0 = evalE ps lv s := by
  cases o with
  | none => simp [eqc] at h
  | some s0 =>
    simp only [eqc, Option.map_some, beq_iff_eq, Option.some.injEq] at h
    exact ⟨s0, rfl, fun ps lv => by rw [← canon_eval ps lv s0, h, canon_eval]⟩

/-- Expressions with the same value everywhere. -/
def SameE (a b : SExpr) : Prop := ∀ ps lv, evalE ps lv a = evalE ps lv b

theorem sameE_of_canon : ∀ {xs ys : List SExpr}, xs.map SExpr.canon = ys.map SExpr.canon →
    List.Forall₂ SameE xs ys
  | [], [], _ => .nil
  | x :: xs, y :: ys, h => by
    simp only [List.map_cons, List.cons.injEq] at h
    exact .cons (fun ps lv => by rw [← canon_eval ps lv x, h.1, canon_eval]) (sameE_of_canon h.2)
  | [], _ :: _, h => by simp at h
  | _ :: _, [], h => by simp at h

theorem eqcs_spec {o : Option (List SExpr)} {ss : List SExpr} (h : eqcs o ss = true) :
    ∃ ss0, o = some ss0 ∧ List.Forall₂ SameE ss0 ss := by
  cases o with
  | none => simp [eqcs] at h
  | some ss0 =>
    simp only [eqcs, Option.map_some, beq_iff_eq, Option.some.injEq] at h
    exact ⟨ss0, rfl, sameE_of_canon h⟩

theorem den_same {ctx : Ctx} {JL : List Value} {a b : SExpr} {v : AValue} (h : SameE a b) (d : Den ctx JL a v) :
    Den ctx JL b v := by
  obtain ⟨w, hw, e⟩ := d; exact ⟨w, by rw [← h]; exact hw, e⟩

theorem forall2_same {ctx : Ctx} {JL : List Value} :
    ∀ {xs ys : List SExpr} {vs : List AValue}, List.Forall₂ SameE xs ys → List.Forall₂ (Den ctx JL) xs vs →
      List.Forall₂ (Den ctx JL) ys vs
  | [], [], [], .nil, .nil => .nil
  | _ :: _, _ :: _, _ :: _, .cons h t, .cons d u => .cons (den_same h d) (forall2_same t u)

theorem readE_sound_c {ctx : Ctx} {P : List AValue} {JL : List Value} {penv : List Ent} {env : List Ent}
    {L : List AValue} (hP : ParamsRel ctx JL penv P) (hL : LocalsRel ctx JL env L)
    {e : AExpr} {s : SExpr} (h : eqc (readE penv env e) s = true) {v : AValue}
    (hv : AeneasScalar.evalExpr P L e = some v) : Den ctx JL s v := by
  obtain ⟨s0, h0, hs⟩ := eqc_spec h
  exact den_same hs (readE_sound ctx P JL penv env L hP hL e s0 h0 v hv)

theorem readEs_sound_c {ctx : Ctx} {P : List AValue} {JL : List Value} {penv : List Ent} {env : List Ent}
    {L : List AValue} (hP : ParamsRel ctx JL penv P) (hL : LocalsRel ctx JL env L)
    {es : List AExpr} {ss : List SExpr} (h : eqcs (readEs penv env es) ss = true) {vs : List AValue}
    (hv : AeneasScalar.evalArguments P L es = some vs) : List.Forall₂ (Den ctx JL) ss vs := by
  obtain ⟨s0, h0, hs⟩ := eqcs_spec h
  have F := readEs_sound ctx P JL penv env L hP hL es s0 h0 vs hv
  have : ∀ {xs ys : List SExpr} {vs : List AValue}, List.Forall₂ SameE xs ys →
      List.Forall₂ (Den ctx JL) xs vs → List.Forall₂ (Den ctx JL) ys vs := forall2_same
  exact this hs F

theorem eqcs_length {o : Option (List SExpr)} {ss : List SExpr} (h : eqcs o ss = true) :
    ∃ ss0, o = some ss0 ∧ ss0.length = ss.length := by
  obtain ⟨s0, h0, hs⟩ := eqcs_spec h; exact ⟨s0, h0, hs.length_eq⟩

/-- A condition is checked by the expression it tests. -/
def chkC (penv : List Ent) (env : List Ent) (c : AeneasScalar.Condition) (c' : Cond) : Bool :=
  eqc (readE penv env (AeneasJsCoreSound.condExpr c)) c'.expr

def rfKeys : RFields → List Name
  | .nil => []
  | .cons k _ rest => k :: rfKeys rest

def rvKeys : RVals → List Name
  | .nil => []
  | .cons k _ rest => k :: rvKeys rest

mutual
/-- A nested record against a JavaScript object of objects with the table's field names. -/
def nOk (tab : Tab) : NRec → RExpr → Bool
  | .val s, .val s' => s.canon == s'.canon
  | .node id fs, .obj rf => tab.names id == some (rfKeys rf) && nsOk tab fs rf
  | _, _ => false
def nsOk (tab : Tab) : NRecs → RFields → Bool
  | .nil, .nil => true
  | .cons x xs, .cons _ e rest => nOk tab x e && nsOk tab xs rest
  | _, _ => false
end

/-- The record slots a payload variant shows, in its JavaScript order. -/
def pick {α : Type} (xs : List α) : List (Name × Nat) → Option (List α)
  | [] => some []
  | q :: fl => match xs[q.2]?, pick xs fl with
    | some a, some rest => some (a :: rest)
    | _, _ => none

/-- A payload enum's record returned as `{ $tag: "Variant", field: slot, … }`:
the tag is a literal `k` on this path and the object shows variant `k`. -/
def payOk (tab : Tab) (id : Nat) (ss : List SExpr) : List (Name × SExpr) → Bool
  | (key, .str nm') :: rest =>
    match tab.views id, ss.head?.map SExpr.canon with
    | some vw, some (.lit k) => match vw[k]? with
      | some (nm, fl) => match pick ss fl with
        | some sl => key == "$tag" && nm' == nm && rest.map Prod.fst == fl.map Prod.fst &&
            (rest.map Prod.snd).map SExpr.canon == sl.map SExpr.canon
        | none => false
      | none => false
    | _, _ => false
  | _ => false

/-- `{ ok: { value: s }, err: null }`. -/
def okPacked (s : SExpr) : RFields → Bool
  | .cons k1 (.obj (.cons k2 (.val s') .nil)) (.cons k3 (.val n) .nil) =>
    k1 == "ok" && k2 == "value" && k3 == "err" && s.canon == s'.canon && n.canon == .null
  | _ => false

/-- `{ ok: null, err: { value: s } }`. -/
def errPacked (s : SExpr) : RFields → Bool
  | .cons k1 (.val n) (.cons k3 (.obj (.cons k2 (.val s') .nil)) .nil) =>
    k1 == "ok" && k2 == "value" && k3 == "err" && s.canon == s'.canon && n.canon == .null
  | _ => false

/-- A resolved Option tag leaves a literal Boolean on this path. The shared
emitter may still negate it for `is_some` or `is_none`. Fold only literal
negations, preserving failed evaluation of non-Boolean operands. -/
def foldBoolNot : SExpr → SExpr
  | .not x => match foldBoolNot x with
    | .boolean b => .boolean (!b)
    | e => .not e
  | e => e

theorem foldBoolNot_eval (ps : Ctx) (lv : List Value) (s : SExpr) :
    evalE ps lv (foldBoolNot s) = evalE ps lv s := by
  induction s with
  | «not» a ih =>
    rw [foldBoolNot, evalE, ← ih]
    cases foldBoolNot a <;> rfl
  | _ => rfl

theorem folded_canon_eval (ps : Ctx) (lv : List Value) (s : SExpr) :
    evalE ps lv (foldBoolNot s.canon) = evalE ps lv s := by
  rw [foldBoolNot_eval, canon_eval]

/-- A returned value: a scalar, or a record as a fresh object with the table's field names. -/
def retOk (tab : Tab) : Ent → Tree → Bool
  | .scalar s, .ret s' => foldBoolNot s.canon == foldBoolNot s'.canon
  | .record id ss, .record fs =>
    (tab.names id == some (fs.map Prod.fst) && ss.map SExpr.canon == (fs.map Prod.snd).map SExpr.canon) ||
      payOk tab id ss fs
  | .none_, .ret s' => s'.canon == .null
  | .some_ s, .record [(k, s')] => k == "value" && s.canon == s'.canon
  | .nested r, .obj fs => nOk tab r (.obj fs)
  -- An exported `Result` is Core's packed `{ ok, err }` of option slots.
  | .ok_ s, .obj fs => okPacked s fs
  | .err_ s, .obj fs => errPacked s fs
  | _, _ => false

def chkRet (tab : Tab) (penv : List Ent) (env : List Ent) (e : AExpr) (j : Tree) : Bool :=
  match readR penv env e with
  | some r => retOk tab r j
  | none => false

/-- A final read of a private word array at a widened literal.
The source position must exist. The JS result must be the value at that position. -/
def chkArrayRet (tab : Tab) (penv : List Ent) (env : List Ent)
    (es : List AExpr) (index : AExpr) (j : Tree) : Bool :=
  match index with
  | .cast .usize (.literal n) =>
    match es[n.val]? with
    | some e => chkRet tab penv env e j
    | none => false
  | _ => false

/-- The value a loop's first `done` reads, with JavaScript locals counted from `m`. -/
def doneOf (penv : List Ent) : List Ent → Nat → AeneasScalar.LoopStep → Option Ent
  | env, _, .done e => readR penv env e
  | env, m, .branch _ y n => match doneOf penv env m y with
    | some r => some r
    | none => doneOf penv env m n
  | env, m, .bind _ (.ret e) b => match readR penv env e with
    | some r => doneOf penv (env ++ [r]) m b
    | none => none
  | env, m, .bind _ _ b => doneOf penv (env ++ [.scalar (.local m)]) (m + 1) b
  | _, _, _ => none

/-- For a value computed after the loop head, try the first carried
slot as the exit result. Every exit must justify this choice below. -/
def exitCandidate (base k : Nat) (r : Ent) : Ent :=
  if r.below (base + k) then r else .scalar (.local base)

def chkExit (base k : Nat) (r : Ent) (value : Option Ent) (ss : List SExpr) : Bool :=
  (value == some r && ss == stateVars base k) ||
  match ss with
  | [] => false
  | s :: rest => decide (0 < k) && r == .scalar (.local base) &&
      value == some (.scalar s) && rest == (stateVars base k).tail

/-- A loop's initial state and done value, if its head matches: JavaScript locals
`n, …, n + k - 1` hold the state, and the done value reads only the locals before
the loop and the state. -/
def loopHead (penv : List Ent) (env : List Ent) (n : Nat) (init : List AExpr) (body : AeneasScalar.LoopStep)
    (init' : List SExpr) : Option Ent :=
  if eqcs (readEs penv env init) init' then
    match doneOf penv (env ++ stateEnv n init.length) (n + init.length) body with
    | some r =>
      if (exitCandidate n init.length r).below (n + init.length) then
        some (exitCandidate n init.length r) else none
    | none => none
  else none

/-- Checks an inlined callee loop: given the callee's parameters as caller
expressions, the JavaScript locals in scope and the JavaScript loop head, the
done value and the state size. -/
abbrev Callee := List Ent → Nat → String → List SExpr → Tree → Option (Ent × Nat)

/-- What the `yes` branch of a comparison tells: the smaller side is below the
larger, so below `u32::MAX`. -/
def newFacts (penv : List Ent) (env : List Ent) : AeneasScalar.Condition → List SExpr
  | .less a _ => (readE penv env a).toList
  | .greater _ b => (readE penv env b).toList
  | .atom _ => []

/-- A checked `a + 1` cannot overflow when `a` is known to be below `u32::MAX`. -/
def plusOk (fs : List SExpr) (penv : List Ent) (env : List Ent) (a b : AExpr) : Bool :=
  readE penv env b == some (.lit 1) &&
    match readE penv env a with
    | some s => fs.contains s
    | none => false

/-- JavaScript branches that cannot be taken: `if (true)`, and an index guard
`s >= u32::MAX` that throws, where `s` is known to be below `u32::MAX`. The
checker drops them before comparing a JavaScript subtree. -/
def skipJ (fs : List SExpr) : Tree → Tree
  | .branch (.atom (.boolean true)) y _ => skipJ fs y
  | .branch (.atom (.greaterEq s (.lit m))) .panic n' =>
    if m == u32Max.toNat && fs.contains s then skipJ fs n'
    else .branch (.atom (.greaterEq s (.lit m))) .panic n'
  | j => j

/-- A returned checked operation `return a + b` read as `let x = a + b; return x`
(`x` the next local), so that a tail call to a callee that adds checks like any
other call. -/
def tailBind (n : Nat) : Tree → Tree
  | .arith op a b => .bind op a b (.ret (.local n))
  | j => j

/-- `p` holds of the rest `j` as written, or of `j` with a tail checked operation read
as a bind (`tailBind`), which evaluates alike. -/
def tbOr (n : Nat) (p : Tree → Bool) (j : Tree) : Bool := p j || p (tailBind n j)

/-- Checks a call of `f` with arguments `penv'` against JavaScript `j`, passing the
call's value to the continuation (an inlined callee, at a bounded depth). -/
abbrev SubChk := List Ent → List SExpr → Nat → String → Tree → (List Ent → Nat → Tree → Bool) → Bool

/-- The caller's continuation after an inlined callee: the callee's last local is the call's value. -/
def afterCall (env : List Ent) (K : List Ent → Nat → Tree → Bool) : List Ent → Nat → Tree → Bool :=
  fun env' n' j' => match env'.getLast? with
    | some r => K (env ++ [r]) n' j'
    | none => false

/-- A condition whose value is known on this path (a payload enum's tag tested
against a literal after its constructor was inlined). -/
def litC (penv : List Ent) (env : List Ent) (c : AeneasScalar.Condition) : Option Bool :=
  (readE penv env (AeneasJsCoreSound.condExpr c)).bind litBool

mutual
def chkLeafB (tab : Tab) (cal : Callee) (sub : SubChk) (penv : List Ent) (fs : List SExpr) (env : List Ent) (n : Nat) :
    AeneasScalar.Tree → Tree → (List Ent → Nat → Tree → Bool) → Bool
  | .ret e, j, K => match readR penv env e with
    | some r => K (env ++ [r]) n j
    | none => false
  | .add a b, .bind .add sa sb j, K =>
    eqc (readE penv env a) sa && eqc (readE penv env b) sb && K (env ++ [.scalar (.local n)]) (n + 1) j
  | .add a b, .let_ (.plus sa sb) j, K =>
    (tab.lax || plusOk fs penv env a b) && eqc (readE penv env a) sa && eqc (readE penv env b) sb &&
      K (env ++ [.scalar (.local n)]) (n + 1) j
  | .sub a b, .bind .sub sa sb j, K =>
    eqc (readE penv env a) sa && eqc (readE penv env b) sb && K (env ++ [.scalar (.local n)]) (n + 1) j
  | .div a b, .bind .div sa sb j, K =>
    eqc (readE penv env a) sa && eqc (readE penv env b) sb && K (env ++ [.scalar (.local n)]) (n + 1) j
  | .rem a b, .bind .rem sa sb j, K =>
    eqc (readE penv env a) sa && eqc (readE penv env b) sb && K (env ++ [.scalar (.local n)]) (n + 1) j
  | .mul a b, .bind .mul sa sb j, K =>
    eqc (readE penv env a) sa && eqc (readE penv env b) sb && K (env ++ [.scalar (.local n)]) (n + 1) j
  -- A tail `return a + b` is `let x = a + b; return x`.
  | .add a b, .arith .add sa sb, K =>
    eqc (readE penv env a) sa && eqc (readE penv env b) sb &&
      K (env ++ [.scalar (.local n)]) (n + 1) (.ret (.local n))
  | .sub a b, .arith .sub sa sb, K =>
    eqc (readE penv env a) sa && eqc (readE penv env b) sb &&
      K (env ++ [.scalar (.local n)]) (n + 1) (.ret (.local n))
  | .longArith (.shift d) a b, .branch c .panic j, K => match readE penv env a, readE penv env b with
    | some ra, some rb => eqc (some (.lessEq (.big 64) rb)) c.expr && K (env ++ [.scalar (shift64Js d ra rb)]) n j
    | _, _ => false
  -- A callee that branches: the emitter inlines it, so the caller's rest runs in each arm
  -- (as written, or, where the caller returns a checked operation directly, `return a / b`,
  -- as a bind then return).
  | .branch c y no, .branch c' y' n', K =>
    (chkC penv env c c' && tbOr n (chkLeafB tab cal sub penv fs env n y · K) y' &&
      tbOr n (chkLeafB tab cal sub penv fs env n no · K) n') ||
    -- A negated condition on either side exchanges the two arms.
    (((match c with
      | .atom (.not e) => chkC penv env (.atom e) c'
      | _ => false) ||
      (match c' with
      | .atom (.not e) => chkC penv env c (.atom e)
      | _ => false)) &&
      tbOr n (chkLeafB tab cal sub penv fs env n y · K) n' &&
      tbOr n (chkLeafB tab cal sub penv fs env n no · K) y') ||
    (match litC penv env c with
      | some true => chkLeafB tab cal sub penv fs env n y (.branch c' y' n') K
      | some false => chkLeafB tab cal sub penv fs env n no (.branch c' y' n') K
      | none => false)
  -- A condition known on this path: the JavaScript already took its arm.
  | .branch c y no, j, K => match litC penv env c with
    | some true => chkLeafB tab cal sub penv fs env n y j K
    | some false => chkLeafB tab cal sub penv fs env n no j K
    | none => false
  | .panic, .panic, _ => true
  | .assertFail, .panic, _ => true
  -- A call inside an inlined callee is inlined too (`sub`), and the callee's
  -- rest checks against what follows it.
  -- A call of a loop callee (`cal`) runs the callee's rest from the loop's result.
  | .bind _ (.call f args) body, j, K => match readRs penv env args with
    | some penv' =>
      (match j with
        | .loop init' body' after => match cal penv' n f init' body' with
          | some (r, k) => chkLeafB tab cal sub penv fs (env ++ [r]) (n + k) body after K
          | none => false
        | _ => false) ||
      sub penv' fs n f j (afterCall env fun env' n' j' => chkLeafB tab cal sub penv fs env' n' body j' K)
    | none => false
  -- Any other bound value checks as a step whose last local feeds the rest.
  | .bind _ v body, j, K =>
    chkLeafB tab cal sub penv fs env n v j (afterCall env fun env' n' j' => chkLeafB tab cal sub penv fs env' n' body j' K)
  -- A match on a result whose arm is known on this path, as in `chkT`.
  | .matchResult (.local i) ok err, j, K => match env[i]? with
    | some (.ok_ s) => chkLeafB tab cal sub penv fs (env ++ [.scalar s]) n ok j K
    | some (.err_ s) => chkLeafB tab cal sub penv fs (env ++ [.scalar s]) n err j K
    | _ => false
  -- A match on a field-less enum: a chain of `===` tests, or the arm the
  -- JavaScript already took when the subject is known on this path.
  | .matchEnum _ subj arms, j, K => match readE penv env subj with
    | some s => chkLeafArms tab cal sub penv fs env n s arms j K
    | none => false
  | _, _, _ => false

/-- `chkArms` for an inlined callee: each arm goes on as the caller's rest `K`. -/
def chkLeafArms (tab : Tab) (cal : Callee) (sub : SubChk) (penv : List Ent) (fs : List SExpr) (env : List Ent)
    (n : Nat) (s : SExpr) : List (Nat × AeneasScalar.Tree) → Tree → (List Ent → Nat → Tree → Bool) → Bool
  | [(_, a)], j, K => chkLeafB tab cal sub penv fs env n a j K
  | (t, a) :: rest, j, K =>
    (match j with
      | .branch c y no => decide ((t : Int) ≤ u32Max) && eqc (some (.equal s (.lit t))) c.expr &&
          chkLeafB tab cal sub penv fs env n a y K && chkLeafArms tab cal sub penv fs env n s rest no K
      | _ => false) ||
    (match litBool (.equal s (.lit t)) with
      | some true => chkLeafB tab cal sub penv fs env n a j K
      | some false => chkLeafArms tab cal sub penv fs env n s rest j K
      | none => false)
  | _, _, _ => false
end

/-- Inlined leaf callees, at most `d` calls deep. -/
def leafAt (tab : Tab) (cal : Callee) : Nat → SubChk
  | 0 => fun _ _ _ _ _ _ => false
  | d + 1 => fun penv' fs n f j K => match tab.fns f with
    | some t => chkLeafB tab cal (leafAt tab cal d) penv' fs [] n t j K
    | none => false

/-- A direct slice read may have its own bounds check. The bound and
the lookup must refer to the same byte view and the same index. -/
def chkByteGuard (c : Cond) (yes no : Tree) (k : Nat → SExpr → Tree → Bool) : Bool :=
  match c, yes, no with
  | .atom (.lessEq (.byteLen q) bound), .panic, .let_ (.byteAt r atIndex) j
  | .atom (.greaterEq bound (.byteLen q)), .panic, .let_ (.byteAt r atIndex) j =>
    q == r && bound == atIndex && k q bound j
  | _, _, _ => false

/-- An `i32` parameter, which only `to_string` reads. -/
def signedParam? (penv : List Ent) : AExpr → Option SExpr
  | .param i => match penv[i]? with
    | some (.signed s) => some s
    | _ => none
  | _ => none

theorem signedParam_sound {ctx : Ctx} {JL : List Value} {penv : List Ent} {P L : List AValue}
    (hP : ParamsRel ctx JL penv P) {a : AExpr} {s : SExpr} (h : signedParam? penv a = some s) {v : AValue}
    (hv : AeneasScalar.evalExpr P L a = some v) : ∃ x : I32, v = .signed x ∧ evalE ctx JL s = some (.num x.val) := by
  cases a <;> simp only [signedParam?] at h <;> try (cases h)
  rename_i i
  simp only [AeneasScalar.evalExpr] at hv
  cases he : penv[i]? with
  | none => simp [he] at h
  | some e =>
    cases e <;> simp [he] at h
    subst h
    exact hP i v _ hv he

def textParam? (penv : List Ent) : AExpr → Option SExpr
  | .param i => match penv[i]? with
    | some (.text s) => some s
    | _ => none
  | _ => none

theorem textParam_sound {ctx : Ctx} {JL : List Value} {penv : List Ent} {P L : List AValue}
    (hP : ParamsRel ctx JL penv P) {a : AExpr} {s : SExpr} (h : textParam? penv a = some s) {v : AValue}
    (hv : AeneasScalar.evalExpr P L a = some v) :
    ∃ view, v = .str view ∧ (utf16 ((AeneasBorrowedText.decode view).getD "")).length < 9007199254740992 ∧
      evalE ctx JL s = some (.str ((AeneasBorrowedText.decode view).getD "")) := by
  cases a <;> simp only [textParam?] at h <;> try (cases h)
  rename_i i
  simp only [AeneasScalar.evalExpr] at hv
  cases he : penv[i]? with
  | none => simp [he] at h
  | some e =>
    cases e <;> simp [he] at h
    subst h
    exact hP i v _ hv he

/-! ### `format!` -/

/-- A displayed text `"" + s` as a later operand of `+`: just `s`, since
JavaScript `a + ("" + s)` is `a + s` for a string `a`. -/
def unshown : SExpr → SExpr
  | .concat (.str "") s => s
  | s => s

/-- The next operand of the left-nested `+` chain the emitter prints. -/
def joinJ : Option SExpr → SExpr → SExpr
  | none, s => s
  | some a, s => .concat a (unshown s)

/-- The JavaScript of a `format!` template (as `AeneasFormat.interpGo` reads
it) applied to the displayed arguments `ss`, after the operands `acc`. -/
def fmtGo : List Nat → Nat → List Nat → List SExpr → Option SExpr → Option SExpr
  | [], _, _, _, _ => none
  | b :: rest, k + 1, buf, args, acc =>
    if k = 0 then (AeneasFormat.utf8 (buf ++ [b])).bind fun lit => fmtGo rest 0 [] args (some (joinJ acc (.str lit)))
    else fmtGo rest k (buf ++ [b]) args acc
  | b :: rest, 0, _, args, acc =>
    if b = 0 then (match rest, args with
      | [], [] => acc
      | _, _ => none)
    else if b = 0xc0 then (match args with
      | a :: args => fmtGo rest 0 [] args (some (joinJ acc a))
      | [] => none)
    else if b ≤ 127 then fmtGo rest b [] args acc
    else none

/-- Operands so far: none (the empty text), or an expression for text `x`. -/
def AccOk (ctx : Ctx) (JL : List Value) : Option SExpr → String → Prop
  | none, x => x = ""
  | some a, x => evalE ctx JL a = some (.str x)

theorem concat_shown {x t : String} {v : Value} (h : JsCore.binary .add (.str "") v = .ok (.str t)) :
    JsCore.binary .add (.str x) v = .ok (.str (x ++ t)) := by
  cases v <;> simp [JsCore.binary] at h ⊢ <;> (try split at h) <;> simp_all

theorem joinJ_ok {ctx : Ctx} {JL : List Value} {acc : Option SExpr} {x t : String} {s : SExpr}
    (ha : AccOk ctx JL acc x) (hs : evalE ctx JL s = some (.str t)) :
    evalE ctx JL (joinJ acc s) = some (.str (x ++ t)) := by
  cases acc with
  | none => simp only [AccOk] at ha; subst ha; simpa [joinJ] using hs
  | some a =>
    simp only [AccOk] at ha
    simp only [joinJ]
    by_cases hu : ∃ s', s = .concat (.str "") s'
    · obtain ⟨s', rfl⟩ := hu
      simp only [unshown]
      simp only [evalE] at hs ⊢
      cases h' : evalE ctx JL s' <;> simp [h'] at hs
      rename_i v
      have : JsCore.binary .add (.str "") v = .ok (.str t) := by
        revert hs
        rcases JsCore.binary .add (.str "") v with _ | w
        · simp
        · cases w <;> simp
      simp [ha, concat_shown this]
    · have : unshown s = s := by
        cases s <;> try rfl
        rename_i l r
        cases l <;> try rfl
        rename_i z
        by_cases hz : z = ""
        · subst hz; exact absurd ⟨r, rfl⟩ hu
        · simp [unshown, hz]
      rw [this]
      simp [evalE, ha, hs, JsCore.binary]

theorem fmtGo_sound {ctx : Ctx} {JL : List Value} (tpl : List Nat) :
    ∀ (k : Nat) (buf : List Nat) (ss : List SExpr) (texts : List String)
      (acc : Option SExpr) (x : String) (e : SExpr),
    fmtGo tpl k buf ss acc = some e →
    List.Forall₂ (fun s t => evalE ctx JL s = some (.str t)) ss texts → AccOk ctx JL acc x →
    ∃ out, AeneasFormat.interpGo tpl k buf texts = some out ∧ evalE ctx JL e = some (.str (x ++ out)) := by
  induction tpl with
  | nil => intro k buf ss texts acc x e h; simp [fmtGo] at h
  | cons b rest ih =>
    intro k buf ss texts acc x e h hs ha
    cases k with
    | succ k =>
      simp only [fmtGo] at h
      simp only [AeneasFormat.interpGo]
      by_cases hk : k = 0
      · simp only [hk, ↓reduceIte] at h ⊢
        cases hu : AeneasFormat.utf8 (buf ++ [b]) with
        | none => simp [hu] at h
        | some lit =>
          simp only [hu, Option.bind_some] at h ⊢
          have ha' : AccOk ctx JL (some (joinJ acc (.str lit))) (x ++ lit) :=
            joinJ_ok ha (by simp [evalE])
          obtain ⟨out, ho, he⟩ := ih 0 [] ss texts _ _ e h hs ha'
          exact ⟨lit ++ out, by simp [ho], by simpa [String.append_assoc] using he⟩
      · simp only [hk, ↓reduceIte] at h ⊢
        exact ih k (buf ++ [b]) ss texts acc x e h hs ha
    | zero =>
      simp only [fmtGo] at h
      simp only [AeneasFormat.interpGo]
      by_cases h0 : b = 0
      · simp only [h0, ↓reduceIte] at h ⊢
        cases rest <;> cases hs <;> simp at h
        subst h
        exact ⟨"", rfl, by simpa [AccOk] using ha⟩
      simp only [h0, ↓reduceIte] at h ⊢
      by_cases hc : b = 0xc0
      · simp only [hc, ↓reduceIte] at h ⊢
        cases hs with
        | nil => simp at h
        | cons hst hss =>
          rename_i s t ss' texts'
          obtain ⟨out, ho, he⟩ := ih 0 [] ss' texts' _ (x ++ t) e h hss (joinJ_ok ha hst)
          exact ⟨t ++ out, by simp [ho], by simpa [String.append_assoc] using he⟩
      simp only [hc, ↓reduceIte] at h ⊢
      by_cases hl : b ≤ 127
      · simp only [hl, ↓reduceIte] at h ⊢
        exact ih b [] ss texts acc x e h hs ha
      · simp [hl] at h

/-- `text.parse().unwrap_or(fallback)` against `$parse_decimal(text, sg)` (whose
value the executor only keeps for the length check) then
`$parsed_or(r, fallback)`, returned. -/
def chkParse (penv env : List Ent) (n : Nat) (sg : Bool) (a fb : AExpr) : Tree → Bool
  | .let_ (.parseOr sg1 t1 (.lit 0)) (.let_ (.parseOr sg2 t2 f) (.ret (.local m))) =>
    sg == sg1 && sg == sg2 && t1 == t2 && m == n + 1 && eqc (textParam? penv a) t1 &&
      eqc (if sg then signedParam? penv fb else readE penv env fb) f
  | _ => false

mutual
/-- `t` (with Aeneas locals `env`, `n` JavaScript locals and the expressions `fs`
known to be below `u32::MAX`) computes as `j`. -/
def chkT (tab : Tab) (cal : Callee) (penv : List Ent) (fs : List SExpr) :
    List Ent → Nat → AeneasScalar.Tree → Tree → Bool
  | env, _, .ret e, j => chkRet tab penv env e j
  | env, _, .wordArrayGet es index, j => chkArrayRet tab penv env es index j
  | env, _, .add a b, .arith .add sa sb => eqc (readE penv env a) sa && eqc (readE penv env b) sb
  | env, _, .sub a b, .arith .sub sa sb => eqc (readE penv env a) sa && eqc (readE penv env b) sb
  | env, _, .div a b, .arith .div sa sb => eqc (readE penv env a) sa && eqc (readE penv env b) sb
  | env, _, .rem a b, .arith .rem sa sb => eqc (readE penv env a) sa && eqc (readE penv env b) sb
  | env, _, .mul a b, .arith .mul sa sb => eqc (readE penv env a) sa && eqc (readE penv env b) sb
  | env, n, .branch c y no, .branch c' y' n' =>
    (chkC penv env c c' && chkT tab cal penv (newFacts penv env c ++ fs) env n y
        (skipJ (newFacts penv env c ++ fs) y') &&
      chkT tab cal penv fs env n no (skipJ fs n')) ||
    -- `if (!e) A else B` checks as `if (e) B else A`.
    (match c' with
      | .atom (.not e) => chkC penv env c (.atom e) &&
          chkT tab cal penv (newFacts penv env c ++ fs) env n y (skipJ (newFacts penv env c ++ fs) n') &&
          chkT tab cal penv fs env n no (skipJ fs y')
      | _ => false) ||
    -- The JavaScript already took the arm a known condition selects.
    (match litC penv env c with
      | some true => chkT tab cal penv fs env n y (.branch c' y' n')
      | some false => chkT tab cal penv fs env n no (.branch c' y' n')
      | none => false)
  | env, n, .branch c y no, j => match litC penv env c with
    | some true => chkT tab cal penv fs env n y j
    | some false => chkT tab cal penv fs env n no j
    | none => false
  | env, n, .bind _ v k, j =>
    chkB tab cal penv fs env n v j (fun env' n' j' => chkT tab cal penv fs env' n' k (skipJ fs j'))
  | _, _, .panic, .panic => true
  -- A failed `assert!` is a JavaScript throw too.
  | _, _, .assertFail, .panic => true
  | env, n, .loop _ _ init body, .loop init' body' after =>
    match loopHead penv env n init body init' with
    | some r =>
      chkS tab cal penv n init.length r [] (env ++ stateEnv n init.length) (n + init.length) body (skipJ [] body') &&
        retOk tab r after
    | none => false
  -- A match on an option whose case is known on this path (the JavaScript
  -- `null` test was decided when the callee was inlined).
  | env, n, .matchOption (.local i) no yes, j => match env[i]? with
    | some .none_ => chkT tab cal penv fs env n no j
    | some (.some_ s) => chkT tab cal penv fs (env ++ [.scalar s]) n yes j
    | _ => false
  -- A match on a result whose arm is known on this path (the JavaScript
  -- `r[0]` test was decided when the callee was inlined).
  | env, n, .matchResult (.local i) ok err, j => match env[i]? with
    | some (.ok_ s) => chkT tab cal penv fs (env ++ [.scalar s]) n ok j
    | some (.err_ s) => chkT tab cal penv fs (env ++ [.scalar s]) n err j
    | _ => false
  -- A function that returns a call checks as `let x = call; return x`.
  | env, n, .call f args, j =>
    chkB tab cal penv fs env n (.call f args) (tailBind n j) (fun env' _ j' => chkRet tab penv env' (.local env.length) j')
  | env, n, .shift op a b, j =>
    chkB tab cal penv fs env n (.shift op a b) j (fun env' _ j' => chkRet tab penv env' (.local env.length) j')
  | env, n, .byteArith op a b, j =>
    chkB tab cal penv fs env n (.byteArith op a b) j (fun env' _ j' => chkRet tab penv env' (.local env.length) j')
  | env, n, .longArith op a b, j =>
    chkB tab cal penv fs env n (.longArith op a b) j (fun env' _ j' => chkRet tab penv env' (.local env.length) j')
  -- A match on a field-less enum (its discriminant) is a chain of `===` tests.
  | env, n, .matchEnum _ subj arms, j => match readE penv env subj with
    | some s => chkArms tab cal penv fs env n s arms j
    | none => false
  -- `x.to_string()` of a `u32` is JavaScript `"" + x`.
  | env, _, .text (.decimal false) a, .ret s => eqc ((readE penv env a).map (SExpr.concat (.str ""))) s
  -- `x.to_string()` of an `i32` parameter is JavaScript `"" + x` too.
  | _, _, .text (.decimal true) a, .ret s => eqc ((signedParam? penv a).map (SExpr.concat (.str ""))) s
  | env, n, .parseOr sg a fb, j => chkParse penv env n sg a fb j
  -- `vec![a, b]` is the array literal `[a, b]`.
  | env, _, .vectorList _ es, .dense flds =>
    flds.map Prod.fst == (List.range flds.length).map toString && eqcs (readEs penv env es) (flds.map Prod.snd)
  -- `vec![v; n]` is `Array(n).fill(v)`.
  | env, _, .vectorRepeat _ v c, .fill sv sc => eqc (readE penv env v) sv && eqc (readE penv env c) sc
  | _, _, _, _ => false

/-- Enum match arms against `if (s === t0) A0 else if ... else An`: the last arm
needs no test. -/
def chkArms (tab : Tab) (cal : Callee) (penv : List Ent) (fs : List SExpr) (env : List Ent) (n : Nat)
    (s : SExpr) : List (Nat × AeneasScalar.Tree) → Tree → Bool
  | [(_, a)], j => chkT tab cal penv fs env n a j
  | (t, a) :: rest, j =>
    (match j with
      | .branch c y no => decide ((t : Int) ≤ u32Max) && eqc (some (.equal s (.lit t))) c.expr &&
          chkT tab cal penv fs env n a (skipJ fs y) && chkArms tab cal penv fs env n s rest (skipJ fs no)
      | _ => false) ||
    -- The subject is known on this path: the JavaScript already took its arm.
    (match litBool (.equal s (.lit t)) with
      | some true => chkT tab cal penv fs env n a j
      | some false => chkArms tab cal penv fs env n s rest j
      | none => false)
  | _, _ => false

/-- A loop step: `next` for `continue`, and for `done` a checked exit. -/
def chkS (tab : Tab) (cal : Callee) (penv : List Ent) (base k : Nat) (r : Ent) (fs : List SExpr) :
    List Ent → Nat → AeneasScalar.LoopStep → Tree → Bool
  | env, _, .cont es, .next ss => eqcs (readEs penv env es) ss && es.length == k
  | env, _, .done e, .exit ss => chkExit base k r (readR penv env e) ss
  | env, n, .branch c y no, .branch c' y' n' =>
    (chkC penv env c c' && chkS tab cal penv base k r (newFacts penv env c ++ fs) env n y
        (skipJ (newFacts penv env c ++ fs) y') &&
      chkS tab cal penv base k r fs env n no (skipJ fs n')) ||
    (match c' with
      | .atom (.not e) => chkC penv env c (.atom e) &&
          chkS tab cal penv base k r (newFacts penv env c ++ fs) env n y (skipJ (newFacts penv env c ++ fs) n') &&
          chkS tab cal penv base k r fs env n no (skipJ fs y')
      | _ => false)
  | env, n, .bind _ v b, j =>
    chkB tab cal penv fs env n v j (fun env' n' j' => chkS tab cal penv base k r fs env' n' b (skipJ fs j'))
  | _, _, .panic, .panic => true
  | _, _, .assertFail, .panic => true
  | _, _, _, _ => false

/-- A value bound to the next Aeneas local, then the rest (`K`). -/
def chkB (tab : Tab) (cal : Callee) (penv : List Ent) (fs : List SExpr) (env : List Ent) (n : Nat) :
    AeneasScalar.Tree → Tree → (List Ent → Nat → Tree → Bool) → Bool
  | .ret e, j, K => match readR penv env e with
    | some r => K (env ++ [r]) n j
    | none => false
  | .add a b, .bind .add sa sb j, K =>
    eqc (readE penv env a) sa && eqc (readE penv env b) sb && K (env ++ [.scalar (.local n)]) (n + 1) j
  | .add a b, .let_ (.plus sa sb) j, K =>
    (tab.lax || plusOk fs penv env a b) && eqc (readE penv env a) sa && eqc (readE penv env b) sb &&
      K (env ++ [.scalar (.local n)]) (n + 1) j
  | .sub a b, .bind .sub sa sb j, K =>
    eqc (readE penv env a) sa && eqc (readE penv env b) sb && K (env ++ [.scalar (.local n)]) (n + 1) j
  | .div a b, .bind .div sa sb j, K =>
    eqc (readE penv env a) sa && eqc (readE penv env b) sb && K (env ++ [.scalar (.local n)]) (n + 1) j
  | .rem a b, .bind .rem sa sb j, K =>
    eqc (readE penv env a) sa && eqc (readE penv env b) sb && K (env ++ [.scalar (.local n)]) (n + 1) j
  | .mul a b, .bind .mul sa sb j, K =>
    eqc (readE penv env a) sa && eqc (readE penv env b) sb && K (env ++ [.scalar (.local n)]) (n + 1) j
  -- A tail `return a + b` is `let x = a + b; return x`.
  | .add a b, .arith .add sa sb, K =>
    eqc (readE penv env a) sa && eqc (readE penv env b) sb &&
      K (env ++ [.scalar (.local n)]) (n + 1) (.ret (.local n))
  | .sub a b, .arith .sub sa sb, K =>
    eqc (readE penv env a) sa && eqc (readE penv env b) sb &&
      K (env ++ [.scalar (.local n)]) (n + 1) (.ret (.local n))
  | .panic, .panic, _ => true
  | .assertFail, .panic, _ => true
  | .byteSliceGet (.param p) i, .branch c yes no, K =>
    chkByteGuard c yes no fun q si j =>
      penv[p]? == some (.scalar (.param q)) && eqc (readE penv env i) si && K (env ++ [.scalar (.local n)]) (n + 1) j
  | .byteSliceGet (.param p) i, .let_ (.byteAt q si) j, K =>
    penv[p]? == some (.scalar (.param q)) && eqc (readE penv env i) si && K (env ++ [.scalar (.local n)]) (n + 1) j
  -- A shift tests its count first; its value is an expression, not a JavaScript local.
  | .shift op a b, .branch c .panic j, K => match readE penv env a, readE penv env b with
    | some ra, some rb => eqc (some (.lessEq (.lit 32) rb)) c.expr && K (env ++ [.scalar (shiftJs op ra rb)]) n j
    | _, _ => false
  -- `u8` `+` is an exact sum tested against 255; `-` is the checked `u32` one,
  -- which panics on bytes exactly when the `u8` one does.
  | .byteArith .add a b, .let_ (.plus sa sb) (.branch c .panic j), K =>
    eqc (readE penv env a) sa && eqc (readE penv env b) sb && c.expr == .less (.lit 255) (.local n) &&
      K (env ++ [.scalar (.local n)]) (n + 1) j
  | .byteArith .sub a b, .bind .sub sa sb j, K =>
    eqc (readE penv env a) sa && eqc (readE penv env b) sb && K (env ++ [.scalar (.local n)]) (n + 1) j
  | .byteArith .sub a b, .arith .sub sa sb, K =>
    eqc (readE penv env a) sa && eqc (readE penv env b) sb &&
      K (env ++ [.scalar (.local n)]) (n + 1) (.ret (.local n))
  -- `u8` `*` is the checked `u32` product (never out of range on bytes) tested
  -- against 255; `/` and `%` are the checked `u32` ones.
  | .byteArith .mul a b, .bind .mul sa sb (.branch c .panic j), K =>
    eqc (readE penv env a) sa && eqc (readE penv env b) sb && c.expr == .less (.lit 255) (.local n) &&
      K (env ++ [.scalar (.local n)]) (n + 1) j
  | .byteArith .div a b, .bind .div sa sb j, K =>
    eqc (readE penv env a) sa && eqc (readE penv env b) sb && K (env ++ [.scalar (.local n)]) (n + 1) j
  | .byteArith .div a b, .arith .div sa sb, K =>
    eqc (readE penv env a) sa && eqc (readE penv env b) sb &&
      K (env ++ [.scalar (.local n)]) (n + 1) (.ret (.local n))
  | .byteArith .rem a b, .bind .rem sa sb j, K =>
    eqc (readE penv env a) sa && eqc (readE penv env b) sb && K (env ++ [.scalar (.local n)]) (n + 1) j
  | .byteArith .rem a b, .arith .rem sa sb, K =>
    eqc (readE penv env a) sa && eqc (readE penv env b) sb &&
      K (env ++ [.scalar (.local n)]) (n + 1) (.ret (.local n))
  | .longArith (.shift d) a b, .branch c .panic j, K => match readE penv env a, readE penv env b with
    | some ra, some rb => eqc (some (.lessEq (.big 64) rb)) c.expr && K (env ++ [.scalar (shift64Js d ra rb)]) n j
    | _, _ => false
  | .longArith .wrappingMul a b, j, K => match readE penv env a, readE penv env b with
    | some ra, some rb => K (env ++ [.scalar (.rem (.sum .mul ra rb) (.big 18446744073709551616))]) n j
    | _, _ => false
  | .longArith .xor a b, j, K => match readE penv env a, readE penv env b with
    | some ra, some rb => K (env ++ [.scalar (.bit .xor ra rb)]) n j
    | _, _ => false
  -- Checked `u64` `+`, `-` and `*` are JsCore's checked operations on BigInts.
  | .longArith .add a b, .bind .add sa sb j, K =>
    eqc (readE penv env a) sa && eqc (readE penv env b) sb && K (env ++ [.scalar (.local n)]) (n + 1) j
  | .longArith .add a b, .arith .add sa sb, K =>
    eqc (readE penv env a) sa && eqc (readE penv env b) sb &&
      K (env ++ [.scalar (.local n)]) (n + 1) (.ret (.local n))
  | .longArith .sub a b, .bind .sub sa sb j, K =>
    eqc (readE penv env a) sa && eqc (readE penv env b) sb && K (env ++ [.scalar (.local n)]) (n + 1) j
  | .longArith .sub a b, .arith .sub sa sb, K =>
    eqc (readE penv env a) sa && eqc (readE penv env b) sb &&
      K (env ++ [.scalar (.local n)]) (n + 1) (.ret (.local n))
  | .longArith .mul a b, .bind .mul sa sb j, K =>
    eqc (readE penv env a) sa && eqc (readE penv env b) sb && K (env ++ [.scalar (.local n)]) (n + 1) j
  | .longArith .mul a b, .arith .mul sa sb, K =>
    eqc (readE penv env a) sa && eqc (readE penv env b) sb &&
      K (env ++ [.scalar (.local n)]) (n + 1) (.ret (.local n))
  | .loop _ _ init body, .loop init' body' after, K =>
    match loopHead penv env n init body init' with
    | some r =>
      chkS tab cal penv n init.length r [] (env ++ stateEnv n init.length) (n + init.length) body (skipJ [] body') &&
        K (env ++ [r]) (n + init.length) after
    | none => false
  -- A value chosen by a branch: the JavaScript runs the rest in each arm.
  | .branch c y no, .branch c' y' n', K =>
    (chkC penv env c c' && chkB tab cal penv (newFacts penv env c ++ fs) env n y
        (skipJ (newFacts penv env c ++ fs) y') K &&
      chkB tab cal penv fs env n no (skipJ fs n') K) ||
    (match c' with
      | .atom (.not e) => chkC penv env c (.atom e) &&
          chkB tab cal penv (newFacts penv env c ++ fs) env n y (skipJ (newFacts penv env c ++ fs) n') K &&
          chkB tab cal penv fs env n no (skipJ fs y') K
      | _ => false)
  -- `format!`: each argument displayed is JavaScript `"" + x`; no code runs yet.
  | .text (.decimal false) a, j, K => match readE penv env a with
    | some s => K (env ++ [.scalar (.concat (.str "") s)]) n j
    | none => false
  | .text (.decimal true) a, j, K => match signedParam? penv a with
    | some s => K (env ++ [.scalar (.concat (.str "") s)]) n j
    | none => false
  | .text .boolText a, j, K => match readE penv env a with
    | some s => K (env ++ [.scalar (.concat (.str "") s)]) n j
    | none => false
  | .text .strText a, j, K => match textParam? penv a with
    | some s => K (env ++ [.scalar (.concat (.str "") s)]) n j
    | none => false
  -- The template applied to them is the left-nested `+` of literals and texts.
  | .format tpl args, j, K => match readEs penv env args with
    | some ss => match fmtGo tpl 0 [] ss none with
      | some e => K (env ++ [.scalar e]) n j
      | none => false
    | none => false
  | .call f args, j, K =>
    (match j with
      | .loop init' body' after => match readRs penv env args with
        | some penv' => match cal penv' n f init' body' with
          | some (r, k) => K (env ++ [r]) (n + k) after
          | none => false
        | none => false
      | _ => false) ||
    (match tab.fns f, readRs penv env args with
      | some t, some penv' => tbOr n (chkLeafB tab cal (leafAt tab cal 8) penv' fs [] n t · (afterCall env K)) j
      | _, _ => false)
  | _, _, _ => false
end

/-- Inlined callees, at most `d` calls deep. -/
def calleeAt (tab : Tab) : Nat → Callee
  | 0 => fun _ _ _ _ _ => none
  | d + 1 => fun penv' n f init' body' => match tab.fns f with
    | some (.loop _ _ init body) => match loopHead penv' [] n init body init' with
      | some r =>
        if chkS tab (calleeAt tab d) penv' n init.length r [] ([] ++ stateEnv n init.length) (n + init.length) body
            (skipJ [] body')
        then some (r, init.length) else none
      | none => none
    | _ => none

/-! ## What a check means -/

/-- From some fuel on. -/
def Ev (P : Nat → Prop) : Prop := ∃ f0, ∀ f, f0 ≤ f → P f

/-- From some fuel and loop count on. -/
def Ev2 (P : Nat → Nat → Prop) : Prop := ∃ f0, ∀ f c, f0 ≤ f → f0 ≤ c → P f c

/-- The Aeneas failures that must be JavaScript panics. -/
def Claim (lax : Bool) (e : Error) : Prop :=
  e ≠ .undef ∧ e ≠ .arrayOutOfBounds ∧ (lax = true → e ≠ .integerOverflow)

/-- An Aeneas result and the JavaScript outcomes at each fuel: a value gives an
outcome related by `Q` from some fuel on, a claimed failure a panic. -/
def Sim {α : Type} (lax : Bool) (Q : α → Outcome → Prop) (r : Result α) (o : Nat → Outcome) : Prop :=
  (∀ v, r = .ok v → ∃ o0, Q v o0 ∧ Ev fun f => o f = o0) ∧
  (∀ e, r = .fail e → Claim lax e → Ev fun f => o f = .panic)

mutual
/-- A returned nested record: objects with the record's field names, down to scalars. -/
def RVRel (tab : Tab) (ctx : Ctx) : AValue → RVal → Prop
  | v, .val w => Enc ctx v w
  | v, .obj fs => ∃ id vs, v = .record id vs ∧ tab.names id = some (rvKeys fs) ∧ RVsRel tab ctx vs fs
def RVsRel (tab : Tab) (ctx : Ctx) : List AValue → RVals → Prop
  | [], .nil => True
  | v :: vs, .cons _ x rest => RVRel tab ctx v x ∧ RVsRel tab ctx vs rest
  | _, _ => False
end

/-- An exported `Result`: `{ ok: { value: x }, err: null }` or `{ ok: null, err: { value: e } }`. -/
def Packed (ctx : Ctx) (v : AValue) (rv : RVals) : Prop :=
  (∃ x w, v = .resOk x ∧ rv = .cons "ok" (.obj (.cons "value" (.val w) .nil)) (.cons "err" (.val .null) .nil) ∧
    Enc ctx x w) ∨
  (∃ x w, v = .resErr x ∧ rv = .cons "ok" (.val .null) (.cons "err" (.obj (.cons "value" (.val w) .nil)) .nil) ∧
    Enc ctx x w)

/-- A returned value: a JavaScript value, or an object with the record's field names and values. -/
def VRel (tab : Tab) (ctx : Ctx) (v : AValue) : Outcome → Prop
  -- An `i32` result is the JavaScript number of the same value (`Enc` has
  -- no `i32`: operands that read it assume unsigned values).
  | .ok w => Enc ctx v w ∨ ∃ x : I32, v = .signed x ∧ w = .num x.val
  | .record fs => (∃ id vs, v = .record id vs ∧ tab.names id = some (fs.map Prod.fst) ∧
      List.Forall₂ (fun p x => Enc ctx x p.2) fs vs) ∨
    -- `Some(x)` is a fresh `{ value: x }`.
    (∃ x w, v = .optSome x ∧ fs = [("value", w)] ∧ Enc ctx x w) ∨
    -- A payload enum is `{ $tag: "Variant", field: value, … }`.
    (∃ id vs vw w0, ∃ k : Nat, ∃ nm fl xs ws, v = .record id vs ∧ tab.views id = some vw ∧
      vs.head? = some w0 ∧ Enc ctx w0 (.num k) ∧ vw[k]? = some (nm, fl) ∧ pick vs fl = some xs ∧
      fs = ("$tag", .str nm) :: ws ∧ ws.map Prod.fst = fl.map Prod.fst ∧
      List.Forall₂ (fun p x => Enc ctx x p.2) ws xs)
  | .obj rv => RVRel tab ctx v (.obj rv) ∨ Packed ctx v rv
  -- A vector is a fresh dense array of its elements.
  | .dense fs => ∃ el vals, v = .vector el vals ∧ fs.map Prod.fst = (List.range vals.length).map toString ∧
      List.Forall₂ (fun p x => Enc ctx x p.2) fs vals
  | _ => False

/-- A loop step: `continue` is `next` with the new state, `done` is `exit` with a
state from which the done value reads back. -/
def SQ (ctx : Ctx) (JL : List Value) (k : Nat) (r : Ent) :
    ControlFlow (List AValue) AValue → Outcome → Prop
  | .cont xs, .next ws => xs.length = k ∧ List.Forall₂ (fun w x => Enc ctx x w) ws xs
  | .done y, .exit ws => ws.length = k ∧ EntRel ctx (JL ++ ws) r y
  | _, _ => False

theorem ev_max {P Q : Nat → Prop} (hp : Ev P) (hq : Ev Q) : Ev fun f => P f ∧ Q f := by
  obtain ⟨a, ha⟩ := hp; obtain ⟨b, hb⟩ := hq
  exact ⟨max a b, fun f h => ⟨ha f (by omega), hb f (by omega)⟩⟩

theorem ev_mono {P Q : Nat → Prop} (hp : Ev P) (h : ∀ f, P f → Q f) : Ev Q := by
  obtain ⟨a, ha⟩ := hp; exact ⟨a, fun f hf => h f (ha f hf)⟩

theorem sim_undef {α : Type} (lax : Bool) (Q : α → Outcome → Prop) (o : Nat → Outcome) :
    Sim lax Q (.fail .undef) o :=
  ⟨fun v h => by simp at h, fun e h c => by simp at h; exact absurd h.symm c.1⟩

section
variable {ctx : Ctx} {P : List AValue} {JL : List Value} {penv : List Ent} {env : List Ent} {L : List AValue}

theorem evalT_bind_at (f : Nat) (op : Op) (sa sb : SExpr) (j : Tree) :
    evalT { ctx with fuel := f } JL (.bind op sa sb j) =
      match checked op (evalE ctx JL sa) (evalE ctx JL sb) with
      | .ok v => evalT { ctx with fuel := f } (JL ++ [v]) j
      | .panic => .panic
      | _ => .stuck := by
  rw [evalT.eq_4]; simp only [evalE_fuel]
  cases checked op (evalE ctx JL sa) (evalE ctx JL sb) <;> rfl

theorem evalT_let_at (f : Nat) (e : SExpr) (j : Tree) :
    evalT { ctx with fuel := f } JL (.let_ e j) =
      match evalE ctx JL e with
      | some v => evalT { ctx with fuel := f } (JL ++ [v]) j
      | none => .stuck := by
  rw [evalT.eq_10]; simp only [evalE_fuel]
  cases evalE ctx JL e <;> rfl

set_option maxHeartbeats 800000 in
/-- Checked arithmetic. -/
theorem arith_out (calls : AeneasScalar.CallResolver) (hP : ParamsRel ctx JL penv P) (hL : LocalsRel ctx JL env L)
    (op : Op) (a b : AExpr) (sa sb : SExpr)
    (ha : eqc (readE penv env a) sa = true) (hb : eqc (readE penv env b) sb = true) :
    (∀ y, AeneasScalar.evalCalls calls P L (AeneasJsCoreRead.opTree op a b) = .ok y →
      ∃ w, checked op (evalE ctx JL sa) (evalE ctx JL sb) = .ok w ∧ Enc ctx y w ∧
        (op = .add → evalE ctx JL (.plus sa sb) = some w)) ∧
    (∀ e, AeneasScalar.evalCalls calls P L (AeneasJsCoreRead.opTree op a b) = .fail e → e ≠ .undef →
      (op = .add → e = .integerOverflow) ∧ checked op (evalE ctx JL sa) (evalE ctx JL sb) = .panic) := by
  have undef : ∀ e, (Result.fail Error.undef : Result AValue) = .fail e → e ≠ .undef → False := by
    intro e h ne; simp at h; exact ne h.symm
  cases hva : AeneasScalar.evalExpr P L a with
  | none =>
    cases op <;> simp only [AeneasJsCoreRead.opTree, AeneasScalar.evalCalls, hva] <;>
      exact ⟨fun y h => by simp at h, fun e h ne => (undef e h ne).elim⟩
  | some va =>
  cases hvb : AeneasScalar.evalExpr P L b with
  | none =>
    cases op <;> cases va <;> simp only [AeneasJsCoreRead.opTree, AeneasScalar.evalCalls, hva, hvb] <;>
      exact ⟨fun y h => by simp at h, fun e h ne => (undef e h ne).elim⟩
  | some vb =>
  obtain ⟨wa, ea, enca⟩ := readE_sound_c hP hL ha hva
  obtain ⟨wb, eb, encb⟩ := readE_sound_c hP hL hb hvb
  cases va <;> cases vb <;>
    (try (cases op <;> simp only [AeneasJsCoreRead.opTree, AeneasScalar.evalCalls, hva, hvb] <;>
      exact ⟨fun y h => by simp at h, fun e h ne => (undef e h ne).elim⟩))
  all_goals try exact False.elim enca
  rename_i x y
  simp [Enc] at enca encb; subst enca encb
  rw [ea, eb]
  have hb : 0 ≤ (x.val : Int) ∧ (x.val : Int) ≤ u32Max ∧ 0 ≤ (y.val : Int) ∧ (y.val : Int) ≤ u32Max :=
    ⟨by omega, u32_val_le x, by omega, u32_val_le y⟩
  cases op with
  | add =>
    simp only [AeneasJsCoreRead.opTree, AeneasScalar.evalCalls, hva, hvb]
    by_cases room : x.val + y.val ≤ U32.max
    · obtain ⟨z, hz, hzv⟩ := AeneasJsCoreSound.add_ok x y room
      have c : 0 ≤ Op.add.apply x.val y.val ∧ Op.add.apply x.val y.val ≤ u32Max := by
        simp only [Op.apply]; unfold u32Max; rw [AeneasJsCoreSound.u32_max] at room; omega
      refine ⟨fun v hv => ?_, fun e he _ => by simp [hz, Functor.map] at he⟩
      simp [hz, Functor.map] at hv; subst hv
      rw [AeneasJsCoreSound.checked_ok _ _ _ hb c]
      refine ⟨_, rfl, by simp [Enc, Op.apply, hzv], fun _ => ?_⟩
      simp only [evalE, ea, eb]
      have : (x.val : Int) + y.val ≤ u32Max := by simpa [Op.apply] using c.2
      simp [this, Op.apply]
    · have c : ¬ (0 ≤ Op.add.apply x.val y.val ∧ Op.add.apply x.val y.val ≤ u32Max) := by
        simp only [Op.apply]; unfold u32Max; rw [AeneasJsCoreSound.u32_max] at room; omega
      refine ⟨fun v hv => by simp [AeneasJsCoreSound.add_fail x y (by omega), Functor.map] at hv,
        fun e he _ => ⟨fun _ => ?_, AeneasJsCoreSound.checked_panic _ _ _ hb c⟩⟩
      simp [AeneasJsCoreSound.add_fail x y (by omega), Functor.map] at he; exact he.symm
  | sub =>
    simp only [AeneasJsCoreRead.opTree, AeneasScalar.evalCalls, hva, hvb]
    by_cases room : y.val ≤ x.val
    · obtain ⟨z, hz, hzv⟩ := AeneasJsCoreSound.sub_ok x y room
      have c : 0 ≤ Op.sub.apply x.val y.val ∧ Op.sub.apply x.val y.val ≤ u32Max := by
        simp only [Op.apply]; have := u32_val_le x; omega
      refine ⟨fun v hv => ?_, fun e he _ => by simp [hz, Functor.map] at he⟩
      simp [hz, Functor.map] at hv; subst hv
      rw [AeneasJsCoreSound.checked_ok _ _ _ hb c]
      exact ⟨_, rfl, by simp [Enc, Op.apply]; omega, fun h => by cases h⟩
    · have c : ¬ (0 ≤ Op.sub.apply x.val y.val ∧ Op.sub.apply x.val y.val ≤ u32Max) := by
        simp only [Op.apply]; omega
      refine ⟨fun v hv => by simp [AeneasJsCoreSound.sub_fail x y (by omega), Functor.map] at hv,
        fun e he _ => ⟨(fun h => by cases h), AeneasJsCoreSound.checked_panic _ _ _ hb c⟩⟩
  | div =>
    simp only [AeneasJsCoreRead.opTree, AeneasScalar.evalCalls, hva, hvb]
    by_cases room : y.val = 0
    · have c : ¬ (0 ≤ Op.div.apply x.val y.val ∧ Op.div.apply x.val y.val ≤ u32Max) := by
        simp [Op.apply, room]
      exact ⟨fun v hv => by simp [AeneasJsCoreSound.div_fail x y room, Functor.map] at hv,
        fun e he _ => ⟨(fun h => by cases h), AeneasJsCoreSound.checked_panic _ _ _ hb c⟩⟩
    · obtain ⟨z, hz, hzv⟩ := AeneasJsCoreSound.div_ok x y room
      have hy0 : (y.val : Int) ≠ 0 := by omega
      have c : 0 ≤ Op.div.apply x.val y.val ∧ Op.div.apply x.val y.val ≤ u32Max := by
        simp only [Op.apply, hy0, ite_false]
        exact ⟨Int.ediv_nonneg (by omega) (by omega), Int.le_trans (Int.ediv_le_self _ (by omega)) (u32_val_le x)⟩
      refine ⟨fun v hv => ?_, fun e he _ => by simp [hz, Functor.map] at he⟩
      simp [hz, Functor.map] at hv; subst hv
      rw [AeneasJsCoreSound.checked_ok _ _ _ hb c]
      exact ⟨_, rfl, by simp [Enc, Op.apply, room, hzv], fun h => by cases h⟩
  | rem =>
    simp only [AeneasJsCoreRead.opTree, AeneasScalar.evalCalls, hva, hvb]
    by_cases room : y.val = 0
    · have c : ¬ (0 ≤ Op.rem.apply x.val y.val ∧ Op.rem.apply x.val y.val ≤ u32Max) := by
        simp [Op.apply, room]
      exact ⟨fun v hv => by simp [AeneasJsCoreSound.rem_fail x y room, Functor.map] at hv,
        fun e he _ => ⟨(fun h => by cases h), AeneasJsCoreSound.checked_panic _ _ _ hb c⟩⟩
    · obtain ⟨z, hz, hzv⟩ := AeneasJsCoreSound.rem_ok x y room
      have hy0 : (y.val : Int) ≠ 0 := by omega
      have c : 0 ≤ Op.rem.apply x.val y.val ∧ Op.rem.apply x.val y.val ≤ u32Max := by
        simp only [Op.apply, hy0, ite_false]
        have := Int.emod_nonneg (x.val : Int) hy0
        have := Int.emod_lt_of_pos (x.val : Int) (by omega : (0 : Int) < y.val)
        have := u32_val_le y
        omega
      refine ⟨fun v hv => ?_, fun e he _ => by simp [hz, Functor.map] at he⟩
      simp [hz, Functor.map] at hv; subst hv
      rw [AeneasJsCoreSound.checked_ok _ _ _ hb c]
      exact ⟨_, rfl, by simp [Enc, Op.apply, room, hzv], fun h => by cases h⟩
  | mul =>
    simp only [AeneasJsCoreRead.opTree, AeneasScalar.evalCalls, hva, hvb]
    by_cases room : x.val * y.val ≤ U32.max
    · obtain ⟨z, hz, hzv⟩ := AeneasJsCoreSound.mul_ok x y room
      have c : 0 ≤ Op.mul.apply x.val y.val ∧ Op.mul.apply x.val y.val ≤ u32Max := by
        simp only [Op.apply]; unfold u32Max; rw [AeneasJsCoreSound.u32_max] at room
        exact ⟨Int.mul_nonneg (by omega) (by omega), by exact_mod_cast room⟩
      refine ⟨fun v hv => ?_, fun e he _ => by simp [hz, Functor.map] at he⟩
      simp [hz, Functor.map] at hv; subst hv
      rw [AeneasJsCoreSound.checked_ok _ _ _ hb c]
      exact ⟨_, rfl, by simp [Enc, Op.apply, hzv], fun h => by cases h⟩
    · have c : ¬ (0 ≤ Op.mul.apply x.val y.val ∧ Op.mul.apply x.val y.val ≤ u32Max) := by
        simp only [Op.apply]; unfold u32Max; rw [AeneasJsCoreSound.u32_max] at room
        intro ⟨_, h⟩; exact room (by exact_mod_cast h)
      refine ⟨fun v hv => by simp [AeneasJsCoreSound.mul_fail x y (by omega), Functor.map] at hv,
        fun e he _ => ⟨(fun h => by cases h), AeneasJsCoreSound.checked_panic _ _ _ hb c⟩⟩

end

section
variable {ctx : Ctx} {P : List AValue} {JL : List Value} {penv : List Ent} {env : List Ent} {L : List AValue}
variable {α : Type} {lax : Bool} {Q : α → Outcome → Prop}

/-- Sequencing: each Aeneas value of the first step is simulated by the rest. -/
theorem sim_seq {x : Result AValue} {g : AValue → Result α} {o : Nat → Outcome}
    (hok : ∀ y, x = .ok y → Sim lax Q (g y) o)
    (hfail : ∀ e, x = .fail e → Claim lax e → Ev fun f => o f = .panic) :
    Sim lax Q (do let y ← x; g y) o := by
  constructor
  · intro v hv
    obtain ⟨y, hx, hg⟩ := AeneasJsCoreSound.bind_eq_ok x g v hv
    exact (hok y hx).1 v hg
  · intro e he c
    rcases AeneasJsCoreSound.bind_eq_fail x g e he with hx | ⟨y, hx, hg⟩
    · exact hfail e hx c
    · exact (hok y hx).2 e hg c

theorem sim_ret (calls : AeneasScalar.CallResolver) (hP : ParamsRel ctx JL penv P) (hL : LocalsRel ctx JL env L)
    (e : AExpr) (r : Ent) (hr : readR penv env e = some r) (g : AValue → Result α) (o : Nat → Outcome)
    (hK : ∀ y, EntRel ctx JL r y → Sim lax Q (g y) o) :
    Sim lax Q (do let y ← AeneasScalar.evalCalls calls P L (.ret e); g y) o := by
  refine sim_seq (fun y hy => ?_) (fun e' he c => ?_)
  · simp only [AeneasScalar.evalCalls] at hy
    cases hv : AeneasScalar.evalExpr P L e <;> simp [hv] at hy
    subst hy
    exact hK _ (readR_sound ctx P JL penv env L hP hL e r hr _ hv)
  · simp only [AeneasScalar.evalCalls] at he
    cases hv : AeneasScalar.evalExpr P L e <;> simp [hv] at he
    exact absurd he.symm c.1

theorem sim_arith (calls : AeneasScalar.CallResolver) (hP : ParamsRel ctx JL penv P) (hL : LocalsRel ctx JL env L)
    (op : Op) (a b : AExpr) (sa sb : SExpr) (ha : eqc (readE penv env a) sa = true) (hb : eqc (readE penv env b) sb = true)
    (j : Tree) (g : AValue → Result α)
    (hK : ∀ y w, Enc ctx y w → Sim lax Q (g y) fun f => evalT { ctx with fuel := f } (JL ++ [w]) j) :
    Sim lax Q (do let y ← AeneasScalar.evalCalls calls P L (AeneasJsCoreRead.opTree op a b); g y)
      fun f => evalT { ctx with fuel := f } JL (.bind op sa sb j) := by
  have A := arith_out (ctx := ctx) calls hP hL op a b sa sb ha hb
  refine sim_seq (fun y hy => ?_) (fun e he c => ?_)
  · obtain ⟨w, hw, enc, -⟩ := A.1 y hy
    have := hK y w enc
    simp only [evalT_bind_at, hw]
    exact this
  · obtain ⟨-, hp⟩ := A.2 e he c.1
    exact ⟨0, fun f _ => by simp only [evalT_bind_at, hp]⟩

/-- `sa + sb` stays in range: `sa` is below `u32::MAX` and `sb` is one. -/
def NoOv (ctx : Ctx) (JL : List Value) (sa sb : SExpr) : Prop :=
  ∃ n : Nat, evalE ctx JL sa = some (.num n) ∧ (n : Int) < u32Max ∧ evalE ctx JL sb = some (.num 1)

theorem sim_plus (calls : AeneasScalar.CallResolver) (hP : ParamsRel ctx JL penv P) (hL : LocalsRel ctx JL env L)
    (a b : AExpr) (sa sb : SExpr) (ha : eqc (readE penv env a) sa = true) (hb : eqc (readE penv env b) sb = true)
    (hno : lax = true ∨ NoOv ctx JL sa sb)
    (j : Tree) (g : AValue → Result α)
    (hK : ∀ y w, Enc ctx y w → Sim lax Q (g y) fun f => evalT { ctx with fuel := f } (JL ++ [w]) j) :
    Sim lax Q (do let y ← AeneasScalar.evalCalls calls P L (.add a b); g y)
      fun f => evalT { ctx with fuel := f } JL (.let_ (.plus sa sb) j) := by
  have A := arith_out (ctx := ctx) calls hP hL .add a b sa sb ha hb
  refine sim_seq (fun y hy => ?_) (fun e he c => ?_)
  · obtain ⟨w, -, enc, hw⟩ := A.1 y (by simpa [AeneasJsCoreRead.opTree] using hy)
    have := hK y w enc
    simp only [evalT_let_at, hw rfl]
    exact this
  · obtain ⟨ho, hp⟩ := A.2 e (by simpa [AeneasJsCoreRead.opTree] using he) c.1
    rcases hno with hlax | ⟨n, hn, hlt, h1⟩
    · exact absurd (ho rfl) (c.2.2 hlax)
    · rw [hn, h1] at hp
      simp only [checked, Op.apply] at hp
      have c1 : (0:Int) ≤ n ∧ (n:Int) ≤ u32Max ∧ (0:Int) ≤ 1 ∧ (1:Int) ≤ u32Max := by
        unfold u32Max at *; omega
      have c2 : (0:Int) ≤ n + 1 ∧ (n:Int) + 1 ≤ u32Max := by unfold u32Max at *; omega
      simp [c1, c2] at hp

theorem eval_byte_guard {q : Nat} {si : SExpr} {bytes : List Nat} {index : Nat}
    (hb : bytesOf ctx q = some bytes) (hlen : (bytes.length : Int) ≤ u32Max)
    (hi : evalE ctx JL si = some (.num index)) (f : Nat) (j : Tree) :
    evalT { ctx with fuel := f } JL (.branch (.atom (.lessEq (.byteLen q) si)) .panic j) =
      if bytes.length ≤ index then .panic else evalT { ctx with fuel := f } JL j := by
  rw [evalT.eq_3, evalE_fuel, Cond.expr, evalE.eq_7, evalE.eq_13, hb, hi]
  by_cases h : bytes.length ≤ index <;> simp [hlen, compareNum, h, evalT]

/-- Loop bodies retain their original comparison direction. For the pure
    scalar observations of JsCore, the two tests have identical outcomes.
    This theorem does not reorder live JavaScript property reads. -/
theorem eval_guard_ge (ctx : Ctx) (locals : List Value) (a b : SExpr) (yes no : Tree) :
    evalT ctx locals (.branch (.atom (.greaterEq a b)) yes no) =
    evalT ctx locals (.branch (.atom (.lessEq b a)) yes no) := by
  have flip (x y : Option Value) :
      compareNum (fun i j => decide (i ≥ j)) x y = compareNum (fun i j => decide (i ≤ j)) y x := by
    cases x with
    | none => cases y <;> simp [compareNum]
    | some v =>
      cases y with
      | none => cases v <;> rfl
      | some w => cases v <;> cases w <;> rfl
  rw [evalT.eq_3, evalT.eq_3, Cond.expr, Cond.expr, evalE.eq_8, evalE.eq_7, flip]

def byteRead (guarded : Bool) (q : Nat) (si : SExpr) (j : Tree) : Tree :=
  let read := Tree.let_ (.byteAt q si) j
  if guarded then .branch (.atom (.lessEq (.byteLen q) si)) .panic read else read

theorem sim_byte (guarded : Bool) (calls : AeneasScalar.CallResolver) (hP : ParamsRel ctx JL penv P) (hL : LocalsRel ctx JL env L)
    (p q : Nat) (hq : penv[p]? = some (.scalar (.param q))) (i : AExpr) (si : SExpr) (hi : eqc (readE penv env i) si = true)
    (j : Tree) (g : AValue → Result α)
    (hK : ∀ y w, Enc ctx y w → Sim lax Q (g y) fun f => evalT { ctx with fuel := f } (JL ++ [w]) j) :
    Sim lax Q (do let y ← AeneasScalar.evalCalls calls P L (.byteSliceGet (.param p) i); g y)
      fun f => evalT { ctx with fuel := f } JL (byteRead guarded q si j) := by
  simp only [AeneasScalar.evalCalls, AeneasScalar.evalExpr]
  cases hpp : P[p]? with
  | none => simp only [bind_tc_fail]; exact sim_undef _ _ _
  | some pv =>
  cases hvi : AeneasScalar.evalExpr P L i with
  | none => cases pv <;> simp only [bind_tc_fail] <;> exact sim_undef _ _ _
  | some vi =>
  cases pv <;> cases vi <;> (try (simp only [bind_tc_fail]; exact sim_undef _ _ _))
  rename_i sl ix
  obtain ⟨w, hw, a, rfl, ha, hlen⟩ := hP p _ _ hpp hq
  simp only [evalE] at hw
  obtain ⟨wi, ewi, enci⟩ := readE_sound_c hP hL hi hvi
  simp [Enc] at enci
  obtain ⟨rfl, -⟩ := enci
  simp only [Slice.index_usize, Slice.getElem?_Usize_eq]
  cases hx : sl.val[ix.val]? with
  | none =>
    simp only [bind_tc_fail]
    exact ⟨fun v hv => by simp at hv, fun e he c => by simp at he; exact absurd he.symm c.2.1⟩
  | some x =>
    simp only [bind_tc_ok, Functor.map, pure_tc_eq]
    have hb : (List.map (·.val) sl.val)[ix.val]? = some x.val := by simp [hx]
    have hx255 : x.val ≤ 255 := by have := x.hBounds; simp [U8.size] at this; omega
    have ev : evalE ctx JL (.byteAt q si) = some (.num x.val) := by
      rw [evalE.eq_14]
      simp [bytesOf, hw, ha, ewi, hb, hx255]
    have hb' : bytesOf ctx q = some (sl.val.map (·.val)) := by simp [bytesOf, hw, ha]
    have room : ¬ (sl.val.map (·.val)).length ≤ ix.val := by
      have := List.getElem?_eq_some_iff.mp hx
      simp only [List.length_map]
      exact Nat.not_le.mpr this.choose
    have bound : ((sl.val.map (·.val)).length : Int) ≤ u32Max := by simpa using hlen
    have guard := eval_byte_guard hb' bound ewi
    cases guarded <;> simp only [byteRead, Bool.false_eq_true, ite_false, ite_true, guard,
      room, evalT_let_at, ev] <;> exact hK (.byte x) (.num x.val) rfl

end

/-! ## Loops -/

theorem iterate_next {s a : List Value → Outcome} {c : Nat} {vs vs' : List Value} (h : s vs = .next vs') :
    iterate s a (c + 1) vs = iterate s a c vs' := by simp [iterate, h]

theorem iterate_exit {s a : List Value → Outcome} {c : Nat} {vs vs' : List Value} (h : s vs = .exit vs') :
    iterate s a (c + 1) vs = a vs' := by simp [iterate, h]

theorem iterate_panic {s a : List Value → Outcome} {c : Nat} {vs : List Value} (h : s vs = .panic) :
    iterate s a (c + 1) vs = .panic := by simp [iterate, h]

/-- A state of Aeneas values and the JavaScript state that encodes it. -/
def StRel (ctx : Ctx) (ws : List Value) (xs : List AValue) : Prop := List.Forall₂ (fun w x => Enc ctx x w) ws xs

/-- **Loops.** If every step of an Aeneas loop is simulated by the JavaScript loop
body, from every pair of related states, then the whole loop is: a returned
value is an exit from a state that reads it back, and a claimed failure a panic. -/
theorem sim_loop {ctx : Ctx} {lax : Bool} {JL : List Value} {k : Nat} {r : Ent} {body' : Tree}
    (stepA : List AValue → Result (ControlFlow (List AValue) AValue))
    (hS : ∀ xs ws, xs.length = k → StRel ctx ws xs →
      Sim lax (SQ ctx JL k r) (stepA xs) fun f => evalT { ctx with fuel := f } (JL ++ ws) body') :
    ∀ xs ws, xs.length = k → StRel ctx ws xs →
      (∀ y, loop stepA xs = .ok y → ∃ ws', ws'.length = k ∧ EntRel ctx (JL ++ ws') r y ∧
        Ev2 fun f c => ∀ aft, iterate (fun vs => evalT { ctx with fuel := f } (JL ++ vs) body') aft c ws = aft ws') ∧
      (∀ e, loop stepA xs = .fail e → Claim lax e →
        Ev2 fun f c => ∀ aft, iterate (fun vs => evalT { ctx with fuel := f } (JL ++ vs) body') aft c ws = .panic) := by
  let step (f : Nat) (vs : List Value) := evalT { ctx with fuel := f } (JL ++ vs) body'
  let Inv (xs : List AValue) : Prop := xs.length = k ∧ ∃ ws, StRel ctx ws xs
  let Q (xs : List AValue) (y : AValue) : Prop := ∀ ws, StRel ctx ws xs → ∃ ws', ws'.length = k ∧
    EntRel ctx (JL ++ ws') r y ∧ Ev2 fun f c => ∀ aft, iterate (step f) aft c ws = aft ws'
  let R (xs : List AValue) (e : Error) : Prop := Claim lax e → ∀ ws, StRel ctx ws xs →
    Ev2 fun f c => ∀ aft, iterate (step f) aft c ws = .panic
  have main := AeneasLoop.loop_pc Inv R Q stepA (by
    intro x ⟨hlen, ws0, hws0⟩
    refine AeneasLoop.pc_of _ (fun cf hcf => ?_) (fun e he => ?_)
    · cases cf with
      | cont x' =>
        have next_of : ∀ ws, StRel ctx ws x → ∃ ws1, x'.length = k ∧ StRel ctx ws1 x' ∧
            Ev fun f => step f ws = .next ws1 := by
          intro ws hws
          obtain ⟨o0, hq, hev⟩ := (hS x ws hlen hws).1 _ hcf
          cases o0 <;> simp [SQ] at hq
          rename_i ws1
          exact ⟨ws1, hq.1, hq.2, hev⟩
        obtain ⟨ws1, hl1, hr1, -⟩ := next_of ws0 hws0
        refine ⟨⟨hl1, ws1, hr1⟩, fun e hR c ws hws => ?_, fun y hQ ws hws => ?_⟩
        · obtain ⟨ws1, -, hr1, f1, hf1⟩ := next_of ws hws
          obtain ⟨f2, hf2⟩ := hR c ws1 hr1
          refine ⟨max f1 f2 + 1, fun f c hf hc aft => ?_⟩
          obtain ⟨c', rfl⟩ : ∃ c', c = c' + 1 := ⟨c - 1, by omega⟩
          rw [iterate_next (hf1 f (by omega))]
          exact hf2 f c' (by omega) (by omega) aft
        · obtain ⟨ws1, -, hr1, f1, hf1⟩ := next_of ws hws
          obtain ⟨ws', hl', he', f2, hf2⟩ := hQ ws1 hr1
          refine ⟨ws', hl', he', max f1 f2 + 1, fun f c hf hc aft => ?_⟩
          obtain ⟨c', rfl⟩ : ∃ c', c = c' + 1 := ⟨c - 1, by omega⟩
          rw [iterate_next (hf1 f (by omega))]
          exact hf2 f c' (by omega) (by omega) aft
      | done y =>
        intro ws hws
        obtain ⟨o0, hq, f1, hf1⟩ := (hS x ws hlen hws).1 _ hcf
        cases o0 <;> simp [SQ] at hq
        rename_i ws'
        refine ⟨ws', hq.1, hq.2, f1 + 1, fun f c hf hc aft => ?_⟩
        obtain ⟨c', rfl⟩ : ∃ c', c = c' + 1 := ⟨c - 1, by omega⟩
        exact iterate_exit (hf1 f (by omega))
    · intro c ws hws
      obtain ⟨f1, hf1⟩ := (hS x ws hlen hws).2 e he c
      refine ⟨f1 + 1, fun f c hf hc aft => ?_⟩
      obtain ⟨c', rfl⟩ : ∃ c', c = c' + 1 := ⟨c - 1, by omega⟩
      exact iterate_panic (hf1 f (by omega)))
  intro xs ws hlen hws
  have pc := main xs ⟨hlen, ws, hws⟩
  exact ⟨fun y hy => AeneasLoop.pc_ok pc hy ws hws, fun e he c => AeneasLoop.pc_fail pc he c ws hws⟩

/-! ## Loop state, exits and returned values -/

section
variable {ctx : Ctx}

theorem forall2_evalAll {JL : List Value} :
    ∀ {ss : List SExpr} {xs : List AValue}, List.Forall₂ (Den ctx JL) ss xs →
      ∃ ws, evalAll ctx JL ss = some ws ∧ StRel ctx ws xs
  | [], [], .nil => ⟨[], rfl, .nil⟩
  | _ :: _, _ :: _, .cons ⟨w, hw, e⟩ t => by
    obtain ⟨ws, hws, r⟩ := forall2_evalAll t
    exact ⟨w :: ws, by simp [evalAll, hw, hws, Bind.bind, Option.bind, Pure.pure], .cons e r⟩

theorem stateVars_getElem? (base k i : Nat) :
    (stateVars base k)[i]? = if i < k then some (.local (base + i)) else none := by
  simp only [stateVars, List.getElem?_map]
  split
  · rename_i h; rw [List.getElem?_range h]; rfl
  · rename_i h; rw [List.getElem?_eq_none (by simp; omega)]; rfl

theorem stateEnv_length (base k : Nat) : (stateEnv base k).length = k := by simp [stateEnv, stateVars]

theorem localsRel_state {JL : List Value} {env : List Ent} {L : List AValue} (hL : LocalsRel ctx JL env L)
    {ws : List Value} {xs : List AValue} (hs : StRel ctx ws xs) :
    LocalsRel ctx (JL ++ ws) (env ++ stateEnv JL.length xs.length) (L ++ xs) := by
  refine ⟨by simp [hL.1, stateEnv_length], fun i v e hv he => ?_⟩
  by_cases hi : i < L.length
  · rw [List.getElem?_append_left hi] at hv
    rw [List.getElem?_append_left (by rw [hL.1]; exact hi)] at he
    exact entRel_append ws (hL.2 i v e hv he)
  · rw [List.getElem?_append_right (by omega)] at hv
    rw [List.getElem?_append_right (by rw [hL.1]; omega), hL.1] at he
    have hj : i - L.length < xs.length := (List.getElem?_eq_some_iff.mp hv).1
    simp only [stateEnv, List.getElem?_map, stateVars_getElem?, hj, ite_true, Option.map_some,
      Option.some.injEq] at he
    subst he
    obtain ⟨hlen, hall⟩ := List.forall₂_iff_get.mp hs
    have hw : i - L.length < ws.length := by omega
    have := hall (i - L.length) hw (by omega)
    simp only [List.get_eq_getElem] at this
    rw [(List.getElem?_eq_some_iff.mp hv).2] at this
    refine ⟨ws[i - L.length], ?_, this⟩
    simp only [evalE]
    rw [List.getElem?_append_right (by omega)]
    simp [hw]

theorem evalAll_stateVars (JL ws X : List Value) :
    evalAll ctx (JL ++ ws ++ X) (stateVars JL.length ws.length) = some ws := by
  have h : ∀ (i : Nat) (rest : List Value), i + rest.length = ws.length → ws.drop i = rest →
      evalAll ctx (JL ++ ws ++ X) ((List.range' i rest.length).map fun j => SExpr.local (JL.length + j)) = some rest := by
    intro i rest
    induction rest generalizing i with
    | nil => intro _ _; rfl
    | cons w rest ih =>
      intro hl hd
      have hi : i < ws.length := by simp at hl; omega
      have hwi : ws[i] = w := by
        have := congrArg List.head? hd
        simp [List.head?_drop, hi] at this; exact this
      simp only [List.length_cons, List.range'_succ, List.map_cons, evalAll]
      have e1 : evalE ctx (JL ++ ws ++ X) (.local (JL.length + i)) = some w := by
        simp only [evalE, List.append_assoc]
        rw [List.getElem?_append_right (by omega)]
        simp [List.getElem?_append_left hi, hwi, List.getElem?_eq_getElem hi]
      rw [e1, ih (i + 1) (by simp at hl; omega) (by rw [← List.drop_drop, hd]; rfl)]
      rfl
  have := h 0 ws (by simp) (by simp)
  simpa [stateVars, List.range_eq_range'] using this

/-- The loop may replace its first slot with a computed value on exit.
The remaining slots are read from the head in the original order. -/
theorem evalAll_exit {JL X ws : List Value} {s : SExpr} {y : AValue}
    (pos : 0 < ws.length) (d : Den ctx (JL ++ ws ++ X) s y) :
    ∃ out : List Value, out.length = ws.length ∧
      EntRel ctx (JL ++ out) (.scalar (.local JL.length)) y ∧
      evalAll ctx (JL ++ ws ++ X) (s :: (stateVars JL.length ws.length).tail) = some out := by
  obtain ⟨v, hv, enc⟩ := d
  cases ws with
  | nil => contradiction
  | cons w ws =>
    refine ⟨v :: ws, rfl, ⟨v, ?_, enc⟩, ?_⟩
    · simp only [evalE]
      rw [List.getElem?_append_right (by omega)]; simp
    · have prior := evalAll_stateVars (ctx := ctx) JL (w :: ws) X
      cases he : stateVars JL.length (w :: ws).length with
      | nil => rw [he] at prior; simp [evalAll] at prior
      | cons e rest =>
        rw [he] at prior
        simp only [evalAll] at prior
        cases hh : evalE ctx (JL ++ w :: ws ++ X) e <;> rw [hh] at prior
        · contradiction
        cases ht : evalAll ctx (JL ++ w :: ws ++ X) rest <;> rw [ht] at prior
        · contradiction
        simp [Bind.bind, Option.bind, Pure.pure] at prior
        simp only [List.tail_cons, evalAll, hv, ht, prior.2]
        rfl

/-- An exit whose state reads back the done value. -/
theorem exit_entRel {JL ws X : List Value} {r : Ent} {y : AValue} (hb : r.below (JL.length + ws.length) = true)
    (h : EntRel ctx (JL ++ ws ++ X) r y) : EntRel ctx (JL ++ ws) r y :=
  entRel_prefix X (by simpa using hb) h

theorem fields_rel {JL : List Value} :
    ∀ (fs : List (Name × SExpr)) (vs : List AValue), List.Forall₂ (Den ctx JL) (fs.map Prod.snd) vs →
      ∃ out, evalFieldsE ctx JL fs = some out ∧ out.map Prod.fst = fs.map Prod.fst ∧
        List.Forall₂ (fun p x => Enc ctx x p.2) out vs
  | [], [], .nil => ⟨[], rfl, rfl, .nil⟩
  | (k, s) :: fs, _ :: vs, .cons ⟨w, hw, e⟩ t => by
    obtain ⟨out, ho, hn, hr⟩ := fields_rel fs vs t
    exact ⟨(k, w) :: out, by simp [evalFieldsE, hw, ho, Bind.bind, Option.bind, Pure.pure], by simp [hn],
      .cons e hr⟩

mutual
theorem nOk_sound (tab : Tab) {JL : List Value} {r : NRec} {e : RExpr} (hr : nOk tab r e = true)
    {y : AValue} (h : NRel ctx JL r y) : ∃ rv, evalRE ctx JL e = some rv ∧ RVRel tab ctx y rv := by
  match r, e, hr, h with
  | .val s, .val s', hr, h =>
    simp only [nOk, beq_iff_eq] at hr
    obtain ⟨w, hw, e⟩ := den_same (a := s) (b := s') (fun ps lv => by rw [← canon_eval ps lv s, hr, canon_eval]) h
    exact ⟨.val w, by simp [evalRE, hw], e⟩
  | .node id fs, .obj rf, hr, ⟨vs, hv, hf⟩ =>
    simp only [nOk, Bool.and_eq_true, beq_iff_eq] at hr
    obtain ⟨rvs, h1, h2, h3⟩ := nsOk_sound tab hr.2 hf
    exact ⟨.obj rvs, by simp [evalRE, h1], id, vs, hv, by rw [hr.1, h2], h3⟩
  | .val _, .obj _, hr, _ => simp [nOk] at hr
  | .node .., .val _, hr, _ => simp [nOk] at hr
theorem nsOk_sound (tab : Tab) {JL : List Value} {r : NRecs} {e : RFields} (hr : nsOk tab r e = true)
    {ys : List AValue} (h : NsRel ctx JL r ys) :
    ∃ rvs, evalRF ctx JL e = some rvs ∧ rvKeys rvs = rfKeys e ∧ RVsRel tab ctx ys rvs := by
  match r, e, hr, h with
  | .nil, .nil, _, h =>
    simp only [NsRel] at h; subst h
    exact ⟨.nil, rfl, rfl, trivial⟩
  | .cons x xs, .cons k e rest, hr, ⟨v, vs', hv, hx, hrest⟩ =>
    simp only [nsOk, Bool.and_eq_true] at hr
    obtain ⟨rv, e1, r1⟩ := nOk_sound tab hr.1 hx
    obtain ⟨rvs, e2, k2, r2⟩ := nsOk_sound tab hr.2 hrest
    subst hv
    exact ⟨.cons k rv rvs, by simp [evalRF, e1, e2, Bind.bind, Option.bind, Pure.pure], by simp [rvKeys, rfKeys, k2],
      r1, r2⟩
  | .nil, .cons .., hr, _ => simp [nsOk] at hr
  | .cons .., .nil, hr, _ => simp [nsOk] at hr
end

theorem forall2_getElem? {α β : Type} {R : α → β → Prop} : ∀ {xs : List α} {ys : List β} (i : Nat) {a : α},
    List.Forall₂ R xs ys → xs[i]? = some a → ∃ b, ys[i]? = some b ∧ R a b
  | _ :: _, _ :: _, 0, a, .cons r _, h => by simp at h; subst h; exact ⟨_, rfl, r⟩
  | _ :: _, _ :: _, i + 1, a, .cons _ t, h => by
    simp only [List.getElem?_cons_succ] at h ⊢; exact forall2_getElem? i t h
  | [], [], _, _, .nil, h => by simp at h

theorem pick_rel {α β : Type} {R : α → β → Prop} {xs : List α} {ys : List β} (hr : List.Forall₂ R xs ys) :
    ∀ (fl : List (Name × Nat)) {zs : List α}, pick xs fl = some zs →
      ∃ bs, pick ys fl = some bs ∧ List.Forall₂ R zs bs
  | [], zs, h => by simp only [pick, Option.some.injEq] at h; subst h; exact ⟨[], rfl, .nil⟩
  | q :: fl, zs, h => by
    simp only [pick] at h
    split at h
    · rename_i a zs' ha hp
      simp only [Option.some.injEq] at h; subst h
      obtain ⟨b, hb, r⟩ := forall2_getElem? q.2 hr ha
      obtain ⟨bs, hbs, rs⟩ := pick_rel hr fl hp
      exact ⟨b :: bs, by simp [pick, hb, hbs], .cons r rs⟩
    · cases h

theorem payOk_sound (tab : Tab) {JL : List Value} {id : Nat} {ss : List SExpr} {fs : List (Name × SExpr)}
    (hr : payOk tab id ss fs = true) {vs : List AValue} (hf : List.Forall₂ (Den ctx JL) ss vs) :
    ∃ out, evalFieldsE ctx JL fs = some out ∧ VRel tab ctx (.record id vs) (.record out) := by
  match fs, hr with
  | (key, .str nm') :: rest, hr =>
    simp only [payOk] at hr
    split at hr
    · rename_i vw k hv hk
      split at hr
      · rename_i nm fl hnm
        split at hr
        · rename_i sl hsl
          simp only [Bool.and_eq_true, beq_iff_eq] at hr
          obtain ⟨⟨⟨hkey, hnm⟩, hkeys⟩, hc⟩ := hr
          subst hkey hnm
          cases ss with
          | nil => simp at hk
          | cons t ss' =>
            simp only [List.head?_cons, Option.map_some, Option.some.injEq] at hk
            cases hf with
            | cons d0 hf' =>
              rename_i v0 vs'
              obtain ⟨w0, hw0, e0⟩ := d0
              have hw : w0 = .num k := by
                rw [← canon_eval, hk] at hw0; simp only [evalE] at hw0
                split at hw0
                · exact (Option.some.inj hw0).symm
                · cases hw0
              subst hw
              obtain ⟨xs, hxs, hrel⟩ := pick_rel (List.Forall₂.cons ⟨_, hw0, e0⟩ hf') fl hsl
              have hd : List.Forall₂ (Den ctx JL) (rest.map Prod.snd) xs :=
                forall2_same (sameE_of_canon hc.symm) hrel
              obtain ⟨out, ho, hn, hrel'⟩ := fields_rel rest xs hd
              refine ⟨("$tag", .str nm') :: out, ?_, .inr (.inr ⟨id, v0 :: vs', vw, v0, k, nm', fl, xs, out,
                rfl, hv, rfl, e0, hnm, hxs, rfl, by rw [hn, hkeys], hrel'⟩)⟩
              simp [evalFieldsE, evalE, ho, Bind.bind, Option.bind, Pure.pure]
        · cases hr
      · cases hr
    · cases hr

theorem retOk_sound (tab : Tab) {JL : List Value} {r : Ent} {j : Tree} (hr : retOk tab r j = true)
    {y : AValue} (h : EntRel ctx JL r y) :
    ∃ o0, VRel tab ctx y o0 ∧ ∀ f, evalT { ctx with fuel := f } JL j = o0 := by
  cases r <;> cases j <;> simp only [retOk, beq_iff_eq, Bool.and_eq_true, Bool.or_eq_true, reduceCtorEq] at hr
  · rename_i s s'
    obtain ⟨w, hw, e⟩ := den_same (a := s) (b := s') (fun ps lv => by rw [← folded_canon_eval ps lv s, hr, folded_canon_eval]) h
    exact ⟨.ok w, .inl e, fun f => by rw [evalT.eq_1, evalE_fuel, hw]⟩
  · rename_i id ss fs
    obtain ⟨vs, rfl, hf⟩ := h
    rcases hr with ⟨hn, hc⟩ | hp
    · obtain ⟨out, ho, hnames, hrel⟩ := fields_rel fs vs (forall2_same (sameE_of_canon hc) hf)
      refine ⟨.record out, .inl ⟨id, vs, rfl, by rw [hn, hnames], hrel⟩, fun f => ?_⟩
      rw [evalT.eq_9, evalFieldsE_fuel, ho]
    · obtain ⟨out, ho, hv⟩ := payOk_sound tab hp hf
      exact ⟨.record out, hv, fun f => by rw [evalT.eq_9, evalFieldsE_fuel, ho]⟩
  · rename_i s'
    simp only [EntRel] at h; subst h
    refine ⟨.ok .null, by simp [VRel, Enc], fun f => ?_⟩
    rw [evalT.eq_1, evalE_fuel, ← canon_eval, hr]; rfl
  · rename_i s fs
    obtain ⟨x, rfl, hx⟩ := h
    match fs, hr with
    | [(k, s')], hr =>
      simp only [List.cons.injEq, and_true, Bool.and_eq_true, beq_iff_eq] at hr
      obtain ⟨rfl, hc⟩ := hr
      obtain ⟨w, hw, e⟩ := den_same (a := s) (b := s') (fun ps lv => by rw [← canon_eval ps lv s, hc, canon_eval]) hx
      refine ⟨.record [("value", w)], .inr (.inl ⟨x, w, rfl, rfl, e⟩), fun f => ?_⟩
      rw [evalT.eq_9, evalFieldsE_fuel]
      simp [evalFieldsE, hw, Bind.bind, Option.bind, Pure.pure]
  · rename_i r fs
    obtain ⟨rv, hrv, hrel⟩ := nOk_sound tab (e := .obj fs) hr h
    cases rv with
    | val w => simp [evalRE] at hrv
    | obj rvs =>
      simp only [evalRE, Option.map_eq_some_iff, RVal.obj.injEq, exists_eq_right] at hrv
      refine ⟨.obj rvs, .inl hrel, fun f => ?_⟩
      rw [evalT.eq_11, evalRF_fuel, hrv]
  · rename_i s fs
    obtain ⟨x, rfl, hx⟩ := h
    unfold okPacked at hr
    split at hr
    · rename_i k1 k2 s' k3 n
      simp only [Bool.and_eq_true, beq_iff_eq] at hr
      obtain ⟨⟨⟨⟨rfl, rfl⟩, rfl⟩, hc⟩, hn⟩ := hr
      obtain ⟨w, hw, e⟩ := den_same (a := s) (b := s') (fun ps lv => by rw [← canon_eval ps lv s, hc, canon_eval]) hx
      have hnull : evalE ctx JL n = some .null := by rw [← canon_eval, hn]; rfl
      refine ⟨.obj (.cons "ok" (.obj (.cons "value" (.val w) .nil)) (.cons "err" (.val .null) .nil)),
        .inr (.inl ⟨x, w, rfl, rfl, e⟩), fun f => ?_⟩
      rw [evalT.eq_11, evalRF_fuel]
      simp [evalRF, evalRE, hw, hnull, Bind.bind, Option.bind, Pure.pure]
    · simp at hr
  · rename_i s fs
    obtain ⟨x, rfl, hx⟩ := h
    unfold errPacked at hr
    split at hr
    · rename_i k1 n k3 k2 s'
      simp only [Bool.and_eq_true, beq_iff_eq] at hr
      obtain ⟨⟨⟨⟨rfl, rfl⟩, rfl⟩, hc⟩, hn⟩ := hr
      obtain ⟨w, hw, e⟩ := den_same (a := s) (b := s') (fun ps lv => by rw [← canon_eval ps lv s, hc, canon_eval]) hx
      have hnull : evalE ctx JL n = some .null := by rw [← canon_eval, hn]; rfl
      refine ⟨.obj (.cons "ok" (.val .null) (.cons "err" (.obj (.cons "value" (.val w) .nil)) .nil)),
        .inr (.inr ⟨x, w, rfl, rfl, e⟩), fun f => ?_⟩
      rw [evalT.eq_11, evalRF_fuel]
      simp [evalRF, evalRE, hw, hnull, Bind.bind, Option.bind, Pure.pure]
    · simp at hr

end

/-! ## Entering and leaving a loop -/

/-- What a whole loop gives: a returned value is an exit from a state that reads
it back, and a claimed failure a panic. -/
def LoopOut (ctx : Ctx) (lax : Bool) (JL : List Value) (k : Nat) (r : Ent) (init' : List SExpr) (body' : Tree)
    (m : Result AValue) : Prop :=
  (∀ y, m = .ok y → ∃ vs0 ws', evalAll ctx JL init' = some vs0 ∧ ws'.length = k ∧ EntRel ctx (JL ++ ws') r y ∧
    Ev2 fun f c => ∀ aft, iterate (fun vs => evalT { ctx with fuel := f } (JL ++ vs) body') aft c vs0 = aft ws') ∧
  (∀ e, m = .fail e → Claim lax e → ∃ vs0, evalAll ctx JL init' = some vs0 ∧
    Ev2 fun f c => ∀ aft, iterate (fun vs => evalT { ctx with fuel := f } (JL ++ vs) body') aft c vs0 = .panic)

theorem readEs_length {penv : List Ent} {env : List Ent} :
    ∀ {es : List AExpr} {ss : List SExpr}, readEs penv env es = some ss → ss.length = es.length
  | [], ss, h => by simp [readEs] at h; subst h; rfl
  | e :: es, ss, h => by
    simp only [readEs, List.mapM_cons, Bind.bind, Option.bind] at h
    cases he : readE penv env e <;> simp [he] at h
    cases hes : es.mapM (readE penv env) <;> simp [hes, Pure.pure] at h
    subst h
    simp [readEs_length (es := es) hes]

theorem loopHead_spec {penv : List Ent} {env : List Ent} {n : Nat} {init : List AExpr}
    {body : AeneasScalar.LoopStep} {init' : List SExpr} {r : Ent} (h : loopHead penv env n init body init' = some r) :
    eqcs (readEs penv env init) init' = true ∧ r.below (n + init.length) = true := by
  unfold loopHead at h
  split at h
  · rename_i hr
    split at h
    · split at h
      · simp at h; subst h; exact ⟨hr, by assumption⟩
      · simp at h
    · simp at h
  · simp at h

section
variable {ctx : Ctx} {lax : Bool} {α : Type} {Q : α → Outcome → Prop}

theorem loop_entry (calls : AeneasScalar.CallResolver) {P : List AValue} {JL : List Value} {penv : List Ent}
    {env : List Ent} {L : List AValue} (hP : ParamsRel ctx JL penv P)
    {init : List AExpr} {body : AeneasScalar.LoopStep} {init' : List SExpr} {body' : Tree} {r : Ent}
    (hread : eqcs (readEs penv env init) init' = true) (hL : LocalsRel ctx JL env L)
    (hS : ∀ xs ws, xs.length = init.length → StRel ctx ws xs →
      Sim lax (SQ ctx JL init.length r) (AeneasScalar.evalStepCalls calls P (L ++ xs) body)
        fun f => evalT { ctx with fuel := f } (JL ++ ws) body')
    (ty : AeneasScalar.Scalar) (sts : List AeneasScalar.Scalar) :
    LoopOut ctx lax JL init.length r init' body' (AeneasScalar.evalCalls calls P L (.loop ty sts init body)) := by
  simp only [AeneasScalar.evalCalls]
  cases hxs : AeneasScalar.evalArguments P L init with
  | none => exact ⟨fun y h => by simp at h, fun e h c => by simp at h; exact absurd h.symm c.1⟩
  | some xs0 =>
    have F := readEs_sound_c hP hL hread hxs
    obtain ⟨vs0, hev, hst⟩ := forall2_evalAll F
    have hlen : xs0.length = init.length := by
      obtain ⟨s0, h0, hl0⟩ := eqcs_length hread
      rw [← F.length_eq, ← hl0, readEs_length h0]
    have := sim_loop (stepA := fun st => AeneasScalar.evalStepCalls calls P (L ++ st) body) hS xs0 vs0 hlen hst
    exact ⟨fun y hy => by
        obtain ⟨ws', h1, h2, h3⟩ := this.1 y hy
        exact ⟨vs0, ws', hev, h1, h2, h3⟩,
      fun e he c => ⟨vs0, hev, this.2 e he c⟩⟩

theorem evalT_loop_at (JL : List Value) (f : Nat) (init' : List SExpr) (body' after : Tree) :
    evalT { ctx with fuel := f } JL (.loop init' body' after) =
      match evalAll ctx JL init' with
      | some vs => iterate (fun vs => evalT { ctx with fuel := f } (JL ++ vs) body')
          (fun vs => evalT { ctx with fuel := f } (JL ++ vs) after) f vs
      | none => .stuck := by
  rw [evalT.eq_6]; simp only [evalAll_fuel]
  cases evalAll ctx JL init' <;> rfl

theorem evalT_tailBind (c : Ctx) (L : List Value) (j : Tree) :
    evalT c L (tailBind L.length j) = evalT c L j := by
  cases j with
  | arith op a b =>
    simp only [tailBind, evalT]
    have hc : ∀ x y, (∃ v, checked op x y = .ok v) ∨ checked op x y = .panic ∨ checked op x y = .stuck := by
      intro x y
      unfold checked
      split
      · split
        · split
          · exact .inl ⟨_, rfl⟩
          · exact .inr (.inl rfl)
        · exact .inr (.inr rfl)
      · split
        · split
          · exact .inl ⟨_, rfl⟩
          · exact .inr (.inl rfl)
        · exact .inr (.inr rfl)
      · exact .inr (.inr rfl)
    rcases hc (evalE c L a) (evalE c L b) with ⟨v, hv⟩ | hv | hv <;> rw [hv] <;> simp [evalE]
  | _ => rfl


theorem tbOr_spec {L : List Value} {p : Tree → Bool} {j : Tree} (h : tbOr L.length p j = true) :
    ∃ j0, p j0 = true ∧ ∀ c, evalT c L j0 = evalT c L j := by
  simp only [tbOr, Bool.or_eq_true] at h
  rcases h with h | h
  · exact ⟨j, h, fun _ => rfl⟩
  · exact ⟨_, h, fun c => evalT_tailBind c L j⟩

theorem sim_congr_ev {x : Result α} {o1 o2 : Nat → Outcome} (h : Sim lax Q x o1) (he : Ev fun f => o2 f = o1 f) :
    Sim lax Q x o2 := by
  refine ⟨fun v hv => ?_, fun e hx c => ?_⟩
  · obtain ⟨o0, q, ev⟩ := h.1 v hv
    exact ⟨o0, q, ev_mono (ev_max ev he) fun f ⟨a, b⟩ => b.trans a⟩
  · exact ev_mono (ev_max (h.2 e hx c) he) fun f ⟨a, b⟩ => b.trans a

/-- A loop bound to the next Aeneas local, then the rest as the JavaScript `after`. -/
theorem sim_after {JL : List Value} {k : Nat} {r : Ent} {init' : List SExpr} {body' after : Tree}
    {m : Result AValue} {g : AValue → Result α} (hm : LoopOut ctx lax JL k r init' body' m)
    (hK : ∀ y ws', ws'.length = k → EntRel ctx (JL ++ ws') r y →
      Sim lax Q (g y) fun f => evalT { ctx with fuel := f } (JL ++ ws') after) :
    Sim lax Q (do let y ← m; g y) fun f => evalT { ctx with fuel := f } JL (.loop init' body' after) := by
  refine sim_seq (fun y hy => ?_) (fun e he c => ?_)
  · obtain ⟨vs0, ws', hev, hl, hr, f1, hf1⟩ := hm.1 y hy
    refine sim_congr_ev (hK y ws' hl hr) ⟨f1, fun f hf => ?_⟩
    show evalT _ _ _ = _
    rw [evalT_loop_at, hev]
    exact hf1 f f hf hf _
  · obtain ⟨vs0, hev, f1, hf1⟩ := hm.2 e he c
    exact ⟨f1, fun f hf => by show evalT _ _ _ = _; rw [evalT_loop_at, hev]; exact hf1 f f hf hf _⟩

/-- A loop that is the whole result. -/
theorem sim_tail {JL : List Value} {k : Nat} {r : Ent} {init' : List SExpr} {body' after : Tree}
    {m : Result AValue} {Q' : AValue → Outcome → Prop} (hm : LoopOut ctx lax JL k r init' body' m)
    (hK : ∀ y ws', ws'.length = k → EntRel ctx (JL ++ ws') r y →
      ∃ o0, Q' y o0 ∧ ∀ f, evalT { ctx with fuel := f } (JL ++ ws') after = o0) :
    Sim lax Q' m fun f => evalT { ctx with fuel := f } JL (.loop init' body' after) := by
  refine ⟨fun y hy => ?_, fun e he c => ?_⟩
  · obtain ⟨vs0, ws', hev, hl, hr, f1, hf1⟩ := hm.1 y hy
    obtain ⟨o0, q, ho⟩ := hK y ws' hl hr
    exact ⟨o0, q, f1, fun f hf => by show evalT _ _ _ = _; rw [evalT_loop_at, hev]; dsimp only; rw [hf1 f f hf hf, ho]⟩
  · obtain ⟨vs0, hev, f1, hf1⟩ := hm.2 e he c
    exact ⟨f1, fun f hf => by show evalT _ _ _ = _; rw [evalT_loop_at, hev]; exact hf1 f f hf hf _⟩

end

/-! ## The checker is sound -/

/-- What an inlined callee check promises. -/
def CalSound (ctx : Ctx) (lax : Bool) (calls : AeneasScalar.CallResolver) (cal : Callee) : Prop :=
  ∀ penv' n f init' body' r k, cal penv' n f init' body' = some (r, k) →
    ∀ (JL : List Value) vs, JL.length = n → ParamsRel ctx JL penv' vs →
      LoopOut ctx lax JL k r init' body' (calls f vs)

theorem paramsRel_of_forall2 {ctx : Ctx} {JL : List Value} {ss : List Ent} {vs : List AValue}
    (h : List.Forall₂ (EntRel ctx JL) ss vs) : ParamsRel ctx JL ss vs := by
  intro i v s hv hs
  obtain ⟨_, hall⟩ := List.forall₂_iff_get.mp h
  have hi := (List.getElem?_eq_some_iff.mp hs)
  have hv' := (List.getElem?_eq_some_iff.mp hv)
  have := hall i hi.1 hv'.1
  simp only [List.get_eq_getElem] at this
  rw [hi.2, hv'.2] at this
  exact this

theorem branch_cond {ctx : Ctx} {P : List AValue} {JL : List Value} {penv : List Ent} {env : List Ent}
    {L : List AValue} (hP : ParamsRel ctx JL penv P) (hL : LocalsRel ctx JL env L)
    {c : AeneasScalar.Condition} {c' : Cond} (hc : chkC penv env c c' = true) {b : Bool}
    (hb : AeneasScalar.evalCondition P L c = some b) : evalE ctx JL c'.expr = some (.bool b) := by
  simp only [chkC] at hc
  obtain ⟨w, hw, e⟩ := readE_sound_c hP hL hc
    (AeneasJsCoreSound.condExpr_eval P L c b hb)
  simp [Enc] at e; subst e; exact hw

theorem litC_sound {ctx : Ctx} {P : List AValue} {JL : List Value} {penv : List Ent} {env : List Ent}
    {L : List AValue} (hP : ParamsRel ctx JL penv P) (hL : LocalsRel ctx JL env L)
    {c : AeneasScalar.Condition} {b b' : Bool} (hl : litC penv env c = some b')
    (hb : AeneasScalar.evalCondition P L c = some b) : b = b' := by
  simp only [litC, Option.bind_eq_some_iff] at hl
  obtain ⟨s, hs, hlit⟩ := hl
  have hc : chkC penv env c (.atom s) = true := by simp [chkC, eqc, hs, Cond.expr]
  have e1 := branch_cond hP hL hc hb
  simp only [Cond.expr] at e1
  have e2 := litBool_eval hlit e1
  simpa using e2

theorem evalT_branch_at {ctx : Ctx} {JL : List Value} (f : Nat) (c : Cond) (y n : Tree) {b : Bool}
    (h : evalE ctx JL c.expr = some (.bool b)) :
    evalT { ctx with fuel := f } JL (.branch c y n) =
      if b then evalT { ctx with fuel := f } JL y else evalT { ctx with fuel := f } JL n := by
  rw [evalT.eq_3, evalE_fuel, h]; cases b <;> rfl

/-- Every expression in `fs` is a number below `u32::MAX`. -/
def Facts (ctx : Ctx) (JL : List Value) (fs : List SExpr) : Prop :=
  ∀ s ∈ fs, ∃ n : Nat, evalE ctx JL s = some (.num n) ∧ (n : Int) < u32Max

theorem facts_append {ctx : Ctx} {JL : List Value} {fs : List SExpr} (X : List Value) (h : Facts ctx JL fs) :
    Facts ctx (JL ++ X) fs := fun s hs => by
  obtain ⟨n, hn, hl⟩ := h s hs
  exact ⟨n, AeneasJsCoreRead.evalE_append ctx JL X s _ hn, hl⟩

theorem facts_nil (ctx : Ctx) (JL : List Value) : Facts ctx JL [] := fun _ h => by simp at h

/-- Dropping branches that cannot be taken changes nothing. -/
theorem skipJ_eval {ctx : Ctx} {JL : List Value} {fs : List SExpr} (hF : Facts ctx JL fs) (f : Nat) (j : Tree) :
    evalT { ctx with fuel := f } JL (skipJ fs j) = evalT { ctx with fuel := f } JL j := by
  fun_induction skipJ fs j with
  | case1 y n ih => rw [ih, evalT.eq_3]; simp [Cond.expr, evalE]
  | case2 s m n' hc ih =>
    rw [ih, evalT.eq_3]
    simp only [Bool.and_eq_true, beq_iff_eq, List.contains_iff_mem] at hc
    obtain ⟨hm, hs⟩ := hc
    obtain ⟨x, hx, hlt⟩ := hF s hs
    subst hm
    have hu : ((u32Max.toNat : Nat) : Int) = u32Max := by unfold u32Max; decide
    have h0 : (0 : Int) ≤ u32Max := by unfold u32Max; decide
    have hge : ¬ (u32Max ≤ (x : Int)) := by omega
    simp [Cond.expr, evalE, evalE_fuel, hx, hu, h0, compareNum, hge]
  | case3 => rfl
  | case4 => rfl

theorem sim_skip {α : Type} {lax : Bool} {Q : α → Outcome → Prop} {r : Result α} {ctx : Ctx}
    {JL : List Value} {fs : List SExpr} {j : Tree} (hF : Facts ctx JL fs)
    (h : Sim lax Q r fun f => evalT { ctx with fuel := f } JL (skipJ fs j)) :
    Sim lax Q r fun f => evalT { ctx with fuel := f } JL j := by
  have e : (fun f => evalT { ctx with fuel := f } JL (skipJ fs j)) = (fun f => evalT { ctx with fuel := f } JL j) :=
    funext fun f => skipJ_eval hF f j
  rw [e] at h; exact h

theorem num_bound {ctx : Ctx} {JL : List Value} {s : SExpr} {v : AValue} {m : Nat} (d : Den ctx JL s v)
    (hm : numOf v = some m) : (m : Int) ≤ u32Max := by
  obtain ⟨w, -, e⟩ := d
  cases v <;> simp [numOf] at hm <;> subst hm
  · exact u32_val_le _
  · rename_i x; have := x.hBounds; unfold u32Max; simp [U8.size, UScalarTy.numBits] at this ⊢; omega
  · exact e.2

theorem facts_branch {ctx : Ctx} {P : List AValue} {JL : List Value} {penv : List Ent} {env : List Ent}
    {L : List AValue} (hP : ParamsRel ctx JL penv P) (hL : LocalsRel ctx JL env L)
    {c : AeneasScalar.Condition} {c' : Cond} (hc : chkC penv env c c' = true)
    (hb : AeneasScalar.evalCondition P L c = some true) {fs : List SExpr} (hF : Facts ctx JL fs) :
    Facts ctx JL (newFacts penv env c ++ fs) := by
  intro s hs
  rw [List.mem_append] at hs
  rcases hs with hs | hs
  swap; · exact hF s hs
  have he := AeneasJsCoreSound.condExpr_eval P L c true hb
  simp only [chkC] at hc
  obtain ⟨s0, h0, -⟩ := eqc_spec hc
  cases c with
  | atom e => simp [newFacts] at hs
  | less a b =>
    simp only [newFacts] at hs
    simp only [AeneasJsCoreSound.condExpr] at he h0
    cases ha : readE penv env a <;> simp only [ha, Option.toList_none, Option.toList_some, List.not_mem_nil,
      List.mem_singleton] at hs
    subst hs
    cases hbb : readE penv env b <;> simp [readE, ha, hbb, Bind.bind, Option.bind] at h0
    obtain ⟨va, vb, n, m, hva, hvb, hn, hm, hr⟩ := less_cases
      (AeneasJsCoreRead.excludes_signed (readE_sound ctx P JL penv env L hP hL a _ ha)) he
    simp only [AeneasScalar.Value.boolean.injEq] at hr
    have hlt : n < m := by simpa using hr.symm
    obtain ⟨w, hw, e⟩ := readE_sound ctx P JL penv env L hP hL a _ ha va hva
    have := num_bound (readE_sound ctx P JL penv env L hP hL b _ hbb vb hvb) hm
    exact ⟨n, by rw [hw, enc_num e hn], by omega⟩
  | greater a b =>
    simp only [newFacts] at hs
    simp only [AeneasJsCoreSound.condExpr] at he h0
    obtain ⟨va, vb, n, m, hva, hvb, hn, hm, hr⟩ := greater_cases he
    simp only [AeneasScalar.Value.boolean.injEq] at hr
    have hlt : m < n := by simpa using hr.symm
    cases hbb : readE penv env b <;> simp only [hbb, Option.toList_none, Option.toList_some, List.not_mem_nil,
      List.mem_singleton] at hs
    subst hs
    cases ha : readE penv env a <;> simp [readE, ha, hbb, Bind.bind, Option.bind] at h0
    obtain ⟨w, hw, e⟩ := readE_sound ctx P JL penv env L hP hL b _ hbb vb hvb
    have := num_bound (readE_sound ctx P JL penv env L hP hL a _ ha va hva) hn
    exact ⟨m, by rw [hw, enc_num e hm], by omega⟩

section
variable (tab : Tab) (calls : AeneasScalar.CallResolver) (ctx : Ctx) (cal : Callee)

theorem chkB_ret_sound {α : Type} {Q : α → Outcome → Prop} (e : AExpr) (penv : List Ent)
    (env : List Ent) (JL : List Value) (P L : List AValue) (j : Tree) (K : List Ent → Nat → Tree → Bool)
    (g : AValue → Result α) (fs : List SExpr) (h : chkB tab cal penv fs env JL.length (.ret e) j K = true)
    (hP : ParamsRel ctx JL penv P) (hL : LocalsRel ctx JL env L)
    (hK : ∀ env' X j' y, K env' (JL ++ X).length j' = true → LocalsRel ctx (JL ++ X) env' (L ++ [y]) →
      Sim tab.lax Q (g y) fun f => evalT { ctx with fuel := f } (JL ++ X) j') :
    Sim tab.lax Q (do let y ← AeneasScalar.evalCalls calls P L (.ret e); g y) fun f => evalT { ctx with fuel := f } JL j := by
    simp only [chkB] at h
    cases hr : readR penv env e <;> simp only [hr, Bool.false_eq_true] at h
    rename_i r
    refine sim_ret calls hP hL e r hr g _ fun y hy => ?_
    have := hK (env ++ [r]) [] j y (by simpa using h) (by simpa using localsRel_push hL hy)
    simpa using this

/-- The displayed texts of `format!` arguments, as JavaScript strings. -/
theorem fmt_rel {P : List AValue} {JL : List Value} {penv env : List Ent} {L : List AValue}
    (hP : ParamsRel ctx JL penv P) (hL : LocalsRel ctx JL env L) :
    ∀ (args : List AExpr) (ss : List SExpr) (texts : List String), readEs penv env args = some ss →
      AeneasScalar.formatTexts (args.map (AeneasScalar.evalExpr P L)) = some texts →
      List.Forall₂ (fun s t => evalE ctx JL s = some (.str t)) ss texts
  | [], ss, texts, hs, ht => by
    simp [readEs] at hs; simp [AeneasScalar.formatTexts] at ht; subst hs ht; exact .nil
  | e :: es, ss, texts, hs, ht => by
    simp only [readEs, List.mapM_cons, Bind.bind, Option.bind] at hs
    cases he : readE penv env e <;> simp [he] at hs
    cases hes : es.mapM (readE penv env) <;> simp [hes] at hs
    subst hs
    simp only [List.map_cons] at ht
    cases hv : AeneasScalar.evalExpr P L e with
    | none => simp [hv, AeneasScalar.formatTexts] at ht
    | some v =>
      cases v <;> simp [hv, AeneasScalar.formatTexts] at ht
      rename_i t
      cases hrest : AeneasScalar.formatTexts (es.map (AeneasScalar.evalExpr P L)) <;> simp [hrest] at ht
      subst ht
      obtain ⟨w, hw, hw'⟩ := readE_sound ctx P JL penv env L hP hL e _ he _ hv
      simp only [Enc] at hw'; subst hw'
      exact .cons hw (fmt_rel hP hL es _ _ hes hrest)

/-- A displayed `format!` argument binds JavaScript `"" + x`; no code runs. -/
theorem chkB_text_sound {α : Type} {Q : α → Outcome → Prop} (op : AeneasScalar.TextOp) (a : AExpr) (penv : List Ent)
    (env : List Ent) (JL : List Value) (P L : List AValue) (j : Tree) (K : List Ent → Nat → Tree → Bool)
    (g : AValue → Result α) (fs : List SExpr) (h : chkB tab cal penv fs env JL.length (.text op a) j K = true)
    (hP : ParamsRel ctx JL penv P) (hL : LocalsRel ctx JL env L)
    (hK : ∀ env' X j' y, K env' (JL ++ X).length j' = true → LocalsRel ctx (JL ++ X) env' (L ++ [y]) →
      Sim tab.lax Q (g y) fun f => evalT { ctx with fuel := f } (JL ++ X) j') :
    Sim tab.lax Q (do let y ← AeneasScalar.evalCalls calls P L (.text op a); g y) fun f => evalT { ctx with fuel := f } JL j := by
  have key : ∃ s, K (env ++ [.scalar (.concat (.str "") s)]) JL.length j = true ∧
      (∀ y, AeneasScalar.evalCalls calls P L (.text op a) = .ok y → Den ctx JL (.concat (.str "") s) y) ∧
      (∀ e, AeneasScalar.evalCalls calls P L (.text op a) = .fail e → e = .undef) := by
    simp only [AeneasScalar.evalCalls]
    cases op <;> try (simp [chkB] at h; done)
    · rename_i signed
      cases signed
      · simp only [chkB] at h
        cases ha : readE penv env a <;> simp only [ha, Bool.false_eq_true] at h
        rename_i s
        refine ⟨s, h, fun y hy => ?_, fun e he => ?_⟩
        · cases hv : AeneasScalar.evalExpr P L a <;> simp [hv, AeneasScalar.evalText] at hy
          rename_i v
          obtain ⟨w, hw, he⟩ := readE_sound ctx P JL penv env L hP hL a s ha v hv
          cases v <;> simp [AeneasScalar.evalText, pure] at hy
          rename_i x
          simp only [Enc] at he; subst he hy
          have hx : (x.val : Int).natAbs ≤ 9007199254740992 := by have := x.hmax; simp [U32.max] at this ⊢; omega
          refine ⟨.str (AeneasDecimal.text x.val), ?_, rfl⟩
          simp only [evalE, hw, binary, hx, ite_true, JsCore.intDecimal, AeneasDecimal.text]
          simp
        · cases hv : AeneasScalar.evalExpr P L a <;> simp [hv, AeneasScalar.evalText] at he
          · exact he.symm
          rename_i v
          cases v <;> simp [AeneasScalar.evalText, pure] at he <;> exact he.symm
      · simp only [chkB] at h
        cases ha : signedParam? penv a <;> simp only [ha, Bool.false_eq_true] at h
        rename_i s
        refine ⟨s, h, fun y hy => ?_, fun e he => ?_⟩
        · cases hv : AeneasScalar.evalExpr P L a <;> simp [hv, AeneasScalar.evalText] at hy
          rename_i v
          obtain ⟨x, rfl, hw⟩ := signedParam_sound hP ha hv
          simp [AeneasScalar.evalText, pure] at hy
          subst hy
          have hx : (x.val : Int).natAbs ≤ 9007199254740992 := by
            have h1 := x.hmin; have h2 := x.hmax; simp [I32.min, I32.max] at h1 h2 ⊢; omega
          refine ⟨.str (AeneasDecimal.text x.val), ?_, rfl⟩
          simp only [evalE, hw, binary, hx, ite_true, JsCore.intDecimal, AeneasDecimal.text]
          simp
        · cases hv : AeneasScalar.evalExpr P L a <;> simp [hv, AeneasScalar.evalText] at he
          · exact he.symm
          rename_i v
          cases v <;> simp [AeneasScalar.evalText, pure] at he <;> exact he.symm
    · simp only [chkB] at h
      cases ha : readE penv env a <;> simp only [ha, Bool.false_eq_true] at h
      rename_i s
      refine ⟨s, h, fun y hy => ?_, fun e he => ?_⟩
      · cases hv : AeneasScalar.evalExpr P L a <;> simp [hv, AeneasScalar.evalText] at hy
        rename_i v
        obtain ⟨w, hw, he⟩ := readE_sound ctx P JL penv env L hP hL a s ha v hv
        cases v <;> simp [AeneasScalar.evalText, pure] at hy
        rename_i b
        simp only [Enc] at he; subst he hy
        exact ⟨.str (toString b), by simp [evalE, hw, binary], rfl⟩
      · cases hv : AeneasScalar.evalExpr P L a <;> simp [hv, AeneasScalar.evalText] at he
        · exact he.symm
        rename_i v
        cases v <;> simp [AeneasScalar.evalText, pure] at he <;> exact he.symm
    · simp only [chkB] at h
      cases ha : textParam? penv a <;> simp only [ha, Bool.false_eq_true] at h
      rename_i s
      refine ⟨s, h, fun y hy => ?_, fun e he => ?_⟩
      · cases hv : AeneasScalar.evalExpr P L a <;> simp [hv, AeneasScalar.evalText] at hy
        rename_i v
        obtain ⟨view, rfl, -, hw⟩ := textParam_sound hP ha hv
        simp [AeneasScalar.evalText, pure] at hy
        subst hy
        exact ⟨.str _, by simp [evalE, hw, binary], rfl⟩
      · cases hv : AeneasScalar.evalExpr P L a <;> simp [hv, AeneasScalar.evalText] at he
        · exact he.symm
        rename_i v
        cases v <;> simp [AeneasScalar.evalText, pure] at he <;> exact he.symm
  obtain ⟨s, hk, hok, hfail⟩ := key
  refine sim_seq (fun y hy => ?_) (fun e he c => absurd (hfail e he) c.1)
  have := hK (env ++ [.scalar (.concat (.str "") s)]) [] j y (by simpa using hk)
    (by simpa using localsRel_push hL (show EntRel ctx JL (.scalar (.concat (.str "") s)) y from hok y hy))
  simpa using this

/-- `format!`: the template applied to the displayed arguments is the
left-nested JavaScript `+` that `fmtGo` builds; no code runs. -/
theorem chkB_format_sound {α : Type} {Q : α → Outcome → Prop} (tpl : List Nat) (args : List AExpr) (penv : List Ent)
    (env : List Ent) (JL : List Value) (P L : List AValue) (j : Tree) (K : List Ent → Nat → Tree → Bool)
    (g : AValue → Result α) (fs : List SExpr) (h : chkB tab cal penv fs env JL.length (.format tpl args) j K = true)
    (hP : ParamsRel ctx JL penv P) (hL : LocalsRel ctx JL env L)
    (hK : ∀ env' X j' y, K env' (JL ++ X).length j' = true → LocalsRel ctx (JL ++ X) env' (L ++ [y]) →
      Sim tab.lax Q (g y) fun f => evalT { ctx with fuel := f } (JL ++ X) j') :
    Sim tab.lax Q (do let y ← AeneasScalar.evalCalls calls P L (.format tpl args); g y) fun f => evalT { ctx with fuel := f } JL j := by
  simp only [chkB] at h
  cases hr : readEs penv env args <;> simp only [hr, Bool.false_eq_true] at h
  rename_i ss
  cases hf : fmtGo tpl 0 [] ss none <;> simp only [hf, Bool.false_eq_true] at h
  rename_i e
  have run : ∀ texts, AeneasScalar.formatTexts (args.map (AeneasScalar.evalExpr P L)) = some texts →
      ∃ out, AeneasFormat.run tpl texts = .ok out ∧ evalE ctx JL e = some (.str out) := by
    intro texts ht
    obtain ⟨out, ho, he⟩ := fmtGo_sound tpl 0 [] ss texts none "" e hf (fmt_rel ctx hP hL args ss texts hr ht) rfl
    exact ⟨out, by simp [AeneasFormat.run, AeneasFormat.interp, ho], by simpa using he⟩
  simp only [AeneasScalar.evalCalls, AeneasScalar.evalFormat]
  cases ht : AeneasScalar.formatTexts (args.map (AeneasScalar.evalExpr P L)) with
  | none =>
    exact sim_seq (fun y hy => by simp at hy) (fun e' he' c => by simp at he'; exact absurd he'.symm c.1)
  | some texts =>
    obtain ⟨out, ho, he⟩ := run texts ht
    simp only [ho]
    refine sim_seq (fun y hy => ?_) (fun e' he' c => by simp [pure] at he')
    simp [pure] at hy
    subst hy
    have := hK (env ++ [.scalar e]) [] j (.string out) (by simpa using h)
      (by simpa using localsRel_push hL (show EntRel ctx JL (.scalar e) (.string out) from ⟨.str out, he, rfl⟩))
    simpa using this

theorem arith_eq_bind (ps : Ctx) (JL : List Value) (op : Op) (a b : SExpr) :
    evalT ps JL (.arith op a b) = evalT ps JL (.bind op a b (.ret (.local JL.length))) := by
  rw [evalT.eq_2, evalT.eq_4]
  cases h : checked op (evalE ps JL a) (evalE ps JL b)
  all_goals first
    | (simp [evalT.eq_1, evalE]; done)
    | (simp only [checked] at h; split at h <;> (try split at h) <;> (try split at h) <;> simp at h)

theorem chkB_add_sound {α : Type} {Q : α → Outcome → Prop} (a b : AExpr) (penv : List Ent)
    (env : List Ent) (JL : List Value) (P L : List AValue) (j : Tree) (K : List Ent → Nat → Tree → Bool)
    (g : AValue → Result α) (fs : List SExpr) (h : chkB tab cal penv fs env JL.length (.add a b) j K = true)
    (hP : ParamsRel ctx JL penv P) (hL : LocalsRel ctx JL env L) (hF : Facts ctx JL fs)
    (hK : ∀ env' X j' y, K env' (JL ++ X).length j' = true → LocalsRel ctx (JL ++ X) env' (L ++ [y]) →
      Sim tab.lax Q (g y) fun f => evalT { ctx with fuel := f } (JL ++ X) j') :
    Sim tab.lax Q (do let y ← AeneasScalar.evalCalls calls P L (.add a b); g y) fun f => evalT { ctx with fuel := f } JL j := by
    revert h
    cases j
    all_goals try (intro h; simp [chkB] at h; done)
    case bind op sa sb j' =>
      cases op
      case sub => intro h; simp [chkB] at h
      case div => intro h; simp [chkB] at h
      case rem => intro h; simp [chkB] at h
      case mul => intro h; simp [chkB] at h
      case add =>
      intro h
      simp only [chkB, Bool.and_eq_true, beq_iff_eq] at h
      obtain ⟨⟨ha, hb⟩, hk⟩ := h
      have := sim_arith (Q := Q) (lax := tab.lax) calls hP hL .add a b sa sb ha hb j' g (fun y w enc =>
        hK _ [w] j' y (by simpa using hk) (localsRel_push (localsRel_append [w] hL) (show EntRel ctx (JL ++ [w]) (.scalar (.local JL.length)) y from ⟨w, by simp [evalE], enc⟩)))
      simpa [AeneasJsCoreRead.opTree] using this
    case arith op sa sb =>
      cases op
      case sub => intro h; simp [chkB] at h
      case div => intro h; simp [chkB] at h
      case rem => intro h; simp [chkB] at h
      case mul => intro h; simp [chkB] at h
      case add =>
      intro h
      simp only [chkB, Bool.and_eq_true, beq_iff_eq] at h
      obtain ⟨⟨ha, hb⟩, hk⟩ := h
      have := sim_arith (Q := Q) (lax := tab.lax) calls hP hL .add a b sa sb ha hb (.ret (.local JL.length)) g
        (fun y w enc => hK _ [w] _ y (by simpa using hk) (localsRel_push (localsRel_append [w] hL)
          (show EntRel ctx (JL ++ [w]) (.scalar (.local JL.length)) y from ⟨w, by simp [evalE], enc⟩)))
      refine sim_congr_ev (by simpa [AeneasJsCoreRead.opTree] using this) ⟨0, fun f _ => ?_⟩
      exact arith_eq_bind _ _ _ _ _
    case let_ e j' =>
      cases e
      all_goals try (intro h; simp [chkB] at h; done)
      case plus sa sb =>
      intro h
      simp only [chkB, Bool.and_eq_true, Bool.or_eq_true] at h
      obtain ⟨⟨⟨hlax, ha⟩, hb⟩, hk⟩ := h
      have hno : tab.lax = true ∨ NoOv ctx JL sa sb := by
        rcases hlax with hl | hp
        · exact .inl hl
        · right
          simp only [plusOk, Bool.and_eq_true, beq_iff_eq] at hp
          obtain ⟨hb1, hm⟩ := hp
          cases ha0 : readE penv env a <;> simp only [ha0, Bool.false_eq_true] at hm
          rename_i s0
          have hs0 : s0 ∈ fs := by simpa using hm
          obtain ⟨n, hn, hlt⟩ := hF s0 hs0
          obtain ⟨sa0, hsa0, hsa⟩ := eqc_spec ha
          rw [ha0, Option.some.injEq] at hsa0; subst hsa0
          obtain ⟨sb0, hsb0, hsb⟩ := eqc_spec hb
          rw [hb1, Option.some.injEq] at hsb0; subst hsb0
          exact ⟨n, by rw [← hsa]; exact hn, hlt, by rw [← hsb]; simp [evalE, u32Max]⟩
      exact sim_plus (Q := Q) calls hP hL a b sa sb ha hb hno j' g (fun y w enc =>
        hK _ [w] j' y (by simpa using hk) (localsRel_push (localsRel_append [w] hL) (show EntRel ctx (JL ++ [w]) (.scalar (.local JL.length)) y from ⟨w, by simp [evalE], enc⟩)))

theorem chkB_sub_sound {α : Type} {Q : α → Outcome → Prop} (a b : AExpr) (penv : List Ent)
    (env : List Ent) (JL : List Value) (P L : List AValue) (j : Tree) (K : List Ent → Nat → Tree → Bool)
    (g : AValue → Result α) (fs : List SExpr) (h : chkB tab cal penv fs env JL.length (.sub a b) j K = true)
    (hP : ParamsRel ctx JL penv P) (hL : LocalsRel ctx JL env L)
    (hK : ∀ env' X j' y, K env' (JL ++ X).length j' = true → LocalsRel ctx (JL ++ X) env' (L ++ [y]) →
      Sim tab.lax Q (g y) fun f => evalT { ctx with fuel := f } (JL ++ X) j') :
    Sim tab.lax Q (do let y ← AeneasScalar.evalCalls calls P L (.sub a b); g y) fun f => evalT { ctx with fuel := f } JL j := by
    revert h
    cases j
    all_goals try (intro h; simp [chkB] at h; done)
    case arith op sa sb =>
      cases op
      case add => intro h; simp [chkB] at h
      case div => intro h; simp [chkB] at h
      case rem => intro h; simp [chkB] at h
      case mul => intro h; simp [chkB] at h
      case sub =>
      intro h
      simp only [chkB, Bool.and_eq_true, beq_iff_eq] at h
      obtain ⟨⟨ha, hb⟩, hk⟩ := h
      have := sim_arith (Q := Q) (lax := tab.lax) calls hP hL .sub a b sa sb ha hb (.ret (.local JL.length)) g
        (fun y w enc => hK _ [w] _ y (by simpa using hk) (localsRel_push (localsRel_append [w] hL)
          (show EntRel ctx (JL ++ [w]) (.scalar (.local JL.length)) y from ⟨w, by simp [evalE], enc⟩)))
      refine sim_congr_ev (by simpa [AeneasJsCoreRead.opTree] using this) ⟨0, fun f _ => ?_⟩
      exact arith_eq_bind _ _ _ _ _
    case bind op sa sb j' =>
    cases op
    case add => intro h; simp [chkB] at h
    case div => intro h; simp [chkB] at h
    case rem => intro h; simp [chkB] at h
    case mul => intro h; simp [chkB] at h
    case sub =>
    intro h
    simp only [chkB, Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨⟨ha, hb⟩, hk⟩ := h
    have := sim_arith (Q := Q) (lax := tab.lax) calls hP hL .sub a b sa sb ha hb j' g (fun y w enc =>
      hK _ [w] j' y (by simpa using hk) (localsRel_push (localsRel_append [w] hL) (show EntRel ctx (JL ++ [w]) (.scalar (.local JL.length)) y from ⟨w, by simp [evalE], enc⟩)))
    simpa [AeneasJsCoreRead.opTree] using this

/-- Division and remainder bound to the next local. -/
theorem chkB_divrem_sound {α : Type} {Q : α → Outcome → Prop} (op : Op) (hop : op = .div ∨ op = .rem ∨ op = .mul)
    (a b : AExpr) (penv : List Ent)
    (env : List Ent) (JL : List Value) (P L : List AValue) (j : Tree) (K : List Ent → Nat → Tree → Bool)
    (g : AValue → Result α) (fs : List SExpr)
    (h : chkB tab cal penv fs env JL.length (AeneasJsCoreRead.opTree op a b) j K = true)
    (hP : ParamsRel ctx JL penv P) (hL : LocalsRel ctx JL env L)
    (hK : ∀ env' X j' y, K env' (JL ++ X).length j' = true → LocalsRel ctx (JL ++ X) env' (L ++ [y]) →
      Sim tab.lax Q (g y) fun f => evalT { ctx with fuel := f } (JL ++ X) j') :
    Sim tab.lax Q (do let y ← AeneasScalar.evalCalls calls P L (AeneasJsCoreRead.opTree op a b); g y)
      fun f => evalT { ctx with fuel := f } JL j := by
  revert h
  cases j
  all_goals try (rcases hop with rfl | rfl | rfl <;> intro h <;> simp [AeneasJsCoreRead.opTree, chkB] at h <;> done)
  case bind op' sa sb j' =>
  intro h
  have hop' : op' = op ∧ eqc (readE penv env a) sa = true ∧ eqc (readE penv env b) sb = true ∧
      K (env ++ [.scalar (.local JL.length)]) (JL.length + 1) j' = true := by
    rcases hop with rfl | rfl | rfl <;> cases op' <;> simp_all [AeneasJsCoreRead.opTree, chkB]
  obtain ⟨rfl, ha, hb, hk⟩ := hop'
  exact sim_arith (Q := Q) (lax := tab.lax) calls hP hL op' a b sa sb ha hb j' g (fun y w enc =>
    hK _ [w] j' y (by simpa using hk) (localsRel_push (localsRel_append [w] hL) (show EntRel ctx (JL ++ [w]) (.scalar (.local JL.length)) y from ⟨w, by simp [evalE], enc⟩)))

theorem chkB_byte_sound {α : Type} {Q : α → Outcome → Prop} (sl i : AExpr) (penv : List Ent)
    (env : List Ent) (JL : List Value) (P L : List AValue) (j : Tree) (K : List Ent → Nat → Tree → Bool)
    (g : AValue → Result α) (fs : List SExpr) (h : chkB tab cal penv fs env JL.length (.byteSliceGet sl i) j K = true)
    (hP : ParamsRel ctx JL penv P) (hL : LocalsRel ctx JL env L)
    (hK : ∀ env' X j' y, K env' (JL ++ X).length j' = true → LocalsRel ctx (JL ++ X) env' (L ++ [y]) →
      Sim tab.lax Q (g y) fun f => evalT { ctx with fuel := f } (JL ++ X) j') :
    Sim tab.lax Q (do let y ← AeneasScalar.evalCalls calls P L (.byteSliceGet sl i); g y) fun f => evalT { ctx with fuel := f } JL j := by
    revert h
    cases sl
    all_goals try (intro h; simp [chkB] at h; done)
    case param p =>
    cases j
    all_goals try (intro h; simp [chkB] at h; done)
    case branch c y no =>
      intro h
      simp only [chkB, chkByteGuard] at h
      split at h <;> simp only [Bool.and_eq_true, beq_iff_eq, Bool.false_eq_true] at h
      all_goals
        obtain ⟨⟨rfl, rfl⟩, ⟨⟨hq, hi⟩, hk⟩⟩ := h
        try simp only [eval_guard_ge]
        exact sim_byte (Q := Q) (lax := tab.lax) true calls hP hL p _ hq i _ hi _ g (fun y w enc =>
          hK _ [w] _ y (by simpa using hk) (localsRel_push (localsRel_append [w] hL)
            (show EntRel ctx (JL ++ [w]) (.scalar (.local JL.length)) y from ⟨w, by simp [evalE], enc⟩)))
    case let_ e j' =>
    cases e
    all_goals try (intro h; simp [chkB] at h; done)
    case byteAt q si =>
    intro h
    simp only [chkB, Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨⟨hq, hi⟩, hk⟩ := h
    exact sim_byte (Q := Q) (lax := tab.lax) false calls hP hL p q hq i si hi j' g (fun y w enc =>
      hK _ [w] j' y (by simpa using hk) (localsRel_push (localsRel_append [w] hL) (show EntRel ctx (JL ++ [w]) (.scalar (.local JL.length)) y from ⟨w, by simp [evalE], enc⟩)))

theorem chkB_shift_sound {α : Type} {Q : α → Outcome → Prop} (op : AeneasScalar.ShiftOp) (a b : AExpr)
    (penv : List Ent) (env : List Ent) (JL : List Value) (P L : List AValue) (j : Tree)
    (K : List Ent → Nat → Tree → Bool) (g : AValue → Result α) (fs : List SExpr)
    (h : chkB tab cal penv fs env JL.length (.shift op a b) j K = true)
    (hP : ParamsRel ctx JL penv P) (hL : LocalsRel ctx JL env L)
    (hK : ∀ env' X j' y, K env' (JL ++ X).length j' = true → LocalsRel ctx (JL ++ X) env' (L ++ [y]) →
      Sim tab.lax Q (g y) fun f => evalT { ctx with fuel := f } (JL ++ X) j') :
    Sim tab.lax Q (do let y ← AeneasScalar.evalCalls calls P L (.shift op a b); g y)
      fun f => evalT { ctx with fuel := f } JL j := by
  revert h
  cases j
  all_goals try (intro h; simp [chkB] at h; done)
  case branch c y n =>
  cases y
  all_goals try (intro h; simp [chkB] at h; done)
  case panic =>
  intro h
  cases ha : readE penv env a with
  | none => simp [chkB, ha] at h
  | some ra =>
  cases hb : readE penv env b with
  | none => simp [chkB, ha, hb] at h
  | some rb =>
  simp only [chkB, ha, hb, Bool.and_eq_true] at h
  obtain ⟨hc, hk⟩ := h
  obtain ⟨s0, hs0, hsame⟩ := eqc_spec hc
  simp only [Option.some.injEq] at hs0
  subst hs0
  simp only [AeneasScalar.evalCalls, AeneasScalar.evalShift]
  cases hva : AeneasScalar.evalExpr P L a with
  | none => simp only [bind_tc_fail]; exact sim_undef _ _ _
  | some va =>
  cases hvb : AeneasScalar.evalExpr P L b with
  | none => cases va <;> simp only [bind_tc_fail] <;> exact sim_undef _ _ _
  | some vb =>
  obtain ⟨wa, ewa, enca⟩ := readE_sound ctx P JL penv env L hP hL a ra ha _ hva
  obtain ⟨wb, ewb, encb⟩ := readE_sound ctx P JL penv env L hP hL b rb hb _ hvb
  cases va <;> try exact False.elim enca
  all_goals cases vb <;> try exact False.elim encb
  all_goals try (simp only [bind_tc_fail]; exact sim_undef _ _ _)
  rename_i x y
  simp only [Enc] at enca encb
  subst enca encb
  have hcond : evalE ctx JL c.expr = some (.bool (decide ((32 : Int) ≤ (y.val : Int)))) := by
    rw [← hsame]; simp [evalE, ewb, compareNum, u32Max]
  by_cases hy : y.val < 32
  · obtain ⟨z, hz, ez⟩ := shift_js op x y hy ewa ewb
    have hz' : (do let r ← op.apply x y; pure (AeneasScalar.Value.uint r)) = Result.ok (AeneasScalar.Value.uint z) := by
      rw [hz]; simp only [bind_tc_ok, pure_tc_eq]
    simp only [hz', bind_tc_ok]
    have hno : decide ((32 : Int) ≤ (y.val : Int)) = false := by simp; omega
    have ho : (fun f => evalT { ctx with fuel := f } JL (.branch c .panic n)) =
        fun f => evalT { ctx with fuel := f } (JL ++ []) n := by
      funext f; rw [evalT_branch_at f c _ _ hcond, hno]; simp
    rw [ho]
    exact hK _ [] n (.uint z) (by simpa using hk)
      (by simpa using localsRel_push hL (show EntRel ctx JL (.scalar (shiftJs op ra rb)) (.uint z) from ⟨_, ez, rfl⟩))
  · have hf : (do let r ← op.apply x y; pure (AeneasScalar.Value.uint r)) = Result.fail .integerOverflow := by
      rw [shift_fail op x y (by omega)]; simp only [bind_tc_fail]
    simp only [hf, bind_tc_fail]
    have hyes : decide ((32 : Int) ≤ (y.val : Int)) = true := by simp; omega
    exact ⟨fun v hv => by simp at hv, fun e he cl => ⟨0, fun f _ => by
      show evalT _ _ _ = _
      rw [evalT_branch_at f c _ _ hcond, hyes]; simp only [ite_true]; rw [evalT.eq_5]⟩⟩


/-! ## Checked `u8` arithmetic -/

theorem u8_add_ok (x y : U8) (h : x.val + y.val ≤ 255) :
    ∃ z : U8, (x + y : Result U8) = .ok z ∧ z.val = x.val + y.val := by
  have e := UScalar.add_equiv x y
  revert e
  cases hr : (x + y : Result U8) with
  | ret r => intro e; simp_all
  | vis i k => intro e; simp [UScalar.inBounds] at e; scalar_tac
  | div => intro e; simp at e

theorem u8_add_fail (x y : U8) (h : 255 < x.val + y.val) :
    (x + y : Result U8) = .fail .integerOverflow := by
  show UScalar.add x y = _
  have : ¬ (x.val + y.val < 256) := by omega
  simp [UScalar.add, UScalar.tryMk, UScalar.tryMkOpt, this]

theorem u8_sub_ok (x y : U8) (h : y.val ≤ x.val) :
    ∃ z : U8, (x - y : Result U8) = .ok z ∧ z.val + y.val = x.val := by
  have e := UScalar.sub_equiv x y
  revert e
  cases hr : (x - y : Result U8) with
  | ret r => intro e; simp_all
  | vis i k => intro e; simp at e; omega
  | div => intro e; simp at e

theorem u8_sub_fail (x y : U8) (h : x.val < y.val) :
    (x - y : Result U8) = .fail .integerOverflow := by
  show UScalar.sub x y = _
  simp [UScalar.sub, h]

theorem u8_val_le (x : U8) : x.val ≤ 255 := by have := x.hBounds; simp [U8.size] at this; omega

theorem u8_mul_ok (x y : U8) (h : x.val * y.val ≤ 255) :
    ∃ z : U8, (x * y : Result U8) = .ok z ∧ z.val = x.val * y.val := by
  show ∃ z : U8, UScalar.mul x y = .ok z ∧ _
  have e := UScalar.mul_equiv x y
  revert e
  cases hr : UScalar.mul x y with
  | ret r => intro e; simp_all
  | vis i k => intro e; simp [UScalar.inBounds] at e; scalar_tac
  | div => intro e; simp at e

theorem u8_mul_fail (x y : U8) (h : 255 < x.val * y.val) :
    (x * y : Result U8) = .fail .integerOverflow := by
  show UScalar.mul x y = _
  have : ¬ (x.val * y.val < 256) := by omega
  simp [UScalar.mul, UScalar.tryMk, UScalar.tryMkOpt, this]

theorem u8_div_ok (x y : U8) (h : y.val ≠ 0) :
    ∃ z : U8, (x / y : Result U8) = .ok z ∧ z.val = x.val / y.val :=
  UScalar.div_spec x h

theorem u8_div_fail (x y : U8) (h : y.val = 0) : (x / y : Result U8) = .fail .divisionByZero := by
  have hz : y.bv = 0#8 := by
    apply BitVec.eq_of_toNat_eq; simpa using h
  simp only [HDiv.hDiv, UScalar.div, hz]; rfl

theorem u8_rem_ok (x y : U8) (h : y.val ≠ 0) :
    ∃ z : U8, (x % y : Result U8) = .ok z ∧ z.val = x.val % y.val := by
  refine ⟨⟨BitVec.umod x.bv y.bv⟩, ?_, ?_⟩
  · simp [HMod.hMod, UScalar.rem, h]
  · simp only [UScalar.val]; simp

theorem u8_rem_fail (x y : U8) (h : y.val = 0) : (x % y : Result U8) = .fail .divisionByZero := by
  simp [HMod.hMod, UScalar.rem, h]

/-- A checked `u8` operation and a checked `u32` JsCore one agree on bytes: both
succeed with the same value, or the `u8` one fails and the `u32` one panics. -/
def U8Rel (bop : AeneasScalar.ByteOp) (jop : Op) : Prop :=
  ∀ x y : U8, (∃ z : U8, bop.apply x y = .ok z ∧ 0 ≤ jop.apply x.val y.val ∧
      jop.apply x.val y.val ≤ u32Max ∧ jop.apply x.val y.val = z.val) ∨
    ((∃ e, bop.apply x y = .fail e) ∧ ¬ (0 ≤ jop.apply x.val y.val ∧ jop.apply x.val y.val ≤ u32Max))

theorem u8_sub_rel : U8Rel .sub .sub := by
  intro x y
  have hx := u8_val_le x
  by_cases room : y.val ≤ x.val
  · obtain ⟨z, hz, hzv⟩ := u8_sub_ok x y room
    left; refine ⟨z, hz, ?_, ?_, ?_⟩ <;> simp only [Op.apply] <;> (try unfold u32Max) <;> omega
  · right; refine ⟨⟨_, u8_sub_fail x y (by omega)⟩, ?_⟩; simp only [Op.apply]; omega

theorem u8_div_rel : U8Rel .div .div := by
  intro x y
  have hx := u8_val_le x
  by_cases hy : y.val = 0
  · right; refine ⟨⟨_, u8_div_fail x y hy⟩, ?_⟩; simp [Op.apply, hy]
  · obtain ⟨z, hz, hzv⟩ := u8_div_ok x y hy
    have hle : x.val / y.val ≤ x.val := Nat.div_le_self _ _
    have hy' : (y.val : Int) ≠ 0 := by exact_mod_cast hy
    left; refine ⟨z, hz, ?_⟩
    simp only [Op.apply, hy', ite_false, hzv]
    push_cast [Int.natCast_div]
    refine ⟨Int.ediv_nonneg (by omega) (by omega), ?_, rfl⟩
    have : ((x.val / y.val : Nat) : Int) ≤ 255 := by exact_mod_cast (by omega : x.val / y.val ≤ 255)
    rw [Int.natCast_div] at this; unfold u32Max; omega

theorem u8_rem_rel : U8Rel .rem .rem := by
  intro x y
  have hx := u8_val_le x
  by_cases hy : y.val = 0
  · right; refine ⟨⟨_, u8_rem_fail x y hy⟩, ?_⟩; simp [Op.apply, hy]
  · obtain ⟨z, hz, hzv⟩ := u8_rem_ok x y hy
    have hle : x.val % y.val ≤ x.val := Nat.mod_le _ _
    have hy' : (y.val : Int) ≠ 0 := by exact_mod_cast hy
    left; refine ⟨z, hz, ?_⟩
    simp only [Op.apply, hy', ite_false, hzv]
    push_cast [Int.natCast_mod]
    refine ⟨Int.emod_nonneg _ hy', ?_, rfl⟩
    have : ((x.val % y.val : Nat) : Int) ≤ 255 := by exact_mod_cast (by omega : x.val % y.val ≤ 255)
    rw [Int.natCast_mod] at this; unfold u32Max; omega


theorem u64_val_le (x : U64) : (x.val : Int) ≤ u64Max := by
  have := x.hBounds; simp [U64.size] at this; unfold u64Max; omega

theorem u64_add_ok (x y : U64) (h : (x.val : Int) + y.val ≤ u64Max) :
    ∃ z : U64, (x + y : Result U64) = .ok z ∧ z.val = x.val + y.val := by
  have e := UScalar.add_equiv x y
  revert e
  cases hr : (x + y : Result U64) with
  | ret r => intro e; simp_all
  | vis i k => intro e; simp [UScalar.inBounds] at e; unfold u64Max at h; scalar_tac
  | div => intro e; simp at e

theorem u64_add_fail (x y : U64) (h : u64Max < (x.val : Int) + y.val) :
    (x + y : Result U64) = .fail .integerOverflow := by
  show UScalar.add x y = _
  have : ¬ (x.val + y.val < 18446744073709551616) := by unfold u64Max at h; omega
  simp [UScalar.add, UScalar.tryMk, UScalar.tryMkOpt, this]

theorem u64_sub_ok (x y : U64) (h : y.val ≤ x.val) :
    ∃ z : U64, (x - y : Result U64) = .ok z ∧ z.val + y.val = x.val := by
  have e := UScalar.sub_equiv x y
  revert e
  cases hr : (x - y : Result U64) with
  | ret r => intro e; simp_all
  | vis i k => intro e; simp at e; omega
  | div => intro e; simp at e

theorem u64_sub_fail (x y : U64) (h : x.val < y.val) :
    (x - y : Result U64) = .fail .integerOverflow := by
  show UScalar.sub x y = _
  simp [UScalar.sub, h]

/-- A checked `u64` operation and the JsCore one on BigInts: both succeed with
the same value, or both fail. -/
def U64Rel (lop : AeneasScalar.LongOp) (jop : Op) : Prop :=
  ∀ x y : U64, (∃ z : U64, lop.apply x y = .ok z ∧ 0 ≤ jop.apply x.val y.val ∧
      jop.apply x.val y.val ≤ u64Max ∧ jop.apply x.val y.val = z.val) ∨
    ((∃ e, lop.apply x y = .fail e) ∧ ¬ (0 ≤ jop.apply x.val y.val ∧ jop.apply x.val y.val ≤ u64Max))

theorem u64_add_rel : U64Rel .add .add := by
  intro x y
  by_cases room : (x.val : Int) + y.val ≤ u64Max
  · obtain ⟨z, hz, hzv⟩ := u64_add_ok x y room
    left; refine ⟨z, hz, ?_, ?_, ?_⟩ <;> simp only [Op.apply] <;> omega
  · right; refine ⟨⟨_, u64_add_fail x y (by omega)⟩, ?_⟩; simp only [Op.apply]; omega

theorem u64_sub_rel : U64Rel .sub .sub := by
  intro x y
  have hx := u64_val_le x
  by_cases room : y.val ≤ x.val
  · obtain ⟨z, hz, hzv⟩ := u64_sub_ok x y room
    left; refine ⟨z, hz, ?_, ?_, ?_⟩ <;> simp only [Op.apply] <;> omega
  · right; refine ⟨⟨_, u64_sub_fail x y (by omega)⟩, ?_⟩; simp only [Op.apply]; omega

theorem u64_mul_rel : U64Rel .mul .mul := by
  intro x y
  -- BigInt multiplication is exact. Check the full product before converting it back to u64.
  have cast : (x.val : Int) * y.val = ((x.val * y.val : Nat) : Int) := (Int.natCast_mul _ _).symm
  simp only [Op.apply, u64Max, cast]
  by_cases room : x.val * y.val < 18446744073709551616
  · left
    refine ⟨U64.ofNatCore (x.val * y.val) room, ?_, by omega, by omega, ?_⟩
    · show UScalar.mul x y = _
      simp [UScalar.mul, UScalar.tryMk, UScalar.tryMkOpt, room, U64.ofNatCore]
    · rw [U64.ofNatCore_val_eq room]
  · right
    refine ⟨⟨.integerOverflow, ?_⟩, by omega⟩
    show UScalar.mul x y = _
    simp [UScalar.mul, UScalar.tryMk, UScalar.tryMkOpt, room]

theorem checked_big_ok (op : Op) (x y : Int) (hb : 0 ≤ x ∧ x ≤ u64Max ∧ 0 ≤ y ∧ y ≤ u64Max)
    (c : 0 ≤ op.apply x y ∧ op.apply x y ≤ u64Max) :
    checked op (some (.big x)) (some (.big y)) = .ok (.big (op.apply x y)) := by
  simp only [checked]; rw [ite_eq_left_of_eq_true _ _ (eq_true hb), ite_eq_left_of_eq_true _ _ (eq_true c)]

theorem checked_big_panic (op : Op) (x y : Int) (hb : 0 ≤ x ∧ x ≤ u64Max ∧ 0 ≤ y ∧ y ≤ u64Max)
    (c : ¬ (0 ≤ op.apply x y ∧ op.apply x y ≤ u64Max)) :
    checked op (some (.big x)) (some (.big y)) = .panic := by
  simp only [checked]; rw [ite_eq_left_of_eq_true _ _ (eq_true hb), ite_eq_right_of_eq_false _ _ (eq_false c)]

theorem chkB_u64_sound {α : Type} {Q : α → Outcome → Prop} (op : AeneasScalar.LongOp) (a b : AExpr)
    (penv : List Ent) (env : List Ent) (JL : List Value) (P L : List AValue) (j : Tree)
    (K : List Ent → Nat → Tree → Bool) (g : AValue → Result α) (fs : List SExpr)
    (h : chkB tab cal penv fs env JL.length (.longArith op a b) j K = true)
    (hP : ParamsRel ctx JL penv P) (hL : LocalsRel ctx JL env L)
    (hK : ∀ env' X j' y, K env' (JL ++ X).length j' = true → LocalsRel ctx (JL ++ X) env' (L ++ [y]) →
      Sim tab.lax Q (g y) fun f => evalT { ctx with fuel := f } (JL ++ X) j') :
    Sim tab.lax Q (do let y ← AeneasScalar.evalCalls calls P L (.longArith op a b); g y)
      fun f => evalT { ctx with fuel := f } JL j := by
  -- The operands, as BigInts.
  have operands : ∀ (sa sb : SExpr) (o : Nat → Outcome), eqc (readE penv env a) sa = true →
      eqc (readE penv env b) sb = true →
      (∀ x y : U64, evalE ctx JL sa = some (.big x.val) → evalE ctx JL sb = some (.big y.val) →
        Sim tab.lax Q (do let r ← op.apply x y; g (.long r)) o) →
      Sim tab.lax Q (do let y ← AeneasScalar.evalCalls calls P L (.longArith op a b); g y) o := by
    intro sa sb o ha hb k
    simp only [AeneasScalar.evalCalls]
    cases hva : AeneasScalar.evalExpr P L a with
    | none => simp only [bind_tc_fail]; exact sim_undef _ _ _
    | some va =>
    cases hvb : AeneasScalar.evalExpr P L b with
    | none => cases va <;> simp only [bind_tc_fail] <;> exact sim_undef _ _ _
    | some vb =>
    cases va <;> cases vb <;> (try (simp only [bind_tc_fail]; exact sim_undef _ _ _))
    rename_i x y
    obtain ⟨wa, ewa, enca⟩ := readE_sound_c hP hL ha hva
    obtain ⟨wb, ewb, encb⟩ := readE_sound_c hP hL hb hvb
    simp only [Enc] at enca encb
    subst enca encb
    have := k x y ewa ewb
    simpa [bind_assoc] using this
  have bind_case : ∀ (jop : Op), U64Rel op jop → ∀ (sa sb : SExpr) (j' : Tree),
      eqc (readE penv env a) sa = true → eqc (readE penv env b) sb = true →
      K (env ++ [.scalar (.local JL.length)]) (JL.length + 1) j' = true →
      Sim tab.lax Q (do let y ← AeneasScalar.evalCalls calls P L (.longArith op a b); g y)
        fun f => evalT { ctx with fuel := f } JL (.bind jop sa sb j') := by
    intro jop hrel sa sb j' ha hb hk
    refine operands sa sb _ ha hb fun x y ex ey => ?_
    have hx := u64_val_le x
    have hy := u64_val_le y
    have hbnd : 0 ≤ (x.val : Int) ∧ (x.val : Int) ≤ u64Max ∧ 0 ≤ (y.val : Int) ∧ (y.val : Int) ≤ u64Max :=
      ⟨by omega, hx, by omega, hy⟩
    rcases hrel x y with ⟨z, hz, c0, c1, hzv⟩ | ⟨⟨e, hf⟩, c⟩
    · rw [hz]; simp only [bind_tc_ok]
      have ho : (fun f => evalT { ctx with fuel := f } JL (.bind jop sa sb j')) =
          fun f => evalT { ctx with fuel := f } (JL ++ [.big z.val]) j' := by
        funext f; rw [evalT_bind_at, ex, ey, checked_big_ok _ _ _ hbnd ⟨c0, c1⟩, hzv]
      rw [ho]
      exact hK _ [.big z.val] j' (.long z) (by simpa using hk)
        (localsRel_push (localsRel_append [.big z.val] hL)
          (show EntRel ctx (JL ++ [.big z.val]) (.scalar (.local JL.length)) (.long z) from
            ⟨.big z.val, by simp [evalE], rfl⟩))
    · rw [hf]; simp only [bind_tc_fail]
      exact ⟨fun v hv => by simp at hv, fun e he cl => ⟨0, fun f _ => by
        show evalT _ _ _ = _
        rw [evalT_bind_at, ex, ey, checked_big_panic _ _ _ hbnd c]⟩⟩
  have arith_case : ∀ (jop : Op), U64Rel op jop → ∀ (sa sb : SExpr),
      eqc (readE penv env a) sa = true → eqc (readE penv env b) sb = true →
      K (env ++ [.scalar (.local JL.length)]) (JL.length + 1) (.ret (.local JL.length)) = true →
      Sim tab.lax Q (do let y ← AeneasScalar.evalCalls calls P L (.longArith op a b); g y)
        fun f => evalT { ctx with fuel := f } JL (.arith jop sa sb) := by
    intro jop hrel sa sb ha hb hk
    refine sim_congr_ev (bind_case jop hrel sa sb (.ret (.local JL.length)) ha hb hk) ⟨0, fun f _ => ?_⟩
    exact arith_eq_bind _ _ _ _ _
  revert h
  cases op
  case add =>
    cases j
    all_goals try (intro h; simp [chkB] at h; done)
    case bind jop sa sb j' =>
      cases jop <;> intro h <;> simp only [chkB, Bool.and_eq_true] at h <;> (try simp at h; done)
      obtain ⟨⟨ha, hb⟩, hk⟩ := h
      exact bind_case .add u64_add_rel sa sb j' ha hb hk
    case arith jop sa sb =>
      cases jop <;> intro h <;> simp only [chkB, Bool.and_eq_true] at h <;> (try simp at h; done)
      obtain ⟨⟨ha, hb⟩, hk⟩ := h
      exact arith_case .add u64_add_rel sa sb ha hb hk
  case sub =>
    cases j
    all_goals try (intro h; simp [chkB] at h; done)
    case bind jop sa sb j' =>
      cases jop <;> intro h <;> simp only [chkB, Bool.and_eq_true] at h <;> (try simp at h; done)
      obtain ⟨⟨ha, hb⟩, hk⟩ := h
      exact bind_case .sub u64_sub_rel sa sb j' ha hb hk
    case arith jop sa sb =>
      cases jop <;> intro h <;> simp only [chkB, Bool.and_eq_true] at h <;> (try simp at h; done)
      obtain ⟨⟨ha, hb⟩, hk⟩ := h
      exact arith_case .sub u64_sub_rel sa sb ha hb hk
  case mul =>
    cases j
    all_goals try (intro h; simp [chkB] at h; done)
    case bind jop sa sb j' =>
      cases jop <;> intro h <;> simp only [chkB, Bool.and_eq_true] at h <;> (try simp at h; done)
      obtain ⟨⟨ha, hb⟩, hk⟩ := h
      exact bind_case .mul u64_mul_rel sa sb j' ha hb hk
    case arith jop sa sb =>
      cases jop <;> intro h <;> simp only [chkB, Bool.and_eq_true] at h <;> (try simp at h; done)
      obtain ⟨⟨ha, hb⟩, hk⟩ := h
      exact arith_case .mul u64_mul_rel sa sb ha hb hk
  case wrappingMul =>
    intro h
    cases ha : readE penv env a with
    | none => simp [chkB, ha] at h
    | some ra =>
    cases hb : readE penv env b with
    | none => simp [chkB, ha, hb] at h
    | some rb =>
    simp only [chkB, ha, hb] at h
    refine operands ra rb _ (by simp [eqc, ha]) (by simp [eqc, hb]) fun x y ex ey => ?_
    simp only [AeneasScalar.LongOp.apply, bind_tc_ok]
    let val : SExpr := .rem (.sum .mul ra rb) (.big 18446744073709551616)
    let z : U64 := core.num.U64.wrapping_mul x y
    have ez : evalE ctx JL val = some (.big z.val) := by
      have hn : 0 ≤ (x.val : Int) * y.val := Int.mul_nonneg (by omega) (by omega)
      rw [show z.val = (x.val * y.val) % 18446744073709551616 by simp [z, U64.size, U64.numBits]]
      simp [val, evalE, ex, ey, hn, Int.natCast_emod]
    have entry : EntRel ctx JL (.scalar val) (.long z) := ⟨_, ez, rfl⟩
    simpa using hK (env ++ [.scalar val]) [] j (.long z) (by simpa [val] using h)
      (by simpa using localsRel_push hL entry)
  case xor =>
    intro h
    cases ha : readE penv env a with
    | none => simp [chkB, ha] at h
    | some ra =>
    cases hb : readE penv env b with
    | none => simp [chkB, ha, hb] at h
    | some rb =>
    simp only [chkB, ha, hb] at h
    refine operands ra rb _ (by simp [eqc, ha]) (by simp [eqc, hb]) fun x y ex ey => ?_
    simp only [AeneasScalar.LongOp.apply, bind_tc_ok]
    let val : SExpr := .bit .xor ra rb
    let z : U64 := x ^^^ y
    have ez : evalE ctx JL val = some (.big z.val) := by
      simp [val, evalE, ex, ey, z, UScalar.val_xor]
    have entry : EntRel ctx JL (.scalar val) (.long z) := ⟨_, ez, rfl⟩
    simpa using hK (env ++ [.scalar val]) [] j (.long z) (by simpa [val] using h)
      (by simpa using localsRel_push hL entry)
  case shift d =>
    cases j
    all_goals try (intro h; simp [chkB] at h; done)
    case branch c y j' =>
    cases y
    all_goals try (intro h; simp [chkB] at h; done)
    case panic =>
    intro h
    cases ha : readE penv env a with
    | none => simp [chkB, ha] at h
    | some ra =>
    cases hb : readE penv env b with
    | none => simp [chkB, ha, hb] at h
    | some rb =>
    simp only [chkB, ha, hb, Bool.and_eq_true] at h
    obtain ⟨hc, hk⟩ := h
    obtain ⟨s0, hs0, hsame⟩ := eqc_spec hc
    simp only [Option.some.injEq] at hs0
    subst hs0
    refine operands ra rb _ (by simp [eqc, ha]) (by simp [eqc, hb]) ?_
    intro x y ewa ewb
    have hcond : evalE ctx JL c.expr = some (.bool (decide ((64 : Int) ≤ (y.val : Int)))) := by
      rw [← hsame]; simp [evalE, ewb, compareNum]
    by_cases hy : y.val < 64
    · obtain ⟨z, hz, ez⟩ := shift64_js d x y hy ewa ewb
      rw [hz, bind_tc_ok]
      have hno : decide ((64 : Int) ≤ (y.val : Int)) = false := by simp; omega
      have ho : (fun f => evalT { ctx with fuel := f } JL (.branch c .panic j')) =
          fun f => evalT { ctx with fuel := f } (JL ++ []) j' := by
        funext f; rw [evalT_branch_at f c _ _ hcond, hno]; simp
      rw [ho]
      exact hK _ [] j' (.long z) (by simpa using hk)
        (by simpa using localsRel_push hL (show EntRel ctx JL (.scalar (shift64Js d ra rb)) (.long z) from ⟨_, ez, rfl⟩))
    · rw [shift64_fail d x y (by omega), bind_tc_fail]
      have hyes : decide ((64 : Int) ≤ (y.val : Int)) = true := by simp; omega
      exact ⟨fun v hv => by simp at hv, fun e he cl => ⟨0, fun f _ => by
        show evalT _ _ _ = _
        rw [evalT_branch_at f c _ _ hcond, hyes]; simp only [ite_true]; rw [evalT.eq_5]⟩⟩

theorem chkB_u8_sound {α : Type} {Q : α → Outcome → Prop} (op : AeneasScalar.ByteOp) (a b : AExpr)
    (penv : List Ent) (env : List Ent) (JL : List Value) (P L : List AValue) (j : Tree)
    (K : List Ent → Nat → Tree → Bool) (g : AValue → Result α) (fs : List SExpr)
    (h : chkB tab cal penv fs env JL.length (.byteArith op a b) j K = true)
    (hP : ParamsRel ctx JL penv P) (hL : LocalsRel ctx JL env L)
    (hK : ∀ env' X j' y, K env' (JL ++ X).length j' = true → LocalsRel ctx (JL ++ X) env' (L ++ [y]) →
      Sim tab.lax Q (g y) fun f => evalT { ctx with fuel := f } (JL ++ X) j') :
    Sim tab.lax Q (do let y ← AeneasScalar.evalCalls calls P L (.byteArith op a b); g y)
      fun f => evalT { ctx with fuel := f } JL j := by
  -- The operands, as bytes on both sides.
  have operands : ∀ (sa sb : SExpr) (o : Nat → Outcome), eqc (readE penv env a) sa = true →
      eqc (readE penv env b) sb = true →
      (∀ x y : U8, evalE ctx JL sa = some (.num x.val) → evalE ctx JL sb = some (.num y.val) →
        Sim tab.lax Q (do let r ← op.apply x y; g (.byte r)) o) →
      Sim tab.lax Q (do let y ← AeneasScalar.evalCalls calls P L (.byteArith op a b); g y) o := by
    intro sa sb o ha hb k
    simp only [AeneasScalar.evalCalls]
    cases hva : AeneasScalar.evalExpr P L a with
    | none => simp only [bind_tc_fail]; exact sim_undef _ _ _
    | some va =>
    cases hvb : AeneasScalar.evalExpr P L b with
    | none => cases va <;> simp only [bind_tc_fail] <;> exact sim_undef _ _ _
    | some vb =>
    cases va <;> cases vb <;> (try (simp only [bind_tc_fail]; exact sim_undef _ _ _))
    rename_i x y
    obtain ⟨wa, ewa, enca⟩ := readE_sound_c hP hL ha hva
    obtain ⟨wb, ewb, encb⟩ := readE_sound_c hP hL hb hvb
    simp only [Enc] at enca encb
    subst enca encb
    have := k x y ewa ewb
    simpa [bind_assoc] using this
  -- A checked `u8` operation read as a checked `u32` JsCore one.
  have bind_case : ∀ (jop : Op), U8Rel op jop → ∀ (sa sb : SExpr) (j' : Tree),
      eqc (readE penv env a) sa = true → eqc (readE penv env b) sb = true →
      K (env ++ [.scalar (.local JL.length)]) (JL.length + 1) j' = true →
      Sim tab.lax Q (do let y ← AeneasScalar.evalCalls calls P L (.byteArith op a b); g y)
        fun f => evalT { ctx with fuel := f } JL (.bind jop sa sb j') := by
    intro jop hrel sa sb j' ha hb hk
    refine operands sa sb _ ha hb fun x y ex ey => ?_
    have hx := u8_val_le x
    have hy := u8_val_le y
    have hbnd : 0 ≤ (x.val : Int) ∧ (x.val : Int) ≤ u32Max ∧ 0 ≤ (y.val : Int) ∧ (y.val : Int) ≤ u32Max := by
      unfold u32Max; omega
    rcases hrel x y with ⟨z, hz, c0, c1, hzv⟩ | ⟨⟨e, hf⟩, c⟩
    · rw [hz]; simp only [bind_tc_ok]
      have ho : (fun f => evalT { ctx with fuel := f } JL (.bind jop sa sb j')) =
          fun f => evalT { ctx with fuel := f } (JL ++ [.num z.val]) j' := by
        funext f; rw [evalT_bind_at, ex, ey, AeneasJsCoreSound.checked_ok _ _ _ hbnd ⟨c0, c1⟩, hzv]
      rw [ho]
      exact hK _ [.num z.val] j' (.byte z) (by simpa using hk)
        (localsRel_push (localsRel_append [.num z.val] hL)
          (show EntRel ctx (JL ++ [.num z.val]) (.scalar (.local JL.length)) (.byte z) from
            ⟨.num z.val, by simp [evalE], rfl⟩))
    · rw [hf]; simp only [bind_tc_fail]
      exact ⟨fun v hv => by simp at hv, fun e he cl => ⟨0, fun f _ => by
        show evalT _ _ _ = _
        rw [evalT_bind_at, ex, ey, AeneasJsCoreSound.checked_panic _ _ _ hbnd c]⟩⟩
  -- Its tail form `arith`, which is `bind` returning the result.
  have arith_case : ∀ (jop : Op), U8Rel op jop → ∀ (sa sb : SExpr),
      eqc (readE penv env a) sa = true → eqc (readE penv env b) sb = true →
      K (env ++ [.scalar (.local JL.length)]) (JL.length + 1) (.ret (.local JL.length)) = true →
      Sim tab.lax Q (do let y ← AeneasScalar.evalCalls calls P L (.byteArith op a b); g y)
        fun f => evalT { ctx with fuel := f } JL (.arith jop sa sb) := by
    intro jop hrel sa sb ha hb hk
    refine sim_congr_ev (bind_case jop hrel sa sb (.ret (.local JL.length)) ha hb hk) ⟨0, fun f _ => ?_⟩
    exact arith_eq_bind _ _ _ _ _
  revert h
  cases op
  case add =>
    cases j
    all_goals try (intro h; simp [chkB] at h; done)
    case let_ e j1 =>
    cases e
    all_goals try (intro h; simp [chkB] at h; done)
    case plus sa sb =>
    cases j1
    all_goals try (intro h; simp [chkB] at h; done)
    case branch c y n =>
    cases y
    all_goals try (intro h; simp [chkB] at h; done)
    case panic =>
    intro h
    simp only [chkB, Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨⟨⟨ha, hb⟩, hc⟩, hk⟩ := h
    refine operands sa sb _ ha hb fun x y ex ey => ?_
    have hx := u8_val_le x
    have hy := u8_val_le y
    have hsum : evalE ctx JL (.plus sa sb) = some (.num ((x.val : Int) + y.val)) := by
      have hcnd : (0:Int) ≤ x.val ∧ (0:Int) ≤ y.val ∧ (x.val:Int) + y.val ≤ u32Max := by unfold u32Max; omega
      simp only [evalE, ex, ey, hcnd, and_self, ite_true]
    have hcond : evalE ctx (JL ++ [.num ((x.val : Int) + y.val)]) c.expr =
        some (.bool (decide ((255 : Int) < x.val + y.val))) := by
      rw [hc]; simp [evalE, compareNum, u32Max]
    by_cases room : x.val + y.val ≤ 255
    · obtain ⟨z, hz, hzv⟩ := u8_add_ok x y room
      simp only [AeneasScalar.ByteOp.apply, hz, bind_tc_ok]
      have hno : decide ((255 : Int) < x.val + y.val) = false := by simp; omega
      have ho : (fun f => evalT { ctx with fuel := f } JL (.let_ (.plus sa sb) (.branch c .panic n))) =
          fun f => evalT { ctx with fuel := f } (JL ++ [.num z.val]) n := by
        funext f; rw [evalT_let_at, hsum]; simp only
        rw [evalT_branch_at f c _ _ hcond, hno]; simp [hzv]
      rw [ho]
      exact hK _ [.num z.val] n (.byte z) (by simpa using hk)
        (localsRel_push (localsRel_append [.num z.val] hL)
          (show EntRel ctx (JL ++ [.num z.val]) (.scalar (.local JL.length)) (.byte z) from
            ⟨.num z.val, by simp [evalE], rfl⟩))
    · simp only [AeneasScalar.ByteOp.apply, u8_add_fail x y (by omega), bind_tc_fail]
      have hyes : decide ((255 : Int) < x.val + y.val) = true := by simp; omega
      exact ⟨fun v hv => by simp at hv, fun e he cl => ⟨0, fun f _ => by
        show evalT _ _ _ = _
        rw [evalT_let_at, hsum]; simp only
        rw [evalT_branch_at f c _ _ hcond, hyes]; simp only [ite_true]; rw [evalT.eq_5]⟩⟩
  case sub =>
    cases j
    all_goals try (intro h; simp [chkB] at h; done)
    case bind jop sa sb j' =>
      cases jop <;> intro h <;> simp only [chkB, Bool.and_eq_true] at h <;> (try simp at h; done)
      obtain ⟨⟨ha, hb⟩, hk⟩ := h
      exact bind_case .sub u8_sub_rel sa sb j' ha hb hk
    case arith jop sa sb =>
      cases jop <;> intro h <;> simp only [chkB, Bool.and_eq_true] at h <;> (try simp at h; done)
      obtain ⟨⟨ha, hb⟩, hk⟩ := h
      exact arith_case .sub u8_sub_rel sa sb ha hb hk
  case div =>
    cases j
    all_goals try (intro h; simp [chkB] at h; done)
    case bind jop sa sb j' =>
      cases jop <;> intro h <;> simp only [chkB, Bool.and_eq_true] at h <;> (try simp at h; done)
      obtain ⟨⟨ha, hb⟩, hk⟩ := h
      exact bind_case .div u8_div_rel sa sb j' ha hb hk
    case arith jop sa sb =>
      cases jop <;> intro h <;> simp only [chkB, Bool.and_eq_true] at h <;> (try simp at h; done)
      obtain ⟨⟨ha, hb⟩, hk⟩ := h
      exact arith_case .div u8_div_rel sa sb ha hb hk
  case rem =>
    cases j
    all_goals try (intro h; simp [chkB] at h; done)
    case bind jop sa sb j' =>
      cases jop <;> intro h <;> simp only [chkB, Bool.and_eq_true] at h <;> (try simp at h; done)
      obtain ⟨⟨ha, hb⟩, hk⟩ := h
      exact bind_case .rem u8_rem_rel sa sb j' ha hb hk
    case arith jop sa sb =>
      cases jop <;> intro h <;> simp only [chkB, Bool.and_eq_true] at h <;> (try simp at h; done)
      obtain ⟨⟨ha, hb⟩, hk⟩ := h
      exact arith_case .rem u8_rem_rel sa sb ha hb hk
  case mul =>
    cases j
    all_goals try (intro h; simp [chkB] at h; done)
    case bind jop sa sb j1 =>
    cases jop
    all_goals try (intro h; simp [chkB] at h; done)
    cases j1
    all_goals try (intro h; simp [chkB] at h; done)
    case branch c y n =>
    cases y
    all_goals try (intro h; simp [chkB] at h; done)
    case panic =>
    intro h
    simp only [chkB, Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨⟨⟨ha, hb⟩, hc⟩, hk⟩ := h
    refine operands sa sb _ ha hb fun x y ex ey => ?_
    have hx := u8_val_le x
    have hy := u8_val_le y
    have hbnd : 0 ≤ (x.val : Int) ∧ (x.val : Int) ≤ u32Max ∧ 0 ≤ (y.val : Int) ∧ (y.val : Int) ≤ u32Max := by
      unfold u32Max; omega
    have hm : x.val * y.val ≤ 255 * 255 := Nat.mul_le_mul hx hy
    have cm : 0 ≤ Op.mul.apply x.val y.val ∧ Op.mul.apply x.val y.val ≤ u32Max := by
      simp only [Op.apply]; unfold u32Max
      exact ⟨by positivity, by exact_mod_cast (show x.val * y.val ≤ 4294967295 by omega)⟩
    have hcond : evalE ctx (JL ++ [.num (Op.mul.apply x.val y.val)]) c.expr =
        some (.bool (decide ((255 : Int) < x.val * y.val))) := by
      rw [hc]; simp [evalE, compareNum, u32Max, Op.apply]
    by_cases room : x.val * y.val ≤ 255
    · obtain ⟨z, hz, hzv⟩ := u8_mul_ok x y room
      simp only [AeneasScalar.ByteOp.apply, hz, bind_tc_ok]
      have hno : decide ((255 : Int) < x.val * y.val) = false := by
        simp; exact_mod_cast room
      have hw : (Value.num (Op.mul.apply x.val y.val)) = .num z.val := by
        simp only [Op.apply, hzv]; push_cast; rfl
      have ho : (fun f => evalT { ctx with fuel := f } JL (.bind .mul sa sb (.branch c .panic n))) =
          fun f => evalT { ctx with fuel := f } (JL ++ [.num z.val]) n := by
        funext f; rw [evalT_bind_at, ex, ey, AeneasJsCoreSound.checked_ok _ _ _ hbnd cm]; simp only
        rw [evalT_branch_at f c _ _ hcond, hno, hw]; simp
      rw [ho]
      exact hK _ [.num z.val] n (.byte z) (by simpa using hk)
        (localsRel_push (localsRel_append [.num z.val] hL)
          (show EntRel ctx (JL ++ [.num z.val]) (.scalar (.local JL.length)) (.byte z) from
            ⟨.num z.val, by simp [evalE], rfl⟩))
    · simp only [AeneasScalar.ByteOp.apply, u8_mul_fail x y (by omega), bind_tc_fail]
      have hyes : decide ((255 : Int) < x.val * y.val) = true := by
        simp; exact_mod_cast (by omega : 255 < x.val * y.val)
      exact ⟨fun v hv => by simp at hv, fun e he cl => ⟨0, fun f _ => by
        show evalT _ _ _ = _
        rw [evalT_bind_at, ex, ey, AeneasJsCoreSound.checked_ok _ _ _ hbnd cm]; simp only
        rw [evalT_branch_at f c _ _ hcond, hyes]; simp only [ite_true]; rw [evalT.eq_5]⟩⟩

theorem chkRet_sound (e : AExpr) (penv : List Ent) (env : List Ent) (JL : List Value)
    (P L : List AValue) (j : Tree) (h : chkRet tab penv env e j = true)
    (hP : ParamsRel ctx JL penv P) (hL : LocalsRel ctx JL env L) :
    Sim tab.lax (VRel tab ctx) (AeneasScalar.evalCalls calls P L (.ret e))
      fun f => evalT { ctx with fuel := f } JL j := by
  simp only [chkRet] at h
  cases hr : readR penv env e <;> simp [hr] at h
  rename_i r
  simp only [AeneasScalar.evalCalls]
  cases hv : AeneasScalar.evalExpr P L e with
  | none => exact sim_undef _ _ _
  | some v =>
    obtain ⟨o0, q, ho⟩ := retOk_sound tab h (readR_sound ctx P JL penv env L hP hL e r hr v hv)
    exact ⟨fun v' hv' => by simp at hv'; subst hv'; exact ⟨o0, q, 0, fun f _ => ho f⟩,
      fun e' he' => by simp at he'⟩

theorem evalArguments_at {P L : List AValue} {es : List AExpr} {vs : List AValue}
    {i : Nat} {e : AExpr} (all : AeneasScalar.evalArguments P L es = some vs)
    (atIndex : es[i]? = some e) :
    ∃ v, vs[i]? = some v ∧ AeneasScalar.evalExpr P L e = some v := by
  induction es generalizing vs i with
  | nil => simp at atIndex
  | cons a es ih =>
    cases ha : AeneasScalar.evalExpr P L a <;> simp [AeneasScalar.evalArguments, ha] at all
    cases hs : AeneasScalar.evalArguments P L es <;> simp [hs] at all
    subst vs
    cases i with
    | zero => simp at atIndex; subst e; exact ⟨_, rfl, ha⟩
    | succ i =>
      simp only [List.getElem?_cons_succ] at atIndex ⊢
      exact ih hs atIndex

theorem chkArrayRet_sound (es : List AExpr) (index : AExpr) (penv : List Ent)
    (env : List Ent) (JL : List Value) (P L : List AValue) (j : Tree)
    (h : chkArrayRet tab penv env es index j = true)
    (hP : ParamsRel ctx JL penv P) (hL : LocalsRel ctx JL env L) :
    Sim tab.lax (VRel tab ctx) (AeneasScalar.evalCalls calls P L (.wordArrayGet es index))
      fun f => evalT { ctx with fuel := f } JL j := by
  unfold chkArrayRet at h
  split at h <;> try contradiction
  rename_i n
  split at h <;> try contradiction
  rename_i e he
  simp only [AeneasScalar.evalCalls, AeneasScalar.evalExpr, AeneasScalar.castValue, Option.bind_some,
    Option.bind_eq_bind]
  cases hs : AeneasScalar.evalArguments P L es with
  | none => exact sim_undef _ _ _
  | some vs =>
    obtain ⟨v, hv, ve⟩ := evalArguments_at hs he
    have out := chkRet_sound tab calls ctx e penv env JL P L j h hP hL
    simp only [AeneasScalar.evalCalls, ve] at out
    have slot : vs[(UScalar.cast .Usize (U32.ofNatCore n.val n.isLt)).val]? = some v := by
      rw [cast_usize_val]; exact hv
    simp only [AeneasScalar.evalArrayIndex, AeneasScalar.readWordArray, slot]
    cases v <;> simp only [bind_tc_ok, bind_tc_fail, Functor.map, pure_tc_eq] at out ⊢ <;>
      first | exact out | exact sim_undef _ _ _

theorem evalCalls_shift_ret (P L : List AValue) (op : AeneasScalar.ShiftOp) (a b : AExpr) :
    AeneasScalar.evalCalls calls P L (.shift op a b) =
      (do let y ← AeneasScalar.evalCalls calls P L (.shift op a b)
          AeneasScalar.evalCalls calls P (L ++ [y]) (.ret (.local L.length))) := by
  have : (fun y => AeneasScalar.evalCalls calls P (L ++ [y]) (.ret (.local L.length))) = Result.ok := by
    funext y; simp [AeneasScalar.evalCalls, AeneasScalar.evalExpr]
  rw [this]; exact (_root_.bind_pure _).symm

theorem evalCalls_byteArith_ret (P L : List AValue) (op : AeneasScalar.ByteOp) (a b : AExpr) :
    AeneasScalar.evalCalls calls P L (.byteArith op a b) =
      (do let y ← AeneasScalar.evalCalls calls P L (.byteArith op a b)
          AeneasScalar.evalCalls calls P (L ++ [y]) (.ret (.local L.length))) := by
  have : (fun y => AeneasScalar.evalCalls calls P (L ++ [y]) (.ret (.local L.length))) = Result.ok := by
    funext y; simp [AeneasScalar.evalCalls, AeneasScalar.evalExpr]
  rw [this]; exact (_root_.bind_pure _).symm

theorem evalCalls_longArith_ret (P L : List AValue) (op : AeneasScalar.LongOp) (a b : AExpr) :
    AeneasScalar.evalCalls calls P L (.longArith op a b) =
      (do let y ← AeneasScalar.evalCalls calls P L (.longArith op a b)
          AeneasScalar.evalCalls calls P (L ++ [y]) (.ret (.local L.length))) := by
  have : (fun y => AeneasScalar.evalCalls calls P (L ++ [y]) (.ret (.local L.length))) = Result.ok := by
    funext y; simp [AeneasScalar.evalCalls, AeneasScalar.evalExpr]
  rw [this]; exact (_root_.bind_pure _).symm

theorem evalCalls_call_ret (P L : List AValue) (f : String) (args : List AExpr) :
    AeneasScalar.evalCalls calls P L (.call f args) =
      (do let y ← AeneasScalar.evalCalls calls P L (.call f args)
          AeneasScalar.evalCalls calls P (L ++ [y]) (.ret (.local L.length))) := by
  have : (fun y => AeneasScalar.evalCalls calls P (L ++ [y]) (.ret (.local L.length))) = Result.ok := by
    funext y; simp [AeneasScalar.evalCalls, AeneasScalar.evalExpr]
  rw [this]; exact (_root_.bind_pure _).symm

theorem cond_not {P L : List AValue} {e : AExpr} {b : Bool}
    (h : AeneasScalar.evalCondition P L (.atom (.not e)) = some b) :
    AeneasScalar.evalCondition P L (.atom e) = some (!b) := by
  simp only [AeneasScalar.evalCondition, AeneasScalar.evalExpr] at h ⊢
  cases he : AeneasScalar.evalExpr P L e with
  | none => simp [he] at h
  | some v => cases v <;> simp_all

theorem chkLeafB_chkB {cal' : Callee} {sub : SubChk} {penv : List Ent} {fs : List SExpr} {env : List Ent} {n : Nat} {t : AeneasScalar.Tree} {j : Tree}
    {K : List Ent → Nat → Tree → Bool} (hnb : ∀ c y no, t ≠ .branch c y no)
    (hnd : ∀ ty v b, t ≠ .bind ty v b) (hnm : ∀ s o e, t ≠ .matchResult s o e)
    (hne : ∀ id e arms, t ≠ .matchEnum id e arms)
    (h : chkLeafB tab cal' sub penv fs env n t j K = true) :
    chkB tab cal penv fs env n t j K = true := by
  unfold chkLeafB at h
  split at h
  all_goals first | exact absurd rfl (hnb _ _ _) | exact absurd rfl (hnd _ _ _) | exact absurd rfl (hnm _ _ _) | exact absurd rfl (hne _ _ _) | (simp only [chkB]; done) | (simp only [chkB]; exact h) | (simpa only [chkB] using h) | simp at h

/-- `sub` is sound: when it accepts a call of `f`, running `f` on arguments the
JavaScript expressions stand for, then `g`, agrees with the JavaScript. The
continuation may see any callee locals before the call's value. -/
def SubSound (sub : SubChk) : Prop :=
  ∀ {α : Type} {Q : α → Outcome → Prop} (penv' : List Ent) (JL : List Value) (vs : List AValue)
    (fs : List SExpr) (f : String) (j : Tree) (K : List Ent → Nat → Tree → Bool) (g : AValue → Result α),
    sub penv' fs JL.length f j K = true → ParamsRel ctx JL penv' vs → Facts ctx JL fs →
    (∀ env' X j' L' y, K env' (JL ++ X).length j' = true → LocalsRel ctx (JL ++ X) env' (L' ++ [y]) →
      Sim tab.lax Q (g y) fun fu => evalT { ctx with fuel := fu } (JL ++ X) j') →
    Sim tab.lax Q (do let y ← calls f vs; g y) fun fu => evalT { ctx with fuel := fu } JL j

theorem evalCalls_bind (calls : AeneasScalar.CallResolver) (P L : List AValue) (ty) (v b : AeneasScalar.Tree) :
    AeneasScalar.evalCalls calls P L (.bind ty v b) =
      (do let y ← AeneasScalar.evalCalls calls P L v; AeneasScalar.evalCalls calls P (L ++ [y]) b) := by
  rw [AeneasScalar.evalCalls]

theorem chkLeafB_bind_other {tab : Tab} {cal : Callee} {sub : SubChk} {penv : List Ent} {fs : List SExpr} {env : List Ent} {n : Nat} {ty}
    {v body : AeneasScalar.Tree} {j : Tree} {K : List Ent → Nat → Tree → Bool}
    (hv : ∀ f a, v ≠ .call f a) :
    chkLeafB tab cal sub penv fs env n (.bind ty v body) j K =
      chkLeafB tab cal sub penv fs env n v j (afterCall env fun env' n' j' => chkLeafB tab cal sub penv fs env' n' body j' K) := by
  cases v <;> first | exact absurd rfl (hv _ _) | rfl

theorem afterCall_sound {α : Type} {Q : α → Outcome → Prop} {JL : List Value} {env : List Ent} {L : List AValue}
    {K : List Ent → Nat → Tree → Bool} {g : AValue → Result α} (hL : LocalsRel ctx JL env L)
    (hK : ∀ env' X j' y, K env' (JL ++ X).length j' = true → LocalsRel ctx (JL ++ X) env' (L ++ [y]) →
      Sim tab.lax Q (g y) fun f => evalT { ctx with fuel := f } (JL ++ X) j') :
    ∀ env' X j' L' y, afterCall env K env' (JL ++ X).length j' = true → LocalsRel ctx (JL ++ X) env' (L' ++ [y]) →
      Sim tab.lax Q (g y) fun f => evalT { ctx with fuel := f } (JL ++ X) j' := by
  intro env' X j' L' y h hl
  simp only [afterCall] at h
  cases hlast : env'.getLast? <;> simp only [hlast, Bool.false_eq_true] at h
  rename_i r
  have hlen : env'.length = L'.length + 1 := by rw [hl.1]; simp
  have hidx : env'[L'.length]? = some r := by
    rw [List.getLast?_eq_getElem?] at hlast; rw [hlen] at hlast; simpa using hlast
  have hr : EntRel ctx (JL ++ X) r y := hl.2 L'.length y r (by simp) hidx
  exact hK (env ++ [r]) X j' y h (localsRel_push (localsRel_append X hL) hr)

mutual
theorem chkLeafB_sound {α : Type} {Q : α → Outcome → Prop} (hcal : CalSound ctx tab.lax calls cal) (sub : SubChk) (hsub : SubSound tab calls ctx sub)
    (penv : List Ent) (vs : List AValue) (K : List Ent → Nat → Tree → Bool)
    (g : AValue → Result α) (fs : List SExpr) :
    ∀ (t : AeneasScalar.Tree) (JL : List Value) (env : List Ent) (L : List AValue) (j : Tree),
    ParamsRel ctx JL penv vs → Facts ctx JL fs → LocalsRel ctx JL env L →
    (∀ env' X j' L' y, K env' (JL ++ X).length j' = true → LocalsRel ctx (JL ++ X) env' (L' ++ [y]) →
      Sim tab.lax Q (g y) fun f => evalT { ctx with fuel := f } (JL ++ X) j') →
    chkLeafB tab cal sub penv fs env JL.length t j K = true →
    Sim tab.lax Q (do let y ← AeneasScalar.evalCalls calls vs L t; g y) fun f => evalT { ctx with fuel := f } JL j
  | .branch c y no, JL, env, L, j, hP, hF, hL, hK, h => by
    simp only [AeneasScalar.evalCalls]
    cases hb : AeneasScalar.evalCondition vs L c with
    | none => simp only [bind_tc_fail]; exact sim_undef _ _ _
    | some b =>
    have lit : ∀ jj, (match litC penv env c with
        | some true => chkLeafB tab cal sub penv fs env JL.length y jj K
        | some false => chkLeafB tab cal sub penv fs env JL.length no jj K
        | none => false) = true →
        Sim tab.lax Q (do let r ← (if b = true then AeneasScalar.evalCalls calls vs L y
          else AeneasScalar.evalCalls calls vs L no); g r) fun f => evalT { ctx with fuel := f } JL jj := by
      intro jj hj
      cases hl : litC penv env c with
      | none => simp [hl] at hj
      | some b' =>
        obtain rfl := litC_sound hP hL hl hb
        cases b
        · simp only [hl] at hj
          simp only [Bool.false_eq_true, ite_false]
          exact chkLeafB_sound hcal sub hsub penv vs K g fs no JL env L jj hP hF hL hK hj
        · simp only [hl] at hj
          simp only [ite_true]
          exact chkLeafB_sound hcal sub hsub penv vs K g fs y JL env L jj hP hF hL hK hj
    cases j
    case branch c' y' n' => ?_
    all_goals first
      | (simp only [chkLeafB] at h; exact lit _ h)
      | skip
    simp only [chkLeafB, Bool.or_eq_true, Bool.and_eq_true] at h
    rcases h with (⟨⟨hc, hy⟩, hn⟩ | ⟨⟨hc, hy⟩, hn⟩) | hlit
    rotate_right
    · exact lit _ hlit
    · have ev := branch_cond hP hL hc hb
      cases b
      · simp only [Bool.false_eq_true, ite_false]
        obtain ⟨j0, h0, e0⟩ := tbOr_spec (L := JL) hn
        refine sim_congr_ev (chkLeafB_sound hcal sub hsub penv vs K g fs no JL env L j0 hP hF hL hK h0) ⟨0, fun f _ => ?_⟩
        show evalT _ _ _ = _
        rw [evalT_branch_at f c' y' n' ev, e0]; try rfl
      · simp only [ite_true]
        obtain ⟨j0, h0, e0⟩ := tbOr_spec (L := JL) hy
        refine sim_congr_ev (chkLeafB_sound hcal sub hsub penv vs K g fs y JL env L j0 hP hF hL hK h0) ⟨0, fun f _ => ?_⟩
        show evalT _ _ _ = _
        rw [evalT_branch_at f c' y' n' ev, e0]; try rfl
    · have ev : evalE ctx JL c'.expr = some (.bool !b) := by
        rcases hc with hc | hc
        · split at hc <;> try cases hc
          exact branch_cond hP hL hc (cond_not hb)
        · split at hc <;> try cases hc
          have e := branch_cond hP hL hc hb
          simp only [Cond.expr] at e ⊢; simp [evalE, e]
      cases b
      · simp only [Bool.false_eq_true, ite_false]
        obtain ⟨j0, h0, e0⟩ := tbOr_spec (L := JL) hn
        refine sim_congr_ev (chkLeafB_sound hcal sub hsub penv vs K g fs no JL env L j0 hP hF hL hK h0) ⟨0, fun f _ => ?_⟩
        show evalT _ _ _ = _
        rw [evalT_branch_at f c' y' n' ev, e0]; try rfl
      · simp only [ite_true]
        obtain ⟨j0, h0, e0⟩ := tbOr_spec (L := JL) hy
        refine sim_congr_ev (chkLeafB_sound hcal sub hsub penv vs K g fs y JL env L j0 hP hF hL hK h0) ⟨0, fun f _ => ?_⟩
        show evalT _ _ _ = _
        rw [evalT_branch_at f c' y' n' ev, e0]; try rfl
  | .ret e, JL, env, L, j, hP, hF, hL, hK, h => by
    have hb := chkLeafB_chkB tab (fun _ _ _ _ _ => none) (by simp) (by simp) (by simp) (by simp) h
    exact chkB_ret_sound tab calls ctx _ _ penv env JL vs L j K g fs hb hP hL (fun env' X j' y => hK env' X j' L y)
  | .longArith op a b, JL, env, L, j, hP, hF, hL, hK, h => by
    have hb := chkLeafB_chkB tab (fun _ _ _ _ _ => none) (by simp) (by simp) (by simp) (by simp) h
    exact chkB_u64_sound tab calls ctx _ op a b penv env JL vs L j K g fs hb hP hL (fun env' X j' y => hK env' X j' L y)
  | .add a b, JL, env, L, j, hP, hF, hL, hK, h => by
    have hb := chkLeafB_chkB tab (fun _ _ _ _ _ => none) (by simp) (by simp) (by simp) (by simp) h
    exact chkB_add_sound tab calls ctx _ _ _ penv env JL vs L j K g fs hb hP hL hF (fun env' X j' y => hK env' X j' L y)
  | .sub a b, JL, env, L, j, hP, hF, hL, hK, h => by
    have hb := chkLeafB_chkB tab (fun _ _ _ _ _ => none) (by simp) (by simp) (by simp) (by simp) h
    exact chkB_sub_sound tab calls ctx _ _ _ penv env JL vs L j K g fs hb hP hL (fun env' X j' y => hK env' X j' L y)
  | .div a b, JL, env, L, j, hP, hF, hL, hK, h => by
    have hb := chkLeafB_chkB tab (fun _ _ _ _ _ => none) (by simp) (by simp) (by simp) (by simp) h
    exact chkB_divrem_sound tab calls ctx _ .div (.inl rfl) a b penv env JL vs L j K g fs hb hP hL (fun env' X j' y => hK env' X j' L y)
  | .rem a b, JL, env, L, j, hP, hF, hL, hK, h => by
    have hb := chkLeafB_chkB tab (fun _ _ _ _ _ => none) (by simp) (by simp) (by simp) (by simp) h
    exact chkB_divrem_sound tab calls ctx _ .rem (.inr (.inl rfl)) a b penv env JL vs L j K g fs hb hP hL (fun env' X j' y => hK env' X j' L y)
  | .mul a b, JL, env, L, j, hP, hF, hL, hK, h => by
    have hb := chkLeafB_chkB tab (fun _ _ _ _ _ => none) (by simp) (by simp) (by simp) (by simp) h
    exact chkB_divrem_sound tab calls ctx _ .mul (.inr (.inr rfl)) a b penv env JL vs L j K g fs hb hP hL (fun env' X j' y => hK env' X j' L y)
  | .panic, JL, env, L, j, hP, hF, hL, hK, h => by
    cases j <;> simp [chkLeafB] at h
    exact sim_seq (fun y hy => by simp [AeneasScalar.evalCalls] at hy)
      (fun e _ _ => ⟨0, fun f _ => by show evalT _ _ _ = _; rw [evalT.eq_5]⟩)
  | .assertFail, JL, env, L, j, hP, hF, hL, hK, h => by
    cases j <;> simp [chkLeafB] at h
    exact sim_seq (fun y hy => by simp [AeneasScalar.evalCalls] at hy)
      (fun e _ _ => ⟨0, fun f _ => by show evalT _ _ _ = _; rw [evalT.eq_5]⟩)
  | .bind ty value body, JL, env, L, j, hP, hF, hL, hK, h => by
    cases value
    case call f args =>
      simp only [chkLeafB] at h
      cases hr : readRs penv env args <;> simp only [hr, Bool.false_eq_true] at h
      rename_i penv'
      simp only [AeneasScalar.evalCalls]
      cases hv : AeneasScalar.evalArguments vs L args with
      | none => simp only [bind_tc_fail]; exact sim_undef _ _ _
      | some ws =>
      have F := readRs_sound ctx vs JL penv env L hP hL args penv' hr ws hv
      rw [Bool.or_eq_true] at h
      rcases h with h | h
      · cases j <;> try (simp at h; done)
        rename_i init' body' after
        simp only at h
        cases hc : cal penv' JL.length f init' body' <;> simp only [hc, Bool.false_eq_true] at h
        rename_i rk
        obtain ⟨r, k⟩ := rk
        simp only at h
        have out := hcal penv' JL.length f init' body' r k hc JL ws rfl (paramsRel_of_forall2 F)
        simp only [bind_assoc_eq]
        exact sim_after (g := fun v => do let y ← AeneasScalar.evalCalls calls vs (L ++ [v]) body; g y) out
          fun y ws' hl hr' =>
          chkLeafB_sound hcal sub hsub penv vs K g fs body (JL ++ ws') (env ++ [r]) (L ++ [y]) after
            (paramsRel_append ws' hP) (facts_append ws' hF) (localsRel_push (localsRel_append ws' hL) hr')
            (fun env' X j' L' y' hk hl' => by
              have := hK env' (ws' ++ X) j' L' y' (by simpa [List.append_assoc] using hk)
                (by simpa [List.append_assoc] using hl')
              simpa [List.append_assoc] using this)
            (by rw [List.length_append, hl]; exact h)
      simp only [bind_assoc_eq]
      refine hsub penv' JL ws fs f j _ (fun v => do let y ← AeneasScalar.evalCalls calls vs (L ++ [v]) body; g y)
        h (paramsRel_of_forall2 F) hF ?_
      intro env' X j' L' v hk hl
      simp only [afterCall] at hk
      cases hlast : env'.getLast? <;> simp only [hlast, Bool.false_eq_true] at hk
      rename_i r
      have hlen : env'.length = L'.length + 1 := by rw [hl.1]; simp
      have hidx : env'[L'.length]? = some r := by
        rw [List.getLast?_eq_getElem?] at hlast; rw [hlen] at hlast; simpa using hlast
      have hr' : EntRel ctx (JL ++ X) r v := hl.2 L'.length v r (by simp) hidx
      exact chkLeafB_sound hcal sub hsub penv vs K g fs body (JL ++ X) (env ++ [r]) (L ++ [v]) j'
        (paramsRel_append X hP) (facts_append X hF) (localsRel_push (localsRel_append X hL) hr')
        (fun env'' X' j'' L'' y hk' hl' => by
          have := hK env'' (X ++ X') j'' L'' y (by simpa using hk') (by simpa using hl')
          simpa using this)
        hk
    all_goals
      rw [chkLeafB_bind_other (by simp)] at h
      rw [evalCalls_bind, bind_assoc_eq]
      refine chkLeafB_sound hcal sub hsub penv vs _ _ fs _ JL env L j hP hF hL (afterCall_sound tab ctx hL ?_) h
      intro env' X j' v hk hl
      exact chkLeafB_sound hcal sub hsub penv vs K g fs body (JL ++ X) env' (L ++ [v]) j'
        (paramsRel_append X hP) (facts_append X hF) hl
        (fun env'' X' j'' L'' y hk' hl' => by
          have := hK env'' (X ++ X') j'' L'' y (by simpa using hk') (by simpa using hl')
          simpa using this)
        hk
  | .matchResult subj ok err, JL, env, L, j, hP, hF, hL, hK, h => by
    cases subj <;> try (simp [chkLeafB] at h; done)
    rename_i i
    simp only [chkLeafB] at h
    simp only [AeneasScalar.evalCalls, AeneasScalar.evalExpr]
    cases hv : L[i]? with
    | none => simp only [bind_tc_fail]; exact sim_undef _ _ _
    | some v =>
    cases he : env[i]? with
    | none => simp [he] at h
    | some r =>
    have hr := hL.2 i v r hv he
    cases r <;> simp only [he] at h <;> try (simp at h; done)
    · rename_i s
      obtain ⟨x, rfl, hx⟩ := hr
      exact chkLeafB_sound hcal sub hsub penv vs K g fs ok JL (env ++ [.scalar s]) (L ++ [x]) j hP hF
        (localsRel_push hL (show EntRel ctx JL (.scalar s) x from hx)) hK h
    · rename_i s
      obtain ⟨x, rfl, hx⟩ := hr
      exact chkLeafB_sound hcal sub hsub penv vs K g fs err JL (env ++ [.scalar s]) (L ++ [x]) j hP hF
        (localsRel_push hL (show EntRel ctx JL (.scalar s) x from hx)) hK h
  | .matchEnum id subj arms, JL, env, L, j, hP, hF, hL, hK, h => by
    simp only [chkLeafB] at h
    cases hs : readE penv env subj with
    | none => simp [hs] at h
    | some s =>
    simp only [hs] at h
    simp only [AeneasScalar.evalCalls]
    cases hv : AeneasScalar.evalExpr vs L subj with
    | none => simp only [AeneasScalar.evalEnumMatch, bind_tc_fail]; exact sim_undef _ _ _
    | some v =>
    obtain ⟨w, hw, enc⟩ := readE_sound ctx vs JL penv env L hP hL subj s hs v hv
    cases v <;> (try (simp only [AeneasScalar.evalEnumMatch, bind_tc_fail]; exact sim_undef _ _ _))
    rename_i actual tag
    simp only [AeneasScalar.evalEnumMatch]
    by_cases ha : actual = id
    · subst ha
      simp only [bne_self_eq_false, Bool.false_eq_true, ite_false]
      simp only [Enc] at enc; subst enc
      exact chkLeafArms_sound hcal sub hsub penv vs K g fs arms JL env L j s tag.val hP hF hL hK h hw
    · have : (actual != id) = true := by simp [ha]
      simp only [this, ite_true, bind_tc_fail]; exact sim_undef _ _ _
  | .matchEnumResult .., _, _, _, _, _, _, _, _, h
  | .matchOptionalU32 .., _, _, _, _, _, _, _, _, h
  | .matchOptionalRecord .., _, _, _, _, _, _, _, _, h | .call .., _, _, _, _, _, _, _, _, h
  | .byteSliceGet .., _, _, _, _, _, _, _, _, h | .vectorIndex .., _, _, _, _, _, _, _, _, h
  | .wordArrayGet .., _, _, _, _, _, _, _, _, h | .vectorRemoveFront .., _, _, _, _, _, _, _, _, h
  | .vectorAppend .., _, _, _, _, _, _, _, _, h | .text .., _, _, _, _, _, _, _, _, h
  | .signedRem .., _, _, _, _, _, _, _, _, h
  | .trySignedRem .., _, _, _, _, _, _, _, _, h
  | .loop .., _, _, _, _, _, _, _, _, h | .matchOption .., _, _, _, _, _, _, _, _, h => by simp [chkLeafB] at h

theorem chkLeafArms_sound {α : Type} {Q : α → Outcome → Prop} (hcal : CalSound ctx tab.lax calls cal) (sub : SubChk) (hsub : SubSound tab calls ctx sub)
    (penv : List Ent) (vs : List AValue) (K : List Ent → Nat → Tree → Bool)
    (g : AValue → Result α) (fs : List SExpr) :
    ∀ (arms : List (Nat × AeneasScalar.Tree)) (JL : List Value) (env : List Ent) (L : List AValue) (j : Tree)
      (s : SExpr) (x : Nat),
    ParamsRel ctx JL penv vs → Facts ctx JL fs → LocalsRel ctx JL env L →
    (∀ env' X j' L' y, K env' (JL ++ X).length j' = true → LocalsRel ctx (JL ++ X) env' (L' ++ [y]) →
      Sim tab.lax Q (g y) fun f => evalT { ctx with fuel := f } (JL ++ X) j') →
    chkLeafArms tab cal sub penv fs env JL.length s arms j K = true → evalE ctx JL s = some (.num x) →
    Sim tab.lax Q (do let y ← (match (AeneasScalar.evalEnumArmsCalls calls vs L arms).find? (fun arm => arm.1 == x) with
        | some (_, arm) => arm ()
        | none => .fail .undef); g y) fun f => evalT { ctx with fuel := f } JL j
  | [], _, _, _, _, _, _, _, _, _, _, h, _ => by simp [chkLeafArms] at h
  | [(t, a)], JL, env, L, j, s, x, hP, hF, hL, hK, h, hs => by
    simp only [chkLeafArms] at h
    simp only [AeneasScalar.evalEnumArmsCalls, List.find?_cons, List.find?_nil]
    by_cases ht : t = x
    · subst ht; simp only [beq_self_eq_true]
      exact chkLeafB_sound hcal sub hsub penv vs K g fs a JL env L j hP hF hL hK h
    · have : (t == x) = false := by simp [ht]
      simp only [this, bind_tc_fail]; exact sim_undef _ _ _
  | (t, a) :: b :: rest, JL, env, L, j, s, x, hP, hF, hL, hK, h, hs => by
    simp only [chkLeafArms, Bool.or_eq_true] at h
    rcases h with h | hlit
    rotate_left
    · cases hl : litBool (.equal s (.lit t)) with
      | none => simp [hl] at hlit
      | some bb =>
        have ev : evalE ctx JL (.equal s (.lit t)) = some (.bool bb) := by
          cases hev : evalE ctx JL (.equal s (.lit t)) with
          | none =>
            exfalso
            revert hl hev
            unfold litBool
            split <;> intro hl hev <;> simp_all [evalE, equalValues]
          | some v => rw [litBool_eval hl hev]
        simp only [evalE, hs] at ev
        split at ev
        · rename_i hu
          simp only [AeneasScalar.evalEnumArmsCalls, List.find?_cons]
          by_cases ht : t = x
          · subst ht
            have hbb : bb = true := by simpa [equalValues] using ev.symm
            subst hbb
            simp only [hl] at hlit
            simp only [beq_self_eq_true]
            exact chkLeafB_sound hcal sub hsub penv vs K g fs a JL env L j hP hF hL hK hlit
          · have hbb : bb = false := by
              simp [equalValues] at ev; cases bb <;> simp_all
            subst hbb
            simp only [hl] at hlit
            have : (t == x) = false := by simp [ht]
            simp only [this]
            have R := chkLeafArms_sound hcal sub hsub penv vs K g fs (b :: rest) JL env L j s x hP hF hL hK hlit hs
            simpa only [AeneasScalar.evalEnumArmsCalls, List.find?_cons] using R
        · simp [equalValues] at ev
    cases j <;> try (simp at h; done)
    rename_i c y no
    simp only [Bool.and_eq_true] at h
    obtain ⟨⟨⟨hu, hc⟩, ha⟩, hr⟩ := h
    simp only [decide_eq_true_eq] at hu
    obtain ⟨s0, hs0, he⟩ := eqc_spec hc
    simp only [Option.some.injEq] at hs0; subst hs0
    have ev : evalE ctx JL c.expr = some (.bool (decide ((x : Int) = (t : Int)))) := by
      rw [← he]; simp [evalE, hs, equalValues, hu]
    simp only [AeneasScalar.evalEnumArmsCalls, List.find?_cons]
    by_cases ht : t = x
    · subst ht; simp only [beq_self_eq_true]
      refine sim_congr_ev (chkLeafB_sound hcal sub hsub penv vs K g fs a JL env L y hP hF hL hK ha) ⟨0, fun f _ => ?_⟩
      show evalT _ _ _ = _
      rw [evalT_branch_at f c y no ev]; simp
    · have : (t == x) = false := by simp [ht]
      simp only [this]
      have R := chkLeafArms_sound hcal sub hsub penv vs K g fs (b :: rest) JL env L no s x hP hF hL hK hr hs
      simp only [AeneasScalar.evalEnumArmsCalls] at R
      refine sim_congr_ev R ⟨0, fun f _ => ?_⟩
      show evalT _ _ _ = _
      rw [evalT_branch_at f c y no ev]
      have : decide ((x : Int) = (t : Int)) = false := by simp; omega
      rw [this]; rfl
end

end

/-- The unit's resolver runs each inlinable callee's tree (or refuses the arguments). -/
def FnsOk (tab : Tab) (calls : AeneasScalar.CallResolver) : Prop :=
  ∀ f t, tab.fns f = some t → ∀ vs, calls f vs = .fail .undef ∨ calls f vs = AeneasScalar.evalCalls calls vs [] t

theorem leafAt_sound (tab : Tab) (calls : AeneasScalar.CallResolver) (ctx : Ctx) (cal : Callee)
    (hcal : CalSound ctx tab.lax calls cal) (hfn : FnsOk tab calls) :
    ∀ d, SubSound tab calls ctx (leafAt tab cal d)
  | 0 => by
    intro _ _ _ _ _ _ _ _ h _ _ _
    simp [leafAt] at h
  | d + 1 => by
    intro penv' JL vs fs f j K g h hP hF hK
    simp only [leafAt] at h
    cases ht : tab.fns f <;> simp only [ht, Bool.false_eq_true] at h
    rename_i t
    have hL : LocalsRel ctx JL [] [] := ⟨rfl, fun i v e hv _ => by simp at hv⟩
    have out := chkLeafB_sound tab calls ctx cal hcal (leafAt tab cal d) (leafAt_sound tab calls ctx cal hcal hfn d) penv' vs K g fs
      t JL [] [] j hP hF hL hK h
    rcases hfn f t ht vs with hu | heq
    · simp only [hu, bind_tc_fail]; exact sim_undef _ _ _
    · simp only [heq]; exact out

/-! ### `str::parse` -/

/-- `parse().unwrap_or(f)` as a number: the parsed value, or `f`. -/
def parsedNum (sg : Bool) (text : String) (f : Int) : Int :=
  match TextParse.parse sg (utf16 text) with
  | some n => n
  | none => f

theorem parse_units (sg : Bool) (view : Str) :
    TextParse.parse sg (AeneasParse.units view) =
      TextParse.parse sg (utf16 ((AeneasBorrowedText.decode view).getD "")) := by
  rw [AeneasParse.parse_view, ParseHelper.parse_utf16]

theorem evalParseOr_u32 (view : Str) (f : U32) :
    ∃ y : U32, AeneasScalar.evalParseOr false (some (.str view)) (some (.uint f)) = .ok (.uint y) ∧
      (y.val : Int) = parsedNum false ((AeneasBorrowedText.decode view).getD "") f.val := by
  simp only [AeneasScalar.evalParseOr, AeneasParse.fromStrU32, parse_units]
  cases hp : TextParse.parse false (utf16 ((AeneasBorrowedText.decode view).getD "")) with
  | none => exact ⟨f, by simp only [bind_tc_ok]; rfl, by simp [parsedNum, hp]⟩
  | some n =>
    have ht := parse_hasTy hp
    simp only [hasTy, Bool.false_eq_true, ↓reduceIte, u32Max] at ht
    have hc : 0 ≤ n ∧ n ≤ 4294967295 := by omega
    refine ⟨⟨BitVec.ofNat 32 n.toNat⟩, by simp only [hc, and_self, ↓reduceIte, bind_tc_ok]; rfl, ?_⟩
    simp only [parsedNum, hp]
    show ((BitVec.ofNat 32 n.toNat).toNat : Int) = n
    rw [BitVec.toNat_ofNat]
    omega

theorem evalParseOr_i32 (view : Str) (f : I32) :
    ∃ y : I32, AeneasScalar.evalParseOr true (some (.str view)) (some (.signed f)) = .ok (.signed y) ∧
      y.val = parsedNum true ((AeneasBorrowedText.decode view).getD "") f.val := by
  simp only [AeneasScalar.evalParseOr, AeneasParse.fromStrI32, parse_units]
  cases hp : TextParse.parse true (utf16 ((AeneasBorrowedText.decode view).getD "")) with
  | none => exact ⟨f, by simp only [bind_tc_ok]; rfl, by simp [parsedNum, hp]⟩
  | some n =>
    have ht := parse_hasTy hp
    simp only [hasTy, ↓reduceIte] at ht
    have hc : -2147483648 ≤ n ∧ n ≤ 2147483647 := by omega
    refine ⟨⟨BitVec.ofInt 32 n⟩, by simp only [hc, and_self, ↓reduceIte, bind_tc_ok]; rfl, ?_⟩
    simp only [parsedNum, hp]
    show (BitVec.ofInt 32 n).toInt = n
    rw [BitVec.toInt_ofInt]
    simp only [Int.bmod]
    split <;> omega

theorem parseOr_eval (c : Ctx) (JL : List Value) (sg : Bool) (t f : SExpr) (S : String) (fv : Int)
    (ht : evalE c JL t = some (.str S)) (hl : (utf16 S).length < 9007199254740992)
    (hf : evalE c JL f = some (.num fv)) :
    evalT c JL (.let_ (.parseOr sg t (.lit 0)) (.let_ (.parseOr sg t f) (.ret (.local (JL.length + 1))))) =
      .ok (.num (parsedNum sg S fv)) := by
  have e0 : evalE c JL (.parseOr sg t (.lit 0)) = some (.num (parsedNum sg S 0)) := by
    simp only [evalE, ht, hl, ↓reduceIte, parsedNum]
    cases TextParse.parse sg (utf16 S) <;> rfl
  have e1 : ∀ z, evalE c (JL ++ [.num z]) (.parseOr sg t f) = some (.num (parsedNum sg S fv)) := by
    intro z
    have ht' := AeneasJsCoreRead.evalE_append c JL [.num z] t _ ht
    have hf' := AeneasJsCoreRead.evalE_append c JL [.num z] f _ hf
    simp only [evalE, ht', hf', hl, ↓reduceIte, parsedNum]
    cases TextParse.parse sg (utf16 S) <;> rfl
  rw [evalT.eq_def]; simp only [e0]
  rw [evalT.eq_def]; simp only [e1]
  rw [evalT.eq_def]; simp [evalE]

theorem chkParse_sound (tab : Tab) (calls : AeneasScalar.CallResolver) {ctx : Ctx} {penv env : List Ent}
    {JL : List Value} {P L : List AValue} {sg : Bool} {a fb : AExpr} {j : Tree}
    (h : chkParse penv env JL.length sg a fb j = true)
    (hP : ParamsRel ctx JL penv P) (hL : LocalsRel ctx JL env L) :
    Sim tab.lax (VRel tab ctx) (AeneasScalar.evalCalls calls P L (.parseOr sg a fb))
      fun f => evalT { ctx with fuel := f } JL j := by
  unfold chkParse at h
  split at h
  rotate_left
  · cases h
  rename_i sg1 t1 sg2 t2 f m
  simp only [Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨⟨⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩, ht⟩, hf⟩ := h
  obtain ⟨s0, ha0, hs0⟩ := eqc_spec ht
  obtain ⟨f0, hf0, hff⟩ := eqc_spec hf
  simp only [AeneasScalar.evalCalls]
  cases hva : AeneasScalar.evalExpr P L a with
  | none => cases sg <;> exact sim_undef _ _ _
  | some v =>
  obtain ⟨view, rfl, hl, hw⟩ := textParam_sound hP ha0 hva
  have hte : ∀ g, evalE { ctx with fuel := g } JL t1 = some (.str ((AeneasBorrowedText.decode view).getD "")) :=
    fun g => by rw [← hs0, evalE_fuel, hw]
  cases hvf : AeneasScalar.evalExpr P L fb with
  | none => cases sg <;> exact sim_undef _ _ _
  | some vf =>
  cases sg
  · simp only [Bool.false_eq_true, ↓reduceIte] at hf0
    obtain ⟨w, hw', henc⟩ := readE_sound ctx P JL penv env L hP hL fb f0 hf0 vf hvf
    cases vf <;> try exact sim_undef _ _ _
    rename_i x
    simp only [AeneasJsCoreRead.Enc] at henc; subst henc
    obtain ⟨y, hy, hyv⟩ := evalParseOr_u32 view x
    rw [hy]
    refine ⟨fun v hv => ?_, fun e he => by simp at he⟩
    simp only [Result.ok.injEq] at hv; subst hv
    refine ⟨.ok (.num (parsedNum false ((AeneasBorrowedText.decode view).getD "") x.val)), .inl ?_, 0, fun g _ => ?_⟩
    · simp only [AeneasJsCoreRead.Enc, hyv]
    · exact parseOr_eval _ JL false t1 f _ _ (hte g) hl (by rw [← hff, evalE_fuel, hw'])
  · simp only [↓reduceIte] at hf0
    obtain ⟨x, rfl, hw'⟩ := signedParam_sound hP hf0 hvf
    obtain ⟨y, hy, hyv⟩ := evalParseOr_i32 view x
    rw [hy]
    refine ⟨fun v hv => ?_, fun e he => by simp at he⟩
    simp only [Result.ok.injEq] at hv; subst hv
    refine ⟨.ok (.num (parsedNum true ((AeneasBorrowedText.decode view).getD "") x.val)), .inr ⟨y, rfl, ?_⟩, 0, fun g _ => ?_⟩
    · rw [hyv]
    · exact parseOr_eval _ JL true t1 f _ _ (hte g) hl (by rw [← hff, evalE_fuel, hw'])

theorem dense_fields {ctx : Ctx} {JL : List Value} : ∀ {flds : List (Name × SExpr)} {vs : List AValue},
    List.Forall₂ (Den ctx JL) (flds.map Prod.snd) vs →
    ∃ ws, evalFieldsE ctx JL flds = some ws ∧ ws.map Prod.fst = flds.map Prod.fst ∧
      List.Forall₂ (fun p x => Enc ctx x p.2) ws vs
  | [], [], _ => ⟨[], rfl, rfl, .nil⟩
  | (k, s) :: rest, v :: vs, h => by
    simp only [List.map_cons, List.forall₂_cons] at h
    obtain ⟨⟨w, hw, e⟩, r⟩ := h
    obtain ⟨ws, h1, h2, h3⟩ := dense_fields r
    exact ⟨(k, w) :: ws, by simp [evalFieldsE, hw, h1], by simp [h2], .cons e h3⟩
  | [], _ :: _, h => by simp at h
  | _ :: _, [], h => by simp at h

theorem evalFieldsE_fuel (ps : Ctx) (g : Nat) (ls : List Value) :
    ∀ flds : List (Name × SExpr), evalFieldsE { ps with fuel := g } ls flds = evalFieldsE ps ls flds
  | [] => rfl
  | (k, e) :: rest => by simp only [evalFieldsE, evalE_fuel, evalFieldsE_fuel ps g ls rest]

theorem forall2_fill {ctx : Ctx} {x : AValue} {w : Value} (e : Enc ctx x w) :
    ∀ l : List Nat, List.Forall₂ (fun p x' => Enc ctx x' p.2) (l.map fun i => (toString i, w)) (List.replicate l.length x)
  | [] => .nil
  | _ :: l => .cons e (forall2_fill e l)

section
variable (tab : Tab) (calls : AeneasScalar.CallResolver) (ctx : Ctx) (cal : Callee)
  (hcal : CalSound ctx tab.lax calls cal) (hfn : FnsOk tab calls)
include hcal hfn


mutual
theorem chkT_sound : ∀ (t : AeneasScalar.Tree) (penv : List Ent) (env : List Ent) (JL : List Value)
    (P L : List AValue) (j : Tree) (fs : List SExpr), chkT tab cal penv fs env JL.length t j = true →
    ParamsRel ctx JL penv P → LocalsRel ctx JL env L → Facts ctx JL fs →
    Sim tab.lax (VRel tab ctx) (AeneasScalar.evalCalls calls P L t) fun f => evalT { ctx with fuel := f } JL j
  | .ret e, penv, env, JL, P, L, j, fs, h, hP, hL, hF => by
    simp only [chkT, chkRet] at h
    cases hr : readR penv env e <;> simp [hr] at h
    rename_i r
    simp only [AeneasScalar.evalCalls]
    cases hv : AeneasScalar.evalExpr P L e with
    | none => exact sim_undef _ _ _
    | some v =>
      obtain ⟨o0, q, ho⟩ := retOk_sound tab h (readR_sound ctx P JL penv env L hP hL e r hr v hv)
      exact ⟨fun v' hv' => by simp at hv'; subst hv'; exact ⟨o0, q, 0, fun f _ => ho f⟩,
        fun e' he' => by simp at he'⟩
  | .add a b, penv, env, JL, P, L, j, fs, h, hP, hL, hF => by
    cases j <;> try (simp [chkT] at h; done)
    rename_i op sa sb
    cases op <;> simp only [chkT, Bool.and_eq_true, beq_iff_eq, Bool.false_eq_true] at h
    obtain ⟨ha, hb⟩ := h
    have A := arith_out (ctx := ctx) calls hP hL .add a b sa sb ha hb
    refine ⟨fun y hy => ?_, fun e he c => ?_⟩
    · obtain ⟨w, hw, enc, -⟩ := A.1 y (by simpa [AeneasJsCoreRead.opTree] using hy)
      exact ⟨.ok w, .inl enc, 0, fun f _ => by show evalT _ _ _ = _; rw [evalT.eq_2]; simp only [evalE_fuel]; rw [hw]⟩
    · obtain ⟨-, hp⟩ := A.2 e (by simpa [AeneasJsCoreRead.opTree] using he) c.1
      exact ⟨0, fun f _ => by show evalT _ _ _ = _; rw [evalT.eq_2]; simp only [evalE_fuel]; rw [hp]⟩
  | .sub a b, penv, env, JL, P, L, j, fs, h, hP, hL, hF => by
    cases j <;> try (simp [chkT] at h; done)
    rename_i op sa sb
    cases op <;> simp only [chkT, Bool.and_eq_true, beq_iff_eq, Bool.false_eq_true] at h
    obtain ⟨ha, hb⟩ := h
    have A := arith_out (ctx := ctx) calls hP hL .sub a b sa sb ha hb
    refine ⟨fun y hy => ?_, fun e he c => ?_⟩
    · obtain ⟨w, hw, enc, -⟩ := A.1 y (by simpa [AeneasJsCoreRead.opTree] using hy)
      exact ⟨.ok w, .inl enc, 0, fun f _ => by show evalT _ _ _ = _; rw [evalT.eq_2]; simp only [evalE_fuel]; rw [hw]⟩
    · obtain ⟨-, hp⟩ := A.2 e (by simpa [AeneasJsCoreRead.opTree] using he) c.1
      exact ⟨0, fun f _ => by show evalT _ _ _ = _; rw [evalT.eq_2]; simp only [evalE_fuel]; rw [hp]⟩
  | .div a b, penv, env, JL, P, L, j, fs, h, hP, hL, hF => by
    cases j <;> try (simp [chkT] at h; done)
    rename_i op sa sb
    cases op <;> simp only [chkT, Bool.and_eq_true, beq_iff_eq, Bool.false_eq_true] at h
    obtain ⟨ha, hb⟩ := h
    have A := arith_out (ctx := ctx) calls hP hL .div a b sa sb ha hb
    refine ⟨fun y hy => ?_, fun e he c => ?_⟩
    · obtain ⟨w, hw, enc, -⟩ := A.1 y (by simpa [AeneasJsCoreRead.opTree] using hy)
      exact ⟨.ok w, .inl enc, 0, fun f _ => by show evalT _ _ _ = _; rw [evalT.eq_2]; simp only [evalE_fuel]; rw [hw]⟩
    · obtain ⟨-, hp⟩ := A.2 e (by simpa [AeneasJsCoreRead.opTree] using he) c.1
      exact ⟨0, fun f _ => by show evalT _ _ _ = _; rw [evalT.eq_2]; simp only [evalE_fuel]; rw [hp]⟩
  | .rem a b, penv, env, JL, P, L, j, fs, h, hP, hL, hF => by
    cases j <;> try (simp [chkT] at h; done)
    rename_i op sa sb
    cases op <;> simp only [chkT, Bool.and_eq_true, beq_iff_eq, Bool.false_eq_true] at h
    obtain ⟨ha, hb⟩ := h
    have A := arith_out (ctx := ctx) calls hP hL .rem a b sa sb ha hb
    refine ⟨fun y hy => ?_, fun e he c => ?_⟩
    · obtain ⟨w, hw, enc, -⟩ := A.1 y (by simpa [AeneasJsCoreRead.opTree] using hy)
      exact ⟨.ok w, .inl enc, 0, fun f _ => by show evalT _ _ _ = _; rw [evalT.eq_2]; simp only [evalE_fuel]; rw [hw]⟩
    · obtain ⟨-, hp⟩ := A.2 e (by simpa [AeneasJsCoreRead.opTree] using he) c.1
      exact ⟨0, fun f _ => by show evalT _ _ _ = _; rw [evalT.eq_2]; simp only [evalE_fuel]; rw [hp]⟩
  | .mul a b, penv, env, JL, P, L, j, fs, h, hP, hL, hF => by
    cases j <;> try (simp [chkT] at h; done)
    rename_i op sa sb
    cases op <;> simp only [chkT, Bool.and_eq_true, beq_iff_eq, Bool.false_eq_true] at h
    obtain ⟨ha, hb⟩ := h
    have A := arith_out (ctx := ctx) calls hP hL .mul a b sa sb ha hb
    refine ⟨fun y hy => ?_, fun e he c => ?_⟩
    · obtain ⟨w, hw, enc, -⟩ := A.1 y (by simpa [AeneasJsCoreRead.opTree] using hy)
      exact ⟨.ok w, .inl enc, 0, fun f _ => by show evalT _ _ _ = _; rw [evalT.eq_2]; simp only [evalE_fuel]; rw [hw]⟩
    · obtain ⟨-, hp⟩ := A.2 e (by simpa [AeneasJsCoreRead.opTree] using he) c.1
      exact ⟨0, fun f _ => by show evalT _ _ _ = _; rw [evalT.eq_2]; simp only [evalE_fuel]; rw [hp]⟩
  | .branch c y no, penv, env, JL, P, L, j, fs, h, hP, hL, hF => by
    simp only [AeneasScalar.evalCalls]
    cases hb : AeneasScalar.evalCondition P L c with
    | none => exact sim_undef _ _ _
    | some b =>
    have lit : ∀ jj, (match litC penv env c with
        | some true => chkT tab cal penv fs env JL.length y jj
        | some false => chkT tab cal penv fs env JL.length no jj
        | none => false) = true →
        Sim tab.lax (VRel tab ctx) (if b = true then AeneasScalar.evalCalls calls P L y
          else AeneasScalar.evalCalls calls P L no) fun f => evalT { ctx with fuel := f } JL jj := by
      intro jj hj
      cases hl : litC penv env c with
      | none => simp [hl] at hj
      | some b' =>
        obtain rfl := litC_sound hP hL hl hb
        cases b
        · simp only [hl] at hj
          simp only [Bool.false_eq_true, ite_false]
          exact chkT_sound no penv env JL P L jj fs hj hP hL hF
        · simp only [hl] at hj
          simp only [ite_true]
          exact chkT_sound y penv env JL P L jj fs hj hP hL hF
    cases j
    case branch c' y' n' => ?_
    all_goals first
      | (simp only [chkT] at h; exact lit _ h)
      | skip
    simp only [chkT, Bool.or_eq_true, Bool.and_eq_true] at h
    rcases h with (⟨⟨hc, hy⟩, hn⟩ | hneg) | hlit
    rotate_right
    · exact lit _ hlit
    · have ev := branch_cond hP hL hc hb
      cases b
      · simp only [Bool.false_eq_true, ite_false]
        refine sim_congr_ev (sim_skip hF (chkT_sound no penv env JL P L _ fs hn hP hL hF)) ⟨0, fun f _ => ?_⟩
        show evalT _ _ _ = _
        rw [evalT_branch_at f c' y' n' ev]; rfl
      · simp only [ite_true]
        have hF' := facts_branch hP hL hc hb hF
        refine sim_congr_ev (sim_skip hF' (chkT_sound y penv env JL P L _ _ hy hP hL hF'))
          ⟨0, fun f _ => ?_⟩
        show evalT _ _ _ = _
        rw [evalT_branch_at f c' y' n' ev]; rfl
    · cases c' with
      | atom e' =>
        cases e' with
        | not e =>
          simp only [Bool.and_eq_true] at hneg
          obtain ⟨⟨hc, hy⟩, hn⟩ := hneg
          have ev := branch_cond hP hL hc hb
          have ev' : evalE ctx JL (Cond.atom (.not e)).expr = some (.bool !b) := by
            simp only [Cond.expr] at ev ⊢; simp [evalE, ev]
          cases b
          · simp only [Bool.false_eq_true, ite_false]
            refine sim_congr_ev (sim_skip hF (chkT_sound no penv env JL P L _ fs hn hP hL hF)) ⟨0, fun f _ => ?_⟩
            show evalT _ _ _ = _
            rw [evalT_branch_at f _ y' n' ev']; rfl
          · simp only [ite_true]
            have hF' := facts_branch hP hL hc hb hF
            refine sim_congr_ev (sim_skip hF' (chkT_sound y penv env JL P L _ _ hy hP hL hF'))
              ⟨0, fun f _ => ?_⟩
            show evalT _ _ _ = _
            rw [evalT_branch_at f _ y' n' ev']; rfl
        | _ => simp at hneg
      | _ => simp at hneg
  | .bind ty v k, penv, env, JL, P, L, j, fs, h, hP, hL, hF => by
    simp only [chkT] at h
    simp only [AeneasScalar.evalCalls]
    exact chkB_sound v penv env JL P L j _ (fun y => AeneasScalar.evalCalls calls P (L ++ [y]) k) fs h hP hL hF
      (fun env' X j' y hK hL' => sim_skip (facts_append X hF)
        (chkT_sound k penv env' (JL ++ X) P (L ++ [y]) (skipJ fs j') fs hK (paramsRel_append X hP) hL'
          (facts_append X hF)))
  | .panic, penv, env, JL, P, L, j, fs, h, hP, hL, hF => by
    cases j <;> simp [chkT] at h
    exact ⟨fun v hv => by simp [AeneasScalar.evalCalls] at hv,
      fun e he c => ⟨0, fun f _ => by show evalT _ _ _ = _; rw [evalT.eq_5]⟩⟩
  | .loop ty sts init body, penv, env, JL, P, L, j, fs, h, hP, hL, hF => by
    cases j <;> simp only [chkT, Bool.false_eq_true] at h
    rename_i init' body' after
    cases hh : loopHead penv env JL.length init body init' <;> simp only [hh, Bool.false_eq_true] at h
    rename_i r
    simp only [Bool.and_eq_true] at h
    obtain ⟨hS, hret⟩ := h
    obtain ⟨hread, hbelow⟩ := loopHead_spec hh
    have out := loop_entry (lax := tab.lax) calls hP hread hL (fun xs ws hlen hws => by
      have := chkS_sound body penv JL.length init.length r (env ++ stateEnv JL.length init.length) (JL ++ ws)
        P (L ++ xs) (skipJ [] body') [] (by rw [List.length_append, hws.length_eq, hlen]; exact hS)
        (paramsRel_append ws hP) (by rw [← hlen]; exact localsRel_state hL hws) (facts_nil _ _) JL rfl
        ⟨ws, [], by simp, by rw [hws.length_eq, hlen]⟩ hbelow
      exact sim_skip (facts_nil _ _) this) ty sts
    exact sim_tail out fun y ws' _ hr => retOk_sound tab hret hr
  | .call f args, penv, env, JL, P, L, j, fs, h, hP, hL, hF => by
    simp only [chkT] at h
    rw [evalCalls_call_ret calls P L f args]
    refine sim_congr_ev (chkB_sound (.call f args) penv env JL P L (tailBind JL.length j) _ _ fs h hP hL hF
      (fun env' X j' y hK hL' => by
        rw [← hL.1]
        exact chkRet_sound tab calls ctx _ _ env' (JL ++ X) P (L ++ [y]) j' hK (paramsRel_append X hP) hL'))
      ⟨0, fun f _ => (evalT_tailBind _ JL j).symm⟩
  | .shift op a b, penv, env, JL, P, L, j, fs, h, hP, hL, hF => by
    simp only [chkT] at h
    rw [evalCalls_shift_ret calls P L op a b]
    exact chkB_sound (.shift op a b) penv env JL P L j _ _ fs h hP hL hF
      (fun env' X j' y hK hL' => by
        rw [← hL.1]
        exact chkRet_sound tab calls ctx _ _ env' (JL ++ X) P (L ++ [y]) j' hK (paramsRel_append X hP) hL')
  | .byteArith op a b, penv, env, JL, P, L, j, fs, h, hP, hL, hF => by
    simp only [chkT] at h
    rw [evalCalls_byteArith_ret calls P L op a b]
    exact chkB_sound (.byteArith op a b) penv env JL P L j _ _ fs h hP hL hF
      (fun env' X j' y hK hL' => by
        rw [← hL.1]
        exact chkRet_sound tab calls ctx _ _ env' (JL ++ X) P (L ++ [y]) j' hK (paramsRel_append X hP) hL')
  | .longArith op a b, penv, env, JL, P, L, j, fs, h, hP, hL, hF => by
    simp only [chkT] at h
    rw [evalCalls_longArith_ret calls P L op a b]
    exact chkB_sound (.longArith op a b) penv env JL P L j _ _ fs h hP hL hF
      (fun env' X j' y hK hL' => by
        rw [← hL.1]
        exact chkRet_sound tab calls ctx _ _ env' (JL ++ X) P (L ++ [y]) j' hK (paramsRel_append X hP) hL')
  | .matchEnumResult .., _, _, _, _, _, j, _, h, _, _, _ => by simp [chkT] at h
  | .matchOptionalU32 .., _, _, _, _, _, j, _, h, _, _, _ => by simp [chkT] at h
  | .matchOptionalRecord .., _, _, _, _, _, j, _, h, _, _, _ => by simp [chkT] at h
  | .assertFail, penv, env, JL, P, L, j, fs, h, hP, hL, hF => by
    cases j <;> simp [chkT] at h
    exact ⟨fun v hv => by simp [AeneasScalar.evalCalls] at hv,
      fun e he c => ⟨0, fun f _ => by show evalT _ _ _ = _; rw [evalT.eq_5]⟩⟩
  | .wordArrayGet es index, penv, env, JL, P, L, j, fs, h, hP, hL, hF => by
    simp only [chkT] at h
    exact chkArrayRet_sound tab calls ctx es index penv env JL P L j h hP hL
  | .byteSliceGet .., _, _, _, _, _, j, _, h, _, _, _ => by simp [chkT] at h
  | .vectorIndex .., _, _, _, _, _, j, _, h, _, _, _ => by simp [chkT] at h
  | .signedRem .., _, _, _, _, _, j, _, h, _, _, _ => by simp [chkT] at h
  | .trySignedRem .., _, _, _, _, _, j, _, h, _, _, _ => by simp [chkT] at h
  | .arithmetic .., _, _, _, _, _, j, _, h, _, _, _ => by simp [chkT] at h
  | .negate .., _, _, _, _, _, j, _, h, _, _, _ => by simp [chkT] at h
  | .vectorRemoveFront .., _, _, _, _, _, j, _, h, _, _, _ => by simp [chkT] at h
  | .vectorAppend .., _, _, _, _, _, j, _, h, _, _, _ => by simp [chkT] at h
  | .text op a, penv, env, JL, P, L, j, fs, h, hP, hL, hF => by
    cases op <;> try (simp [chkT] at h; done)
    rename_i signed
    cases signed
    rotate_left
    · cases j <;> try (simp [chkT] at h; done)
      rename_i s
      simp only [chkT] at h
      obtain ⟨s0, h0, hs⟩ := eqc_spec h
      cases ha : signedParam? penv a with
      | none => simp [ha] at h0
      | some sa =>
        simp only [ha, Option.map_some, Option.some.injEq] at h0
        subst h0
        simp only [AeneasScalar.evalCalls]
        cases hv : AeneasScalar.evalExpr P L a with
        | none => simp only [AeneasScalar.evalText]; exact sim_undef _ _ _
        | some v =>
          obtain ⟨x, rfl, hw⟩ := signedParam_sound hP ha hv
          have hx : (x.val : Int).natAbs ≤ 9007199254740992 := by
            have h1 := x.hmin; have h2 := x.hmax; simp [I32.min, I32.max] at h1 h2 ⊢; omega
          refine ⟨fun y hy => ?_, fun e he' => by
            simp only [AeneasScalar.evalText] at he'
            simp [pure] at he'⟩
          simp only [AeneasScalar.evalText, pure, Except.pure, Result.ok.injEq] at hy; subst hy
          refine ⟨.ok (.str (AeneasDecimal.text x.val)), by simp [VRel, Enc], 0, fun f _ => ?_⟩
          show evalT _ _ _ = _
          rw [evalT.eq_1, ← hs]
          simp only [evalE, evalE_fuel, hw, binary, hx, ite_true, JsCore.intDecimal, AeneasDecimal.text]
          simp
    cases j <;> try (simp [chkT] at h; done)
    rename_i s
    simp only [chkT] at h
    obtain ⟨s0, h0, hs⟩ := eqc_spec h
    cases ha : readE penv env a with
    | none => simp [ha] at h0
    | some sa =>
      simp only [ha, Option.map_some, Option.some.injEq] at h0
      subst h0
      simp only [AeneasScalar.evalCalls]
      cases hv : AeneasScalar.evalExpr P L a with
      | none => simp only [AeneasScalar.evalText]; exact sim_undef _ _ _
      | some v =>
        obtain ⟨w, hw, he⟩ := readE_sound ctx P JL penv env L hP hL a sa ha v hv
        cases v <;> try (simp only [AeneasScalar.evalText]; exact sim_undef _ _ _)
        rename_i x
        simp only [Enc] at he; subst he
        have hx : (x.val : Int).natAbs ≤ 9007199254740992 := by have := x.hmax; simp [U32.max] at this ⊢; omega
        refine ⟨fun y hy => ?_, fun e he' => by
          simp only [AeneasScalar.evalText] at he'
          simp [pure] at he'⟩
        simp only [AeneasScalar.evalText, pure, Except.pure, Result.ok.injEq] at hy; subst hy
        refine ⟨.ok (.str (AeneasDecimal.text x.val)), by simp [VRel, Enc], 0, fun f _ => ?_⟩
        show evalT _ _ _ = _
        rw [evalT.eq_1, ← hs]
        simp only [evalE, evalE_fuel, hw, binary, hx, ite_true, JsCore.intDecimal, AeneasDecimal.text]
        simp
  | .parseOr sg a fb, penv, env, JL, P, L, j, fs, h, hP, hL, hF => by
    simp only [chkT] at h
    exact chkParse_sound tab calls h hP hL
  | .vectorList el es, penv, env, JL, P, L, j, fs, h, hP, hL, hF => by
    cases j <;> try (simp [chkT] at h; done)
    rename_i flds
    simp only [chkT, Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨hk, he⟩ := h
    simp only [AeneasScalar.evalCalls]
    cases hv : AeneasScalar.evalArguments P L es with
    | none => exact sim_undef _ _ _
    | some vs =>
      have F := readEs_sound_c hP hL he hv
      have hlen : flds.length = vs.length := by simpa using F.length_eq
      obtain ⟨ws, hws, hkeys, hrel⟩ := dense_fields F
      refine ⟨fun y hy => ?_, fun e he' => by simp at he'⟩
      simp only [Result.ok.injEq] at hy; subst hy
      refine ⟨.dense ws, ⟨el, vs, rfl, by rw [hkeys, hk, hlen], hrel⟩, 0, fun f _ => ?_⟩
      show evalT _ _ _ = _
      simp only [evalT, evalFieldsE_fuel, hws]
  | .vectorRepeat el v c, penv, env, JL, P, L, j, fs, h, hP, hL, hF => by
    cases j <;> try (simp [chkT] at h; done)
    rename_i sv sc
    simp only [chkT, Bool.and_eq_true] at h
    obtain ⟨hv1, hc1⟩ := h
    simp only [AeneasScalar.evalCalls]
    cases hx : AeneasScalar.evalExpr P L v with
    | none => simp only [AeneasScalar.evalVectorRepeat]; exact sim_undef _ _ _
    | some x =>
    cases hn : AeneasScalar.evalExpr P L c with
    | none => simp only [AeneasScalar.evalVectorRepeat]; exact sim_undef _ _ _
    | some nv =>
    cases nv <;> try (simp only [AeneasScalar.evalVectorRepeat]; exact sim_undef _ _ _)
    rename_i n
    obtain ⟨wx, ex, encx⟩ := readE_sound_c hP hL hv1 hx
    obtain ⟨wn, en, encn⟩ := readE_sound_c hP hL hc1 hn
    simp only [Enc] at encn; subst encn
    have hb : (n.val : Int) < 4294967296 := by have := n.hmax; simp [U32.max] at this ⊢; omega
    refine ⟨fun y hy => ?_, fun e he' => by simp [AeneasScalar.evalVectorRepeat] at he'⟩
    simp only [AeneasScalar.evalVectorRepeat, Result.ok.injEq] at hy; subst hy
    refine ⟨.dense ((List.range ((n.val : Int).toNat)).map fun i => (toString i, wx)),
      ⟨el, _, rfl, ?_, ?_⟩, 0, fun f _ => ?_⟩
    · simp [List.map_map, Function.comp_def]
    · have := forall2_fill (ctx := ctx) encx (List.range n.val)
      simpa using this
    · show evalT _ _ _ = _
      simp only [evalT, evalE_fuel, ex, en]
      split
      · rfl
      · rename_i hno; exact absurd ⟨by omega, hb⟩ hno
  | .matchOption subj no yes, penv, env, JL, P, L, j, fs, h, hP, hL, hF => by
    cases subj <;> try (simp [chkT] at h; done)
    rename_i i
    simp only [chkT] at h
    simp only [AeneasScalar.evalCalls, AeneasScalar.evalExpr]
    cases hv : L[i]? with
    | none => exact sim_undef _ _ _
    | some v =>
    cases he : env[i]? with
    | none => simp [he] at h
    | some r =>
    have hr := hL.2 i v r hv he
    cases r <;> simp only [he] at h <;> try (simp at h; done)
    · simp only [EntRel] at hr; subst hr
      exact chkT_sound no penv env JL P L j fs h hP hL hF
    · rename_i s
      obtain ⟨x, rfl, hx⟩ := hr
      exact chkT_sound yes penv (env ++ [.scalar s]) JL P (L ++ [x]) j fs h hP
        (localsRel_push hL (show EntRel ctx JL (.scalar s) x from hx)) hF
  | .matchResult subj ok err, penv, env, JL, P, L, j, fs, h, hP, hL, hF => by
    cases subj <;> try (simp [chkT] at h; done)
    rename_i i
    simp only [chkT] at h
    simp only [AeneasScalar.evalCalls, AeneasScalar.evalExpr]
    cases hv : L[i]? with
    | none => exact sim_undef _ _ _
    | some v =>
    cases he : env[i]? with
    | none => simp [he] at h
    | some r =>
    have hr := hL.2 i v r hv he
    cases r <;> simp only [he] at h <;> try (simp at h; done)
    · rename_i s
      obtain ⟨x, rfl, hx⟩ := hr
      exact chkT_sound ok penv (env ++ [.scalar s]) JL P (L ++ [x]) j fs h hP
        (localsRel_push hL (show EntRel ctx JL (.scalar s) x from hx)) hF
    · rename_i s
      obtain ⟨x, rfl, hx⟩ := hr
      exact chkT_sound err penv (env ++ [.scalar s]) JL P (L ++ [x]) j fs h hP
        (localsRel_push hL (show EntRel ctx JL (.scalar s) x from hx)) hF

  | .matchEnum id subj arms, penv, env, JL, P, L, j, fs, h, hP, hL, hF => by
    simp only [chkT] at h
    cases hs : readE penv env subj with
    | none => simp [hs] at h
    | some s =>
    simp only [hs] at h
    simp only [AeneasScalar.evalCalls]
    cases hv : AeneasScalar.evalExpr P L subj with
    | none => simp only [AeneasScalar.evalEnumMatch]; exact sim_undef _ _ _
    | some v =>
    obtain ⟨w, hw, enc⟩ := readE_sound ctx P JL penv env L hP hL subj s hs v hv
    cases v <;> (try (simp only [AeneasScalar.evalEnumMatch]; exact sim_undef _ _ _))
    rename_i actual tag
    simp only [AeneasScalar.evalEnumMatch]
    by_cases ha : actual = id
    · subst ha
      simp only [bne_self_eq_false, Bool.false_eq_true, ite_false]
      simp only [Enc] at enc; subst enc
      exact chkArms_sound arms penv env JL P L j fs s tag.val h hP hL hF hw
    · have : (actual != id) = true := by simp [ha]
      simp only [this, ite_true]; exact sim_undef _ _ _

theorem chkArms_sound : ∀ (arms : List (Nat × AeneasScalar.Tree)) (penv : List Ent) (env : List Ent)
    (JL : List Value) (P L : List AValue) (j : Tree) (fs : List SExpr) (s : SExpr) (x : Nat),
    chkArms tab cal penv fs env JL.length s arms j = true →
    ParamsRel ctx JL penv P → LocalsRel ctx JL env L → Facts ctx JL fs → evalE ctx JL s = some (.num x) →
    Sim tab.lax (VRel tab ctx)
      (match (AeneasScalar.evalEnumArmsCalls calls P L arms).find? (fun arm => arm.1 == x) with
        | some (_, arm) => arm ()
        | none => .fail .undef) fun f => evalT { ctx with fuel := f } JL j
  | [], _, _, _, _, _, _, _, _, _, h, _, _, _, _ => by simp [chkArms] at h
  | [(t, a)], penv, env, JL, P, L, j, fs, s, x, h, hP, hL, hF, hs => by
    simp only [chkArms] at h
    simp only [AeneasScalar.evalEnumArmsCalls, List.find?_cons, List.find?_nil]
    by_cases ht : t = x
    · subst ht; simp only [beq_self_eq_true]
      exact chkT_sound a penv env JL P L j fs h hP hL hF
    · have : (t == x) = false := by simp [ht]
      simp only [this]; exact sim_undef _ _ _
  | (t, a) :: b :: rest, penv, env, JL, P, L, j, fs, s, x, h, hP, hL, hF, hs => by
    simp only [chkArms, Bool.or_eq_true] at h
    rcases h with h | hlit
    rotate_left
    · cases hl : litBool (.equal s (.lit t)) with
      | none => simp [hl] at hlit
      | some bb =>
        have ev : evalE ctx JL (.equal s (.lit t)) = some (.bool bb) := by
          cases hev : evalE ctx JL (.equal s (.lit t)) with
          | none =>
            exfalso
            revert hl hev
            unfold litBool
            split <;> intro hl hev <;> simp_all [evalE, equalValues]
          | some v => rw [litBool_eval hl hev]
        simp only [evalE, hs] at ev
        split at ev
        · rename_i hu
          simp only [AeneasScalar.evalEnumArmsCalls, List.find?_cons]
          by_cases ht : t = x
          · subst ht
            have hbb : bb = true := by simpa [equalValues] using ev.symm
            subst hbb
            simp only [hl] at hlit
            simp only [beq_self_eq_true]
            exact chkT_sound a penv env JL P L j fs hlit hP hL hF
          · have hbb : bb = false := by
              simp [equalValues] at ev; cases bb <;> simp_all
            subst hbb
            simp only [hl] at hlit
            have : (t == x) = false := by simp [ht]
            simp only [this]
            have R := chkArms_sound (b :: rest) penv env JL P L j fs s x hlit hP hL hF hs
            simpa only [AeneasScalar.evalEnumArmsCalls, List.find?_cons] using R
        · simp [equalValues] at ev
    cases j <;> try (simp at h; done)
    rename_i c y no
    simp only [Bool.and_eq_true] at h
    obtain ⟨⟨⟨hu, hc⟩, ha⟩, hr⟩ := h
    simp only [decide_eq_true_eq] at hu
    obtain ⟨s0, hs0, he⟩ := eqc_spec hc
    simp only [Option.some.injEq] at hs0; subst hs0
    have ev : evalE ctx JL c.expr = some (.bool (decide ((x : Int) = (t : Int)))) := by
      rw [← he]; simp [evalE, hs, equalValues, hu]
    simp only [AeneasScalar.evalEnumArmsCalls, List.find?_cons]
    by_cases ht : t = x
    · subst ht; simp only [beq_self_eq_true]
      refine sim_congr_ev (sim_skip hF (chkT_sound a penv env JL P L _ fs ha hP hL hF)) ⟨0, fun f _ => ?_⟩
      show evalT _ _ _ = _
      rw [evalT_branch_at f c y no ev]; simp
    · have : (t == x) = false := by simp [ht]
      simp only [this]
      have R := chkArms_sound (b :: rest) penv env JL P L _ fs s x hr hP hL hF hs
      simp only [AeneasScalar.evalEnumArmsCalls] at R
      refine sim_congr_ev (sim_skip hF R) ⟨0, fun f _ => ?_⟩
      show evalT _ _ _ = _
      rw [evalT_branch_at f c y no ev]
      have : decide ((x : Int) = (t : Int)) = false := by simp; omega
      rw [this]; rfl

theorem chkS_sound : ∀ (s : AeneasScalar.LoopStep) (penv : List Ent) (base k : Nat) (r : Ent)
    (env : List Ent) (JL : List Value) (P L : List AValue) (j : Tree) (fs : List SExpr),
    chkS tab cal penv base k r fs env JL.length s j = true →
    ParamsRel ctx JL penv P → LocalsRel ctx JL env L → Facts ctx JL fs →
    ∀ (JLb : List Value), JLb.length = base → (∃ ws X, JL = JLb ++ ws ++ X ∧ ws.length = k) →
    r.below (base + k) = true →
    Sim tab.lax (SQ ctx JLb k r) (AeneasScalar.evalStepCalls calls P L s) fun f => evalT { ctx with fuel := f } JL j
  | .cont es, penv, base, k, r, env, JL, P, L, j, fs, h, hP, hL, hF, JLb, hb, hJ, hr => by
    cases j <;> simp [chkS] at h
    rename_i ss
    obtain ⟨hs, hk⟩ := h
    simp only [AeneasScalar.evalStepCalls]
    cases hv : AeneasScalar.evalArguments P L es with
    | none => exact sim_undef _ _ _
    | some xs =>
      have F := readEs_sound_c hP hL hs hv
      obtain ⟨ws, hev, hst⟩ := forall2_evalAll F
      have hl : xs.length = k := by
        obtain ⟨s0, h0, hl0⟩ := eqcs_length hs
        rw [← F.length_eq, ← hl0, readEs_length h0, hk]
      refine ⟨fun v hv' => ?_, fun e he => by simp at he⟩
      simp at hv'; subst hv'
      exact ⟨.next ws, ⟨hl, hst⟩, 0, fun f _ => by show evalT _ _ _ = _; rw [evalT.eq_7, evalAll_fuel, hev]⟩
  | .done e, penv, base, k, r, env, JL, P, L, j, fs, h, hP, hL, hF, JLb, hb, hJ, hr => by
    cases j <;> simp [chkS] at h
    rename_i ss
    obtain ⟨ws, X, rfl, hk⟩ := hJ
    simp only [AeneasScalar.evalStepCalls]
    cases hv : AeneasScalar.evalExpr P L e with
    | none => exact sim_undef _ _ _
    | some y =>
      refine ⟨fun v hv' => ?_, fun e he => by simp at he⟩
      simp at hv'; subst hv'
      unfold chkExit at h
      simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at h
      rcases h with ⟨he, rfl⟩ | h
      · have er := readR_sound ctx P _ penv env L hP hL e r he y hv
        refine ⟨.exit ws, ⟨hk, exit_entRel (by rw [hb, hk]; exact hr) er⟩, 0, fun f _ => ?_⟩
        show evalT _ _ _ = _
        rw [evalT.eq_8, evalAll_fuel, ← hb, ← hk, evalAll_stateVars]
      · cases ss with
        | nil => contradiction
        | cons s rest =>
          simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
          obtain ⟨⟨⟨pos, rfl⟩, he⟩, rfl⟩ := h
          have er := readR_sound ctx P _ penv env L hP hL e (.scalar s) he y hv
          obtain ⟨out, len, rel, ev⟩ := evalAll_exit (ctx := ctx) (JL := JLb) (ws := ws) (X := X)
            (s := s) (y := y) (by omega) er
          rw [hb] at rel ev
          refine ⟨.exit out, ⟨len.trans hk, rel⟩, 0, fun f _ => ?_⟩
          show evalT _ _ _ = _
          rw [evalT.eq_8, evalAll_fuel, ← hk, ev]
  | .branch c y no, penv, base, k, r, env, JL, P, L, j, fs, h, hP, hL, hF, JLb, hb, hJ, hr => by
    cases j <;> try (simp [chkS] at h; done)
    rename_i c' y' n'
    simp only [chkS, Bool.or_eq_true, Bool.and_eq_true] at h
    simp only [AeneasScalar.evalStepCalls]
    cases hbb : AeneasScalar.evalCondition P L c with
    | none => exact sim_undef _ _ _
    | some b =>
    rcases h with ⟨⟨hc, hy⟩, hn⟩ | hneg
    · have ev := branch_cond hP hL hc hbb
      cases b
      · simp only [Bool.false_eq_true, ite_false]
        refine sim_congr_ev (sim_skip hF (chkS_sound no penv base k r env JL P L _ fs hn hP hL hF JLb hb hJ hr)) ⟨0, fun f _ => ?_⟩
        show evalT _ _ _ = _
        rw [evalT_branch_at f _ y' n' ev]; rfl
      · simp only [ite_true]
        have hF' := facts_branch hP hL hc hbb hF
        refine sim_congr_ev (sim_skip hF' (chkS_sound y penv base k r env JL P L _ _ hy hP hL hF' JLb hb hJ hr))
          ⟨0, fun f _ => ?_⟩
        show evalT _ _ _ = _
        rw [evalT_branch_at f _ y' n' ev]; rfl
    · cases c' with
      | atom e' =>
        cases e' with
        | not e =>
          simp only [Bool.and_eq_true] at hneg
          obtain ⟨⟨hc, hy⟩, hn⟩ := hneg
          have ev := branch_cond hP hL hc hbb
          have ev' : evalE ctx JL (Cond.atom (.not e)).expr = some (.bool !b) := by
            simp only [Cond.expr] at ev ⊢; simp [evalE, ev]
          cases b
          · simp only [Bool.false_eq_true, ite_false]
            refine sim_congr_ev (sim_skip hF (chkS_sound no penv base k r env JL P L _ fs hn hP hL hF JLb hb hJ hr)) ⟨0, fun f _ => ?_⟩
            show evalT _ _ _ = _
            rw [evalT_branch_at f _ y' n' ev']; rfl
          · simp only [ite_true]
            have hF' := facts_branch hP hL hc hbb hF
            refine sim_congr_ev (sim_skip hF' (chkS_sound y penv base k r env JL P L _ _ hy hP hL hF' JLb hb hJ hr))
              ⟨0, fun f _ => ?_⟩
            show evalT _ _ _ = _
            rw [evalT_branch_at f _ y' n' ev']; rfl
        | _ => simp at hneg
      | _ => simp at hneg
  | .bind ty v b, penv, base, k, r, env, JL, P, L, j, fs, h, hP, hL, hF, JLb, hb, hJ, hr => by
    simp only [chkS] at h
    simp only [AeneasScalar.evalStepCalls]
    exact chkB_sound v penv env JL P L j _ (fun y => AeneasScalar.evalStepCalls calls P (L ++ [y]) b) fs h hP hL hF
      (fun env' X j' y hK hL' => sim_skip (facts_append X hF) <|
        chkS_sound b penv base k r env' (JL ++ X) P (L ++ [y]) (skipJ fs j') fs hK
        (paramsRel_append X hP) hL' (facts_append X hF) JLb hb
        (by obtain ⟨ws, Y, rfl, hk⟩ := hJ; exact ⟨ws, Y ++ X, by simp, hk⟩) hr)
  | .panic, penv, base, k, r, env, JL, P, L, j, fs, h, hP, hL, hF, JLb, hb, hJ, hr => by
    cases j <;> simp [chkS] at h
    exact ⟨fun v hv => by simp [AeneasScalar.evalStepCalls] at hv,
      fun e he c => ⟨0, fun f _ => by show evalT _ _ _ = _; rw [evalT.eq_5]⟩⟩
  | .matchOptionalRecord .., _, _, _, _, _, _, _, _, j, _, h, _, _, _, _, _, _, _ => by simp [chkS] at h
  | .assertFail, penv, base, k, r, env, JL, P, L, j, fs, h, hP, hL, hF, JLb, hb, hJ, hr => by
    cases j <;> simp [chkS] at h
    exact ⟨fun v hv => by simp [AeneasScalar.evalStepCalls] at hv,
      fun e he c => ⟨0, fun f _ => by show evalT _ _ _ = _; rw [evalT.eq_5]⟩⟩

theorem chkB_sound {α : Type} {Q : α → Outcome → Prop} : ∀ (v : AeneasScalar.Tree) (penv : List Ent)
    (env : List Ent) (JL : List Value) (P L : List AValue) (j : Tree) (K : List Ent → Nat → Tree → Bool)
    (g : AValue → Result α) (fs : List SExpr), chkB tab cal penv fs env JL.length v j K = true →
    ParamsRel ctx JL penv P → LocalsRel ctx JL env L → Facts ctx JL fs →
    (∀ env' X j' y, K env' (JL ++ X).length j' = true → LocalsRel ctx (JL ++ X) env' (L ++ [y]) →
      Sim tab.lax Q (g y) fun f => evalT { ctx with fuel := f } (JL ++ X) j') →
    Sim tab.lax Q (do let y ← AeneasScalar.evalCalls calls P L v; g y) fun f => evalT { ctx with fuel := f } JL j
  | .ret e, penv, env, JL, P, L, j, K, g, fs, h, hP, hL, hF, hK => chkB_ret_sound tab calls ctx cal e penv env JL P L j K g fs h hP hL hK
  | .add a b, penv, env, JL, P, L, j, K, g, fs, h, hP, hL, hF, hK => chkB_add_sound tab calls ctx cal a b penv env JL P L j K g fs h hP hL hF hK
  | .sub a b, penv, env, JL, P, L, j, K, g, fs, h, hP, hL, hF, hK => chkB_sub_sound tab calls ctx cal a b penv env JL P L j K g fs h hP hL hK
  | .div a b, penv, env, JL, P, L, j, K, g, fs, h, hP, hL, hF, hK =>
    chkB_divrem_sound tab calls ctx cal .div (.inl rfl) a b penv env JL P L j K g fs h hP hL hK
  | .rem a b, penv, env, JL, P, L, j, K, g, fs, h, hP, hL, hF, hK =>
    chkB_divrem_sound tab calls ctx cal .rem (.inr (.inl rfl)) a b penv env JL P L j K g fs h hP hL hK
  | .mul a b, penv, env, JL, P, L, j, K, g, fs, h, hP, hL, hF, hK =>
    chkB_divrem_sound tab calls ctx cal .mul (.inr (.inr rfl)) a b penv env JL P L j K g fs h hP hL hK
  | .byteSliceGet sl i, penv, env, JL, P, L, j, K, g, fs, h, hP, hL, hF, hK =>
    chkB_byte_sound tab calls ctx cal sl i penv env JL P L j K g fs h hP hL hK
  | .shift op a b, penv, env, JL, P, L, j, K, g, fs, h, hP, hL, hF, hK =>
    chkB_shift_sound tab calls ctx cal op a b penv env JL P L j K g fs h hP hL hK
  | .byteArith op a b, penv, env, JL, P, L, j, K, g, fs, h, hP, hL, hF, hK =>
    chkB_u8_sound tab calls ctx cal op a b penv env JL P L j K g fs h hP hL hK
  | .longArith op a b, penv, env, JL, P, L, j, K, g, fs, h, hP, hL, hF, hK =>
    chkB_u64_sound tab calls ctx cal op a b penv env JL P L j K g fs h hP hL hK
  | .text op a, penv, env, JL, P, L, j, K, g, fs, h, hP, hL, hF, hK =>
    chkB_text_sound tab calls ctx cal op a penv env JL P L j K g fs h hP hL hK
  | .format tpl args, penv, env, JL, P, L, j, K, g, fs, h, hP, hL, hF, hK =>
    chkB_format_sound tab calls ctx cal tpl args penv env JL P L j K g fs h hP hL hK
  | .loop ty sts init body, penv, env, JL, P, L, j, K, g, fs, h, hP, hL, hF, hK => by
    cases j <;> simp only [chkB, Bool.false_eq_true] at h
    rename_i init' body' after
    cases hh : loopHead penv env JL.length init body init' <;> simp only [hh, Bool.false_eq_true] at h
    rename_i r
    simp only [Bool.and_eq_true] at h
    obtain ⟨hS, hk⟩ := h
    obtain ⟨hread, hbelow⟩ := loopHead_spec hh
    have out := loop_entry (lax := tab.lax) calls hP hread hL (fun xs ws hlen hws => by
      have := chkS_sound body penv JL.length init.length r (env ++ stateEnv JL.length init.length) (JL ++ ws)
        P (L ++ xs) (skipJ [] body') [] (by rw [List.length_append, hws.length_eq, hlen]; exact hS)
        (paramsRel_append ws hP) (by rw [← hlen]; exact localsRel_state hL hws) (facts_nil _ _) JL rfl
        ⟨ws, [], by simp, by rw [hws.length_eq, hlen]⟩ hbelow
      exact sim_skip (facts_nil _ _) this) ty sts
    exact sim_after out fun y ws' hl hr =>
      hK (env ++ [r]) ws' after y (by rw [List.length_append, hl]; exact hk)
        (localsRel_push (localsRel_append ws' hL) hr)
  | .call fn args, penv, env, JL, P, L, j, K, g, fs, h, hP, hL, hF, hK => by
    simp only [chkB, Bool.or_eq_true] at h
    rcases h with h | h
    swap
    · cases ht : tab.fns fn <;> simp only [ht] at h
      · simp at h
      rename_i t
      cases hr : readRs penv env args <;> simp only [hr] at h
      · simp at h
      rename_i penv'
      simp only [AeneasScalar.evalCalls]
      cases hv : AeneasScalar.evalArguments P L args with
      | none => simp only [bind_tc_fail]; exact sim_undef _ _ _
      | some vs =>
        have F := readRs_sound ctx P JL penv env L hP hL args penv' hr vs hv
        -- The rest is checked as written, or with a tail checked operation read as a bind.
        obtain ⟨j0, h0, hj0⟩ := tbOr_spec (L := JL) h
        have hL0 : LocalsRel ctx JL [] [] := ⟨rfl, fun i v e hv _ => by simp at hv⟩
        have out := chkLeafB_sound tab calls ctx cal hcal (leafAt tab cal 8) (leafAt_sound tab calls ctx cal hcal hfn 8) penv' vs _ g fs
          t JL [] [] j0 (paramsRel_of_forall2 F) hF hL0 (afterCall_sound tab ctx hL hK) h0
        rcases hfn fn t ht vs with hu | heq
        · simp only [hu, bind_tc_fail]; exact sim_undef _ _ _
        · simp only [heq]
          exact sim_congr_ev out ⟨0, fun f _ => (hj0 _).symm⟩
    cases j <;> simp only [Bool.false_eq_true] at h
    rename_i init' body' after
    cases hr : readRs penv env args <;> simp only [hr, Bool.false_eq_true] at h
    rename_i penv'
    cases hc : cal penv' JL.length fn init' body' <;> simp only [hc, Bool.false_eq_true] at h
    rename_i rk
    obtain ⟨r, k⟩ := rk
    simp only at h
    simp only [AeneasScalar.evalCalls]
    cases hv : AeneasScalar.evalArguments P L args with
    | none => simp only [bind_tc_fail]; exact sim_undef _ _ _
    | some vs =>
      have F := readRs_sound ctx P JL penv env L hP hL args penv' hr vs hv
      have out := hcal penv' JL.length fn init' body' r k hc JL vs rfl (paramsRel_of_forall2 F)
      exact sim_after out fun y ws' hl hr' =>
        hK (env ++ [r]) ws' after y (by rw [List.length_append, hl]; exact h)
          (localsRel_push (localsRel_append ws' hL) hr')
  | .branch c y no, penv, env, JL, P, L, j, K, g, fs, h, hP, hL, hF, hK => by
    cases j <;> try (simp [chkB] at h; done)
    rename_i c' y' n'
    simp only [chkB, Bool.or_eq_true, Bool.and_eq_true] at h
    simp only [AeneasScalar.evalCalls]
    cases hb : AeneasScalar.evalCondition P L c with
    | none => simp only [bind_tc_fail]; exact sim_undef _ _ _
    | some b =>
    rcases h with ⟨⟨hc, hy⟩, hn⟩ | hneg
    · have ev := branch_cond hP hL hc hb
      cases b
      · simp only [Bool.false_eq_true, ite_false]
        refine sim_congr_ev (sim_skip hF (chkB_sound no penv env JL P L _ K g fs hn hP hL hF hK)) ⟨0, fun f _ => ?_⟩
        show evalT _ _ _ = _
        rw [evalT_branch_at f c' y' n' ev]; rfl
      · simp only [ite_true]
        have hF' := facts_branch hP hL hc hb hF
        refine sim_congr_ev (sim_skip hF' (chkB_sound y penv env JL P L _ K g _ hy hP hL hF' hK))
          ⟨0, fun f _ => ?_⟩
        show evalT _ _ _ = _
        rw [evalT_branch_at f c' y' n' ev]; rfl
    · cases c' with
      | atom e' =>
        cases e' with
        | not e =>
          simp only [Bool.and_eq_true] at hneg
          obtain ⟨⟨hc, hy⟩, hn⟩ := hneg
          have ev := branch_cond hP hL hc hb
          have ev' : evalE ctx JL (Cond.atom (.not e)).expr = some (.bool !b) := by
            simp only [Cond.expr] at ev ⊢; simp [evalE, ev]
          cases b
          · simp only [Bool.false_eq_true, ite_false]
            refine sim_congr_ev (sim_skip hF (chkB_sound no penv env JL P L _ K g fs hn hP hL hF hK))
              ⟨0, fun f _ => ?_⟩
            show evalT _ _ _ = _
            rw [evalT_branch_at f _ y' n' ev']; rfl
          · simp only [ite_true]
            have hF' := facts_branch hP hL hc hb hF
            refine sim_congr_ev (sim_skip hF' (chkB_sound y penv env JL P L _ K g _ hy hP hL hF' hK))
              ⟨0, fun f _ => ?_⟩
            show evalT _ _ _ = _
            rw [evalT_branch_at f _ y' n' ev']; rfl
        | _ => simp at hneg
      | _ => simp at hneg
  | .matchEnum .., _, _, _, _, _, j, _, _, _, h, _, _, _, _ => by simp [chkB] at h
  | .matchEnumResult .., _, _, _, _, _, j, _, _, _, h, _, _, _, _ => by simp [chkB] at h
  | .matchOptionalU32 .., _, _, _, _, _, j, _, _, _, h, _, _, _, _ => by simp [chkB] at h
  | .matchOptionalRecord .., _, _, _, _, _, j, _, _, _, h, _, _, _, _ => by simp [chkB] at h
  | .bind .., _, _, _, _, _, j, _, _, _, h, _, _, _, _ => by simp [chkB] at h
  | .panic, _, _, _, _, _, j, _, _, _, h, _, _, _, _ => by
    cases j <;> simp [chkB] at h
    exact sim_seq (fun y hy => by simp [AeneasScalar.evalCalls] at hy)
      (fun e _ _ => ⟨0, fun f _ => by show evalT _ _ _ = _; rw [evalT.eq_5]⟩)
  | .assertFail, _, _, _, _, _, j, _, _, _, h, _, _, _, _ => by
    cases j <;> simp [chkB] at h
    exact sim_seq (fun y hy => by simp [AeneasScalar.evalCalls] at hy)
      (fun e _ _ => ⟨0, fun f _ => by show evalT _ _ _ = _; rw [evalT.eq_5]⟩)
  | .vectorIndex .., _, _, _, _, _, j, _, _, _, h, _, _, _, _ => by simp [chkB] at h
  | .signedRem .., _, _, _, _, _, j, _, _, _, h, _, _, _, _ => by simp [chkB] at h
  | .trySignedRem .., _, _, _, _, _, j, _, _, _, h, _, _, _, _ => by simp [chkB] at h
  | .arithmetic .., _, _, _, _, _, j, _, _, _, h, _, _, _, _ => by simp [chkB] at h
  | .negate .., _, _, _, _, _, j, _, _, _, h, _, _, _, _ => by simp [chkB] at h
  | .vectorRemoveFront .., _, _, _, _, _, j, _, _, _, h, _, _, _, _ => by simp [chkB] at h
  | .vectorAppend .., _, _, _, _, _, j, _, _, _, h, _, _, _, _ => by simp [chkB] at h
  | .matchOption .., _, _, _, _, _, j, _, _, _, h, _, _, _, _ => by simp [chkB] at h
  | .matchResult .., _, _, _, _, _, j, _, _, _, h, _, _, _, _ => by simp [chkB] at h
end

end

/-! ## Inlined callees -/

theorem calleeAt_sound (tab : Tab) (calls : AeneasScalar.CallResolver) (hf : FnsOk tab calls) (ctx : Ctx) :
    ∀ d, CalSound ctx tab.lax calls (calleeAt tab d)
  | 0 => fun _ _ _ _ _ _ _ h => by simp [calleeAt] at h
  | d + 1 => by
    intro penv' n f init' body' r k h JL vs hn hP
    simp only [calleeAt] at h
    cases ht : tab.fns f with
    | none => simp [ht] at h
    | some t =>
    cases t <;> simp only [ht] at h <;> try (simp at h; done)
    rename_i ty sts init body
    cases hh : loopHead penv' [] n init body init' <;> simp only [hh] at h
    · simp at h
    rename_i r'
    split at h
    · rename_i hS
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      obtain ⟨hread, hbelow⟩ := loopHead_spec hh
      subst hn
      have hL : LocalsRel ctx JL [] [] := ⟨rfl, fun i v e hv _ => by simp at hv⟩
      have out := loop_entry (lax := tab.lax) calls hP hread hL (fun xs ws hlen hws => by
        have := chkS_sound tab calls ctx (calleeAt tab d) (calleeAt_sound tab calls hf ctx d) hf body penv'
          JL.length init.length r' ([] ++ stateEnv JL.length init.length) (JL ++ ws) vs ([] ++ xs) (skipJ [] body') []
          (by rw [List.length_append, hws.length_eq, hlen]; exact hS)
          (paramsRel_append ws hP) (by rw [← hlen]; exact localsRel_state hL hws) (facts_nil _ _) JL rfl
          ⟨ws, [], by simp, by rw [hws.length_eq, hlen]⟩ hbelow
        exact sim_skip (facts_nil _ _) this) ty sts
      rcases hf f _ ht vs with hu | heq
      · rw [hu]
        exact ⟨fun y h => by simp at h, fun e h c => by simp at h; exact absurd h.symm c.1⟩
      · rw [heq]; exact out
    · simp at h

/-! ## Exports -/

open AeneasJsCoreRead (Good input tyOf alloc_rel allOk_of)

/-- The parameters of an export, as JavaScript arguments. -/
def params (n : Nat) : List Ent := (List.range n).map (fun i => .scalar (.param i))

/-- A JavaScript value is the same number or Boolean as a scalar Aeneas value. -/
def SameScalar (x : AValue) (p : Value) : Prop :=
  (∀ n, numOf x = some n → p = .num n) ∧ (∀ b, x = .boolean b → p = .bool b)

mutual
/-- A record seen in the heap `h`: an object with the record's field names whose
fields are its fields, objects for record fields and the same number or Boolean
for scalar ones. -/
def RecAt (tab : Tab) (h : Heap) : AValue → Value → Prop
  | .record id vs, w => ∃ a fs, w = .ref a ∧ h[a]? = some (.record fs) ∧
      tab.names id = some (fs.map Prod.fst) ∧ RecsAt tab h fs vs
  | x, p => SameScalar x p
def RecsAt (tab : Tab) (h : Heap) : List (Name × Value) → List AValue → Prop
  | [], [] => True
  | (_, p) :: fs, x :: vs => RecAt tab h x p ∧ RecsAt tab h fs vs
  | _, _ => False
end

theorem recAt_of_enc {tab : Tab} {h : Heap} {ctx : Ctx} {x : AValue} {p : Value} (e : Enc ctx x p) :
    RecAt tab h x p := by
  have s : SameScalar x p := ⟨fun n hn => enc_num e hn, fun b hb => by subst hb; simpa [Enc] using e⟩
  cases x <;> first | (simp [Enc] at e; done) | (simp only [RecAt]; exact s)

theorem recsAt_flat {tab : Tab} {h : Heap} {ctx : Ctx} :
    ∀ {fs : List (Name × Value)} {vs : List AValue}, List.Forall₂ (fun p x => Enc ctx x p.2) fs vs →
      RecsAt tab h fs vs
  | [], [], .nil => trivial
  | (_, _) :: _, _ :: _, .cons e r => ⟨recAt_of_enc e, recsAt_flat r⟩

mutual
theorem recAt_of_rv {tab : Tab} {h : Heap} {ctx : Ctx} :
    ∀ {y : AValue} {rv : RVal} {w : Value}, RVRel tab ctx y rv → RValAt h rv w → RecAt tab h y w
  | y, .val w0, w, e, hw => by
    simp only [RValAt] at hw; subst hw; exact recAt_of_enc e
  | y, .obj fs, w, ⟨id, vs, hy, hn, hr⟩, ⟨a, ws, hw, ha, hws⟩ => by
    subst hy hw
    obtain ⟨hk, hrec⟩ := recsAt_of_rvs hr hws
    simp only [RecAt]
    exact ⟨a, ws, rfl, ha, by rw [hn, hk], hrec⟩
theorem recsAt_of_rvs {tab : Tab} {h : Heap} {ctx : Ctx} :
    ∀ {vs : List AValue} {fs : RVals} {ws : List (Name × Value)}, RVsRel tab ctx vs fs → RValsAt h fs ws →
      rvKeys fs = ws.map Prod.fst ∧ RecsAt tab h ws vs
  | [], .nil, ws, _, hw => by simp only [RValsAt] at hw; subst hw; exact ⟨rfl, trivial⟩
  | v :: vs, .cons k x rest, ws, ⟨e1, e2⟩, ⟨w, ws', hws, a1, a2⟩ => by
    subst hws
    obtain ⟨k2, r2⟩ := recsAt_of_rvs e2 a2
    exact ⟨by simp [rvKeys, k2], recAt_of_rv e1 a1, r2⟩
  | [], .cons .., _, e, _ => by simp [RVsRel] at e
  | _ :: _, .nil, _, e, _ => by simp [RVsRel] at e
end

/-- A payload enum's record seen in the heap `h`: a fresh
`{ $tag: "Variant", field: value, … }` for the variant its tag names, each
field the same number or Boolean as the record slot the variant reads. -/
def PayAt (tab : Tab) (h : Heap) (v : AValue) (w : Value) : Prop :=
  ∃ id vs vw w0, ∃ k : Nat, ∃ nm fl xs a ws, v = .record id vs ∧ tab.views id = some vw ∧
    vs.head? = some w0 ∧ SameScalar w0 (.num k) ∧ vw[k]? = some (nm, fl) ∧ pick vs fl = some xs ∧
    w = .ref a ∧ h[a]? = some (.record (("$tag", .str nm) :: ws)) ∧ ws.map Prod.fst = fl.map Prod.fst ∧
    List.Forall₂ (fun p x => SameScalar x p.2) ws xs

theorem sameScalar_of_enc {ctx : Ctx} {x : AValue} {p : Value} (e : Enc ctx x p) : SameScalar x p :=
  ⟨fun n hn => enc_num e hn, fun b hb => by subst hb; simpa [Enc] using e⟩

theorem sameScalars_of_enc {ctx : Ctx} : ∀ {ws : List (Name × Value)} {xs : List AValue},
    List.Forall₂ (fun p x => Enc ctx x p.2) ws xs → List.Forall₂ (fun p x => SameScalar x p.2) ws xs
  | [], [], .nil => .nil
  | _ :: _, _ :: _, .cons e r => .cons (sameScalar_of_enc e) (sameScalars_of_enc r)

/-- What a JavaScript call returns for an Aeneas value: the same number or
Boolean, a fresh object with the record's field names and values (objects for
record fields), `null` for `None`, `undefined` for `()`, or a fresh
`{ value: x }` for `Some(x)`, and a packed `{ ok, err }` of option slots for
`Ok(x)`/`Err(e)`. -/
def Returns (tab : Tab) (v : AValue) (w : Value) (h : Heap) : Prop :=
  (∀ x, numOf v = some x → w = .num x) ∧ (∀ b, v = .boolean b → w = .bool b) ∧
  (∀ id vs, v = .record id vs → RecAt tab h v w ∨ PayAt tab h v w) ∧
  (v = .optNone → w = .null) ∧ (∀ u, v = .unit u → w = .undef) ∧
  (∀ id x, v = .enumeration id x → w = .num x.val) ∧
  (∀ x, v = .optSome x → ∃ a p, w = .ref a ∧ h[a]? = some (.record [("value", p)]) ∧ SameScalar x p) ∧
  (∀ x, v = .resOk x → ∃ a b p, w = .ref a ∧ h[a]? = some (.record [("ok", .ref b), ("err", .null)]) ∧
    h[b]? = some (.record [("value", p)]) ∧ SameScalar x p) ∧
  (∀ x, v = .resErr x → ∃ a b p, w = .ref a ∧ h[a]? = some (.record [("ok", .null), ("err", .ref b)]) ∧
    h[b]? = some (.record [("value", p)]) ∧ SameScalar x p) ∧
  (∀ x, v = .long x → w = .big x.val) ∧
  -- A `String` is the JavaScript string of the same characters.
  (∀ t, v = .string t → w = .str t) ∧
  (∀ x : I32, v = .signed x → w = .num x.val) ∧
  -- A `Vec` is a fresh dense array of the same elements.
  (∀ el vals, v = .vector el vals → ∃ a fs, w = .ref a ∧ h[a]? = some (.dense fs) ∧
    fs.map Prod.fst = (List.range vals.length).map toString ∧ List.Forall₂ (fun p x => SameScalar x p.2) fs vals)

theorem enc_bool {ctx : Ctx} {v : AValue} {w : Value} {b : Bool} (he : Enc ctx v w) (hb : v = .boolean b) :
    w = .bool b := by subst hb; simpa [Enc] using he

/-- The export theorem for a tree that evaluates as the executor's tree, given
how the arguments are allocated and that the checker relates the trees. -/
theorem export_core_sim {k : Nat} {prog : Program} {path : String} {exported : Name} {tys : List Ty}
    {target : Tree} (hcomp : ∃ t, symExport k prog path exported tys = some t ∧ ∀ ps, evalT ps [] t = evalT ps [] target)
    (tab : Tab) (calls : AeneasScalar.CallResolver)
    {src : AeneasScalar.Tree}
    (args : List AValue) (inp : List Input) (ws : List Value) (h' : Heap)
    (hal : allocateAll [] inp = (ws, [] ++ h'))
    (S : Sim tab.lax (VRel tab ⟨ws, [] ++ h', 0⟩) (AeneasScalar.evalCalls calls args [] src)
      (fun f => evalT { (⟨ws, [] ++ h', 0⟩ : Ctx) with fuel := f } [] target))
    (typed : allOk ([] ++ h') (pad tys.length ws) tys = true) :
    (∀ v, AeneasScalar.evalCalls calls args [] src = .ok v →
      ∃ fuel w h, callExport fuel prog path exported inp = .ok (w, h) ∧ Returns tab v w h) ∧
    (∀ e, AeneasScalar.evalCalls calls args [] src = .fail e → Claim tab.lax e →
      ∃ fuel, callExport fuel prog path exported inp = .error .thrown) := by
  obtain ⟨t, hts, he⟩ := hcomp
  have hres : ∀ f, match evalT ⟨ws, [] ++ h', f⟩ [] target with
      | .ok v => ∃ f h, callExport f prog path (exported) inp = .ok (v, h)
      | .record fs => ∃ f h a, callExport f prog path exported inp = .ok (.ref a, h) ∧
          h[a]? = some (.record fs)
      | .obj rv => ∃ f h w, callExport f prog path exported inp = .ok (w, h) ∧
          RValAt h (.obj rv) w
      | .dense fs => ∃ f h a, callExport f prog path exported inp = .ok (.ref a, h) ∧
          h[a]? = some (.dense fs)
      | .panic => ∃ f, callExport f prog path exported inp = .error .thrown
      | _ => True := by
    intro f
    have := (symExport_sound hts inp).1 (by rw [hal]; exact typed) f
    rw [he, hal] at this
    exact this
  refine ⟨fun v hv => ?_, fun e hfail c => ?_⟩
  · obtain ⟨o0, q, f0, hf0⟩ := S.1 v hv
    have hx := hres f0
    have e0 : evalT ⟨ws, [] ++ h', f0⟩ [] target = o0 := hf0 f0 (Nat.le_refl _)
    rw [e0] at hx
    cases o0 <;> simp only [VRel] at q <;> try exact q.elim
    · rename_i w
      obtain ⟨fu, hh, hcall⟩ := hx
      rcases q with q | ⟨x, rfl, rfl⟩
      rotate_left
      · refine ⟨fu, _, hh, hcall, ⟨fun x hx => by simp [numOf] at hx, fun b hb => by simp at hb,
          fun id' vs' hv' => by simp at hv', fun hv' => by simp at hv', fun u hv' => by simp at hv',
          fun _ _ hv' => by simp at hv', fun x hv' => by simp at hv', fun x hv' => by simp at hv',
          fun x hv' => by simp at hv', fun x hv' => by simp at hv', fun s hv' => by simp at hv',
          fun x' hv' => by cases hv'; rfl,
            fun el vals hv' => by simp at hv'⟩⟩
      refine ⟨fu, w, hh, hcall, ⟨fun x hx => enc_num q hx, fun b hb => enc_bool q hb, fun id vs hv' => ?_,
        fun hv' => ?_, fun u hv' => ?_, fun id x hv' => ?_, fun x hv' => ?_, fun x hv' => ?_, fun x hv' => ?_,
        fun x hv' => ?_, fun s hv' => ?_, fun x hv' => by subst hv'; simp [Enc] at q,
        fun el vals hv' => by subst hv'; simp [Enc] at q⟩⟩
      · subst hv'; simp [Enc] at q
      · subst hv'; simp only [Enc] at q; exact q
      · subst hv'; exact q
      · subst hv'; exact q
      · subst hv'; simp [Enc] at q
      · subst hv'; simp [Enc] at q
      · subst hv'; simp [Enc] at q
      · subst hv'; exact q
      · subst hv'; simpa [Enc] using q
    · rename_i fs
      obtain ⟨fu, hh, a, hcall, ha⟩ := hx
      rcases q with ⟨id, vs, rfl, hn, hrel⟩ | ⟨x, p, rfl, rfl, e⟩ |
          ⟨id, vs, vw, w0, kk, nm, fl, xs, ws', rfl, hvw, h0, et, hk, hxs, rfl, hkeys, hrel⟩
      · refine ⟨fu, .ref a, hh, hcall, ⟨fun x hx => by simp [numOf] at hx, fun b hb => by simp at hb,
          fun id' vs' hv' => ?_, fun hv' => by simp at hv', fun u hv' => by simp at hv',
          fun _ _ hv' => by simp at hv', fun x hv' => by simp at hv', fun x hv' => by simp at hv',
          fun x hv' => by simp at hv', fun x hv' => by simp at hv', fun s hv' => by simp at hv', fun x hv' => by simp at hv',
            fun el vals hv' => by simp at hv'⟩⟩
        simp only [AeneasScalar.Value.record.injEq] at hv'
        obtain ⟨rfl, rfl⟩ := hv'
        left
        simp only [RecAt]
        exact ⟨a, fs, rfl, ha, hn, recsAt_flat hrel⟩
      · refine ⟨fu, .ref a, hh, hcall, ⟨fun x hx => by simp [numOf] at hx, fun b hb => by simp at hb,
          fun id' vs' hv' => by simp at hv', fun hv' => by simp at hv', fun u hv' => by simp at hv',
          fun _ _ hv' => by simp at hv', fun x' hv' => ?_, fun x hv' => by simp at hv',
          fun x hv' => by simp at hv', fun x hv' => by simp at hv', fun s hv' => by simp at hv', fun x hv' => by simp at hv',
            fun el vals hv' => by simp at hv'⟩⟩
        simp only [AeneasScalar.Value.optSome.injEq] at hv'; subst hv'
        exact ⟨a, p, rfl, ha, fun n hn => enc_num e hn, fun b hb => enc_bool e hb⟩
      · refine ⟨fu, .ref a, hh, hcall, ⟨fun x hx => by simp [numOf] at hx, fun b hb => by simp at hb,
          fun id' vs' hv' => ?_, fun hv' => by simp at hv', fun u hv' => by simp at hv',
          fun _ _ hv' => by simp at hv', fun x hv' => by simp at hv', fun x hv' => by simp at hv',
          fun x hv' => by simp at hv', fun x hv' => by simp at hv', fun s hv' => by simp at hv', fun x hv' => by simp at hv',
            fun el vals hv' => by simp at hv'⟩⟩
        simp only [AeneasScalar.Value.record.injEq] at hv'
        obtain ⟨rfl, rfl⟩ := hv'
        right
        exact ⟨id, vs, vw, w0, kk, nm, fl, xs, a, ws', rfl, hvw, h0, sameScalar_of_enc et, hk, hxs, rfl, ha,
          hkeys, sameScalars_of_enc hrel⟩
    · rename_i rv
      obtain ⟨fu, hh, w, hcall, hw⟩ := hx
      rcases q with q | q
      · have hy := recAt_of_rv q hw
        obtain ⟨id, vs, rfl, hn, hr⟩ := q
        refine ⟨fu, w, hh, hcall, ⟨fun x hx => by simp [numOf] at hx, fun b hb => by simp at hb,
          fun id' vs' hv' => .inl hy, fun hv' => by simp at hv', fun u hv' => by simp at hv',
          fun _ _ hv' => by simp at hv', fun x hv' => by simp at hv', fun x hv' => by simp at hv',
          fun x hv' => by simp at hv', fun x hv' => by simp at hv', fun s hv' => by simp at hv', fun x hv' => by simp at hv',
            fun el vals hv' => by simp at hv'⟩⟩
      · rcases q with ⟨x, w0, rfl, rfl, e⟩ | ⟨x, w0, rfl, rfl, e⟩
        · obtain ⟨a, ws, rfl, ha, w1, ws1, rfl, ⟨b, ws2, rfl, hb, w2, ws3, rfl, rfl, rfl⟩, w3, ws4, rfl, rfl, rfl⟩ := hw
          refine ⟨fu, .ref a, hh, hcall, ⟨fun x hx => by simp [numOf] at hx, fun b hb => by simp at hb,
            fun id' vs' hv' => by simp at hv', fun hv' => by simp at hv', fun u hv' => by simp at hv',
            fun _ _ hv' => by simp at hv', fun x hv' => by simp at hv', fun x' hv' => ?_,
            fun x hv' => by simp at hv', fun x hv' => by simp at hv', fun s hv' => by simp at hv', fun x hv' => by simp at hv',
            fun el vals hv' => by simp at hv'⟩⟩
          simp only [AeneasScalar.Value.resOk.injEq] at hv'; subst hv'
          exact ⟨a, b, _, rfl, ha, hb, fun n hn => enc_num e hn, fun b hb => enc_bool e hb⟩
        · obtain ⟨a, ws, rfl, ha, w1, ws1, rfl, rfl, w3, ws4, rfl, ⟨b, ws2, rfl, hb, w2, ws3, rfl, rfl, rfl⟩, rfl⟩ := hw
          refine ⟨fu, .ref a, hh, hcall, ⟨fun x hx => by simp [numOf] at hx, fun b hb => by simp at hb,
            fun id' vs' hv' => by simp at hv', fun hv' => by simp at hv', fun u hv' => by simp at hv',
            fun _ _ hv' => by simp at hv', fun x hv' => by simp at hv', fun x hv' => by simp at hv',
            fun x' hv' => ?_, fun x hv' => by simp at hv', fun s hv' => by simp at hv', fun x hv' => by simp at hv',
            fun el vals hv' => by simp at hv'⟩⟩
          simp only [AeneasScalar.Value.resErr.injEq] at hv'; subst hv'
          exact ⟨a, b, _, rfl, ha, hb, fun n hn => enc_num e hn, fun b hb => enc_bool e hb⟩
    · rename_i fs
      obtain ⟨fu, hh, a, hcall, ha⟩ := hx
      obtain ⟨el, vals, rfl, hk, hrel⟩ := q
      refine ⟨fu, .ref a, hh, hcall, ⟨fun x hx => by simp [numOf] at hx, fun b hb => by simp at hb,
        fun id' vs' hv' => by simp at hv', fun hv' => by simp at hv', fun u hv' => by simp at hv',
        fun _ _ hv' => by simp at hv', fun x hv' => by simp at hv', fun x hv' => by simp at hv',
        fun x hv' => by simp at hv', fun x hv' => by simp at hv', fun s hv' => by simp at hv', fun x hv' => by simp at hv',
        fun el' vals' hv' => ?_⟩⟩
      simp only [AeneasScalar.Value.vector.injEq] at hv'
      obtain ⟨rfl, rfl⟩ := hv'
      exact ⟨a, fs, rfl, ha, hk, sameScalars_of_enc hrel⟩
  · obtain ⟨f0, hf0⟩ := S.2 e hfail c
    have hx := hres f0
    rw [show evalT ⟨ws, [] ++ h', f0⟩ [] target = .panic from hf0 f0 (Nat.le_refl _)] at hx
    exact hx

theorem export_core {k : Nat} {prog : Program} {path : String} {exported : Name} {tys : List Ty}
    {target : Tree} (hcomp : ∃ t, symExport k prog path exported tys = some t ∧ ∀ ps, evalT ps [] t = evalT ps [] target)
    (tab : Tab) (calls : AeneasScalar.CallResolver) (hf : FnsOk tab calls) (d : Nat)
    {src : AeneasScalar.Tree} (penv : List Ent) (hck : chkT tab (calleeAt tab d) penv [] [] 0 src target = true)
    (args : List AValue) (inp : List Input) (ws : List Value) (h' : Heap)
    (hal : allocateAll [] inp = (ws, [] ++ h'))
    (hP : ParamsRel ⟨ws, [] ++ h', 0⟩ [] penv args)
    (typed : allOk ([] ++ h') (pad tys.length ws) tys = true) :
    (∀ v, AeneasScalar.evalCalls calls args [] src = .ok v →
      ∃ fuel w h, callExport fuel prog path exported inp = .ok (w, h) ∧ Returns tab v w h) ∧
    (∀ e, AeneasScalar.evalCalls calls args [] src = .fail e → Claim tab.lax e →
      ∃ fuel, callExport fuel prog path exported inp = .error .thrown) :=
  export_core_sim hcomp tab calls args inp ws h' hal
    (chkT_sound tab calls _ (calleeAt tab d) (calleeAt_sound tab calls hf _ d) hf src _ [] [] args []
      target [] hck hP ⟨rfl, fun i v e hv _ => by simp at hv⟩ (facts_nil _ _)) typed

/-- The export theorem for a tree that evaluates as the executor's tree. -/
theorem export_sound_of {k : Nat} {prog : Program} {path : String} {exported : Name} {tys : List Ty}
    {target : Tree} (hcomp : ∃ t, symExport k prog path exported tys = some t ∧ ∀ ps, evalT ps [] t = evalT ps [] target)
    (tab : Tab) (calls : AeneasScalar.CallResolver) (hf : FnsOk tab calls) (d : Nat)
    {src : AeneasScalar.Tree} (hck : chkT tab (calleeAt tab d) (params tys.length) [] [] 0 src target = true)
    (args : List AValue) (good : ∀ v ∈ args, Good v) (htys : args.map tyOf = tys) :
    (∀ v, AeneasScalar.evalCalls calls args [] src = .ok v →
      ∃ fuel w h, callExport fuel prog path exported (args.map input) = .ok (w, h) ∧ Returns tab v w h) ∧
    (∀ e, AeneasScalar.evalCalls calls args [] src = .fail e → Claim tab.lax e →
      ∃ fuel, callExport fuel prog path exported (args.map input) = .error .thrown) := by
  subst htys
  obtain ⟨ws, h', hal, hlen, hr⟩ := alloc_rel args [] good
  let ctx : Ctx := ⟨ws, [] ++ h', 0⟩
  have hP : ParamsRel ctx [] (params (args.map tyOf).length) args := by
    intro i v s hv hs
    simp only [params, List.length_map, List.getElem?_map, List.getElem?_range (List.getElem?_eq_some_iff.mp hv).1,
      Option.map_some, Option.some.injEq] at hs
    subst hs
    obtain ⟨w, hw, e⟩ := hr i v hv
    exact ⟨w, by simp [evalE, ctx, hw], e ctx (fun a x hx => hx)⟩
  have typed : allOk ([] ++ h') (pad (args.map tyOf).length ws) (args.map tyOf) = true := by
    simp only [List.length_map]
    rw [← hlen, AeneasJsCoreSound.pad_length]
    exact allOk_of ctx args ws hlen good (fun i v hv => by
      obtain ⟨w, hw, e⟩ := hr i v hv
      exact ⟨w, hw, e ctx (fun a x hx => hx)⟩)
  exact export_core hcomp tab calls hf d _ hck args _ ws h' hal hP typed

/-- The checker on an executor tree, or failing that on the tree with repeated
checked operations reusing their first result (`Tree.reuse`: the emitter may
call a pure helper twice where Aeneas binds its result once). -/
def chkTop (tab : Tab) (cal : Callee) (penv : List Ent) (src : AeneasScalar.Tree) (target : Tree) : Bool :=
  chkT tab cal penv [] [] 0 src target || chkT tab cal penv [] [] 0 src target.reuse

/-- **Generic export theorem.** If the executor computes a tree that the checker
accepts against an Aeneas tree, then on every argument list of `u32`, Boolean and
byte-slice arguments, calling the export returns what the Aeneas tree returns,
and throws where it fails with a claimed error. -/
theorem export_sound {k : Nat} {prog : Program} {path : String} {exported : Name} {tys : List Ty}
    {target : Tree} (hc : (symExport k prog path exported tys).map Tree.canon = some target.canon)
    (tab : Tab) (calls : AeneasScalar.CallResolver) (hf : FnsOk tab calls) (d : Nat)
    {src : AeneasScalar.Tree} (hck : chkTop tab (calleeAt tab d) (params tys.length) src target = true)
    (args : List AValue) (good : ∀ v ∈ args, Good v) (htys : args.map tyOf = tys) :
    (∀ v, AeneasScalar.evalCalls calls args [] src = .ok v →
      ∃ fuel w h, callExport fuel prog path exported (args.map input) = .ok (w, h) ∧ Returns tab v w h) ∧
    (∀ e, AeneasScalar.evalCalls calls args [] src = .fail e → Claim tab.lax e →
      ∃ fuel, callExport fuel prog path exported (args.map input) = .error .thrown) := by
  obtain ⟨t, hts, he⟩ := AeneasJsCoreScalar.computes hc
  rcases Bool.or_eq_true_iff.mp hck with h | h
  · exact export_sound_of ⟨t, hts, he⟩ tab calls hf d h args good htys
  · exact export_sound_of ⟨t, hts, fun ps => by rw [he, reuse_evalT]⟩ tab calls hf d h args good htys

/-! ## Single-function units -/

/-- The resolver of a unit with no calls. -/
def noCalls : AeneasScalar.CallResolver := fun _ _ => .fail .undef

mutual
theorem evalWith_eq (P : List AValue) : ∀ (L : List AValue) (t : AeneasScalar.Tree),
    AeneasScalar.evalWith P L t = AeneasScalar.evalCalls noCalls P L t
  | L, .ret _ => by (simp only [AeneasScalar.evalWith, AeneasScalar.evalCalls]) <;> rfl
  | L, .add _ _ => by (simp only [AeneasScalar.evalWith, AeneasScalar.evalCalls]) <;> rfl
  | L, .sub _ _ => by (simp only [AeneasScalar.evalWith, AeneasScalar.evalCalls]) <;> rfl
  | L, .div _ _ => by (simp only [AeneasScalar.evalWith, AeneasScalar.evalCalls]) <;> rfl
  | L, .rem _ _ => by (simp only [AeneasScalar.evalWith, AeneasScalar.evalCalls]) <;> rfl
  | L, .mul _ _ => by (simp only [AeneasScalar.evalWith, AeneasScalar.evalCalls]) <;> rfl
  | L, .branch _ y n => by
    (simp only [AeneasScalar.evalWith, AeneasScalar.evalCalls, evalWith_eq P L y, evalWith_eq P L n]) <;> rfl
  | L, .matchEnum _ _ arms => by
    simp only [AeneasScalar.evalWith, AeneasScalar.evalCalls, evalEnumArms_eq P L arms]
  | L, .matchEnumResult _ _ _ ok err => by
    simp only [AeneasScalar.evalWith, AeneasScalar.evalCalls]
    congr 1
    · funext x; exact evalWith_eq P _ ok
    · funext x; exact evalWith_eq P _ err
  | L, .matchOptionalU32 _ present absent => by
    simp only [AeneasScalar.evalWith, AeneasScalar.evalCalls]
    congr 1
    · funext x; exact evalWith_eq P _ present
    · funext x; exact evalWith_eq P _ absent
  | L, .matchOptionalRecord _ _ _ present absent => by
    simp only [AeneasScalar.evalWith, AeneasScalar.evalCalls]
    congr 1
    · funext x; exact evalWith_eq P _ present
    · funext x; exact evalWith_eq P _ absent
  | L, .bind _ v b => by
    simp only [AeneasScalar.evalWith, AeneasScalar.evalCalls, evalWith_eq P L v]
    refine congrArg₂ _ (by rfl) (funext fun y => ?_)
    exact evalWith_eq P _ b
  | L, .panic => by simp only [AeneasScalar.evalWith, AeneasScalar.evalCalls]
  | L, .assertFail => by simp only [AeneasScalar.evalWith, AeneasScalar.evalCalls]
  | L, .call _ _ => by
    simp only [AeneasScalar.evalWith, AeneasScalar.evalCalls]
    split <;> rfl
  | L, .byteSliceGet _ _ => by (simp only [AeneasScalar.evalWith, AeneasScalar.evalCalls]) <;> rfl
  | L, .wordArrayGet _ _ => by simp only [AeneasScalar.evalWith, AeneasScalar.evalCalls]
  | L, .byteArith _ _ _ => by (simp only [AeneasScalar.evalWith, AeneasScalar.evalCalls]) <;> rfl
  | L, .longArith _ _ _ => by (simp only [AeneasScalar.evalWith, AeneasScalar.evalCalls]) <;> rfl
  | L, .vectorIndex _ _ _ => by simp only [AeneasScalar.evalWith, AeneasScalar.evalCalls]
  | L, .signedRem _ _ => by (simp only [AeneasScalar.evalWith, AeneasScalar.evalCalls]) <;> rfl
  | L, .trySignedRem _ _ => by simp only [AeneasScalar.evalWith, AeneasScalar.evalCalls]
  | L, .arithmetic _ _ _ => by simp only [AeneasScalar.evalWith, AeneasScalar.evalCalls]
  | L, .negate _ => by simp only [AeneasScalar.evalWith, AeneasScalar.evalCalls]
  | L, .shift _ _ _ => by simp only [AeneasScalar.evalWith, AeneasScalar.evalCalls]
  | L, .vectorRemoveFront _ _ _ => by simp only [AeneasScalar.evalWith, AeneasScalar.evalCalls]
  | L, .vectorAppend _ _ _ => by simp only [AeneasScalar.evalWith, AeneasScalar.evalCalls]
  | L, .text _ _ => by simp only [AeneasScalar.evalWith, AeneasScalar.evalCalls]
  | L, .mapContains _ _ => by simp only [AeneasScalar.evalWith, AeneasScalar.evalCalls]
  | L, .mapLen _ => by simp only [AeneasScalar.evalWith, AeneasScalar.evalCalls]
  | L, .mapInsert _ _ _ _ => by simp only [AeneasScalar.evalWith, AeneasScalar.evalCalls]
  | L, .mapNew => by simp only [AeneasScalar.evalWith, AeneasScalar.evalCalls]
  | L, .format _ _ => by simp only [AeneasScalar.evalWith, AeneasScalar.evalCalls]
  | L, .parseOr _ _ _ => by simp only [AeneasScalar.evalWith, AeneasScalar.evalCalls]
  | L, .vectorList _ _ => by simp only [AeneasScalar.evalWith, AeneasScalar.evalCalls]; rfl
  | L, .vectorRepeat _ _ _ => by simp only [AeneasScalar.evalWith, AeneasScalar.evalCalls]
  | L, .stringEdit _ _ _ => by simp only [AeneasScalar.evalWith, AeneasScalar.evalCalls]
  | L, .loop _ _ init body => by
    simp only [AeneasScalar.evalWith, AeneasScalar.evalCalls]
    generalize AeneasScalar.evalArguments P L init = o
    cases o with
    | none => rfl
    | some vs =>
      show loop _ vs = loop _ vs
      congr 1; funext st; exact evalStepWith_eq P _ body
  | L, .matchOption subj no yes => by
    simp only [AeneasScalar.evalWith, AeneasScalar.evalCalls, evalWith_eq P L no]
    generalize AeneasScalar.evalExpr P L subj = o
    cases o with
    | none => rfl
    | some v => cases v <;> first | rfl | exact evalWith_eq P _ yes
  | L, .matchResult subj ok err => by
    simp only [AeneasScalar.evalWith, AeneasScalar.evalCalls]
    generalize AeneasScalar.evalExpr P L subj = o
    cases o with
    | none => rfl
    | some v => cases v <;> first | rfl | exact evalWith_eq P _ ok | exact evalWith_eq P _ err

theorem evalStepWith_eq (P : List AValue) : ∀ (L : List AValue) (s : AeneasScalar.LoopStep),
    AeneasScalar.evalStepWith P L s = AeneasScalar.evalStepCalls noCalls P L s
  | L, .cont _ => by (simp only [AeneasScalar.evalStepWith, AeneasScalar.evalStepCalls]) <;> rfl
  | L, .done _ => by (simp only [AeneasScalar.evalStepWith, AeneasScalar.evalStepCalls]) <;> rfl
  | L, .branch _ y n => by
    (simp only [AeneasScalar.evalStepWith, AeneasScalar.evalStepCalls, evalStepWith_eq P L y,
      evalStepWith_eq P L n]) <;> rfl
  | L, .matchOptionalRecord _ _ _ present absent => by
    simp only [AeneasScalar.evalStepWith, AeneasScalar.evalStepCalls]
    congr 1
    · funext x; exact evalStepWith_eq P _ present
    · funext x; exact evalStepWith_eq P _ absent
  | L, .bind _ v b => by
    simp only [AeneasScalar.evalStepWith, AeneasScalar.evalStepCalls, evalWith_eq P L v]
    refine congrArg₂ _ (by rfl) (funext fun y => ?_)
    exact evalStepWith_eq P _ b
  | L, .panic => by simp only [AeneasScalar.evalStepWith, AeneasScalar.evalStepCalls]
  | L, .assertFail => by simp only [AeneasScalar.evalStepWith, AeneasScalar.evalStepCalls]

theorem evalEnumArms_eq (P : List AValue) : ∀ (L : List AValue) (arms : List (Nat × AeneasScalar.Tree)),
    AeneasScalar.evalEnumArmsWith P L arms = AeneasScalar.evalEnumArmsCalls noCalls P L arms
  | L, [] => by simp only [AeneasScalar.evalEnumArmsWith, AeneasScalar.evalEnumArmsCalls]
  | L, (tag, arm) :: rest => by
    simp only [AeneasScalar.evalEnumArmsWith, AeneasScalar.evalEnumArmsCalls, evalEnumArms_eq P L rest,
      evalWith_eq P L arm]
end

theorem noCalls_ok (tab : Tab) (h : ∀ f, tab.fns f = none) : FnsOk tab noCalls :=
  fun f t ht => by rw [h f] at ht; cases ht

/-! ## Agreement with the Rust function -/

/-- With the unit's `source_eq` (the tree computes the Aeneas model of the Rust
function), the export agrees with the Rust function. -/
theorem export_agrees {k : Nat} {prog : Program} {path : String} {exported : Name} {tys : List Ty}
    {target : Tree} (hc : (symExport k prog path exported tys).map Tree.canon = some target.canon)
    (tab : Tab) (calls : AeneasScalar.CallResolver) (hf : FnsOk tab calls) (d : Nat)
    {src : AeneasScalar.Tree} (hck : chkTop tab (calleeAt tab d) (params tys.length) src target = true)
    (args : List AValue) (good : ∀ v ∈ args, Good v) (htys : args.map tyOf = tys)
    {β : Type} (enc : β → AValue) {model : Result β}
    (source : AeneasScalar.evalCalls calls args [] src = (do return enc (← model))) :
    (∀ r, model = .ok r →
      ∃ fuel w h, callExport fuel prog path exported (args.map input) = .ok (w, h) ∧ Returns tab (enc r) w h) ∧
    (∀ e, model = .fail e → Claim tab.lax e →
      ∃ fuel, callExport fuel prog path exported (args.map input) = .error .thrown) := by
  obtain ⟨hok, hfail⟩ := export_sound hc tab calls hf d hck args good htys
  exact ⟨fun r hr => hok _ (by rw [source, hr]; simp [Functor.map]),
    fun e he c => hfail e (by rw [source, he]; simp [Functor.map]) c⟩

/-- The same for a unit with one function and no calls (`source_eq` about `eval`). -/
theorem export_agrees_single {k : Nat} {prog : Program} {path : String} {exported : Name} {tys : List Ty}
    {target : Tree} (hc : (symExport k prog path exported tys).map Tree.canon = some target.canon)
    (tab : Tab) (hnone : ∀ f, tab.fns f = none) (d : Nat)
    {src : AeneasScalar.Tree} (hck : chkTop tab (calleeAt tab d) (params tys.length) src target = true)
    (args : List AValue) (good : ∀ v ∈ args, Good v) (htys : args.map tyOf = tys)
    {β : Type} (enc : β → AValue) {model : Result β}
    (source : AeneasScalar.eval src args = (do return enc (← model))) :
    (∀ r, model = .ok r →
      ∃ fuel w h, callExport fuel prog path exported (args.map input) = .ok (w, h) ∧ Returns tab (enc r) w h) ∧
    (∀ e, model = .fail e → Claim tab.lax e →
      ∃ fuel, callExport fuel prog path exported (args.map input) = .error .thrown) :=
  export_agrees hc tab noCalls (noCalls_ok tab hnone) d hck args good htys enc
    (by rw [← evalWith_eq]; exact source)

def firstByteIndex : AeneasScalar.Tree → Option Nat
  | .bind .u8 (.byteSliceGet (.param 0) (.cast .usize (.literal n))) _ => some n.val
  | _ => none

/-- Recognize a leading check on the only byte slice. The guard must
throw and must use exactly the literal that indexes this slice. -/
def guardedLiteral (target : Tree) (i : Nat) : Bool :=
  match target with
  | .branch c y n => chkByteGuard c y n fun q s _ => q == 0 && s == .lit i
  | _ => false

/-- The generic Claim deliberately excludes array bounds. For a direct
guarded literal read we can additionally prove the out-of-bounds case,
including an index equal to the length, on the actual parsed export. -/
theorem export_short_slice {k : Nat} {prog : Program} {path : String} {exported : Name}
    {target : Tree} (hc : (symExport k prog path exported [.bytes]).map Tree.canon = some target.canon)
    {i : Nat} (guarded : guardedLiteral target i = true) (fit : (i : Int) ≤ u32Max)
    (xs : List Nat) (short : xs.length ≤ i) :
    ∃ f, callExport f prog path exported [.bytes xs] = .error .thrown := by
  have size : (xs.length : Int) ≤ u32Max := by omega
  obtain ⟨t, checked, same⟩ := AeneasJsCoreScalar.computes hc
  have typed : allOk (allocateAll [] [.bytes xs]).2 (pad 1 (allocateAll [] [.bytes xs]).1)
      [.bytes] = true := by simp [allocateAll, allocate, pad, allOk, okTy, size]
  have run := (symExport_sound checked [.bytes xs]).1 typed 0
  rw [same] at run
  have stopped : evalT ⟨[.ref 0], [.bytes xs], 0⟩ [] target = .panic := by
    unfold guardedLiteral at guarded
    split at guarded <;> try contradiction
    unfold chkByteGuard at guarded
    split at guarded <;> simp only [Bool.and_eq_true, beq_iff_eq, Bool.false_eq_true] at guarded
    all_goals
      obtain ⟨⟨rfl, rfl⟩, rfl, rfl⟩ := guarded
      try simp only [eval_guard_ge]
      let ctx : Ctx := ⟨[.ref 0], [.bytes xs], 0⟩
      have pos : evalE ctx [] (.lit i) = some (.num i) := by simp [evalE, fit]
      have view : bytesOf ctx 0 = some xs := rfl
      rw [eval_byte_guard view size pos 0, ite_eq_left short]
  simp only [allocateAll, allocate, List.length_nil, List.nil_append, stopped] at run
  exact run

/-- This check ties the guard and the read to the same input slice and
the same u32 parameter. It accepts either spelling of the comparison. -/
def guardedOffset (target : Tree) : Bool :=
  match target with
  | .branch c y n => chkByteGuard c y n fun q s _ => q == 0 && s == .param 1
  | _ => false

/-- An additional claim for a direct byte read. The generic Claim excludes
out-of-bounds errors. Here the guard of the parsed export proves the throw,
including the case where the index equals the length. -/
theorem export_bad_offset {k : Nat} {prog : Program} {path : String} {exported : Name}
    {target : Tree}
    (hc : (symExport k prog path exported [.bytes, .u32]).map Tree.canon = some target.canon)
    (guarded : guardedOffset target = true) (xs : List Nat) (i : Nat)
    (fit : (i : Int) ≤ u32Max) (short : xs.length ≤ i) :
    ∃ f, callExport f prog path exported [.bytes xs, .num i] = .error .thrown := by
  have size : (xs.length : Int) ≤ u32Max := by omega
  obtain ⟨t, checked, same⟩ := AeneasJsCoreScalar.computes hc
  have typed : allOk (allocateAll [] [.bytes xs, .num i]).2
      (pad 2 (allocateAll [] [.bytes xs, .num i]).1) [.bytes, .u32] = true := by
    simp [allocateAll, allocate, pad, allOk, okTy, size, fit]
  have run := (symExport_sound checked [.bytes xs, .num i]).1 typed 0
  rw [same] at run
  have stopped : evalT ⟨[.ref 0, .num i], [.bytes xs], 0⟩ [] target = .panic := by
    unfold guardedOffset at guarded
    split at guarded <;> try contradiction
    unfold chkByteGuard at guarded
    split at guarded <;> simp only [Bool.and_eq_true, beq_iff_eq, Bool.false_eq_true] at guarded
    all_goals
      obtain ⟨⟨rfl, rfl⟩, rfl, rfl⟩ := guarded
      let ctx : Ctx := ⟨[.ref 0, .num i], [.bytes xs], 0⟩
      have pos : evalE ctx [] (.param 1) = some (.num i) := rfl
      have view : bytesOf ctx 0 = some xs := rfl
      try rw [eval_guard_ge]
      rw [eval_byte_guard view size pos 0, ite_eq_left short]
  simp only [allocateAll, allocate, List.length_nil, List.nil_append, stopped] at run
  exact run

/-! ## Record arguments

A record argument crosses the boundary as a JavaScript object with one
property per field, named as in the Rust struct, each a `u32` or a Boolean.
The checker sees its fields as the argument's properties (`SExpr.pfield`). -/

/-- What a record field may hold at the boundary. -/
def GoodF : AValue → Prop
  | .uint _ => True
  | .boolean _ => True
  | _ => False

/-- The JavaScript type of a record field. -/
def ftyOf : AValue → FTy
  | .boolean _ => .bool
  | _ => .u32

/-- The JavaScript value of a record field. -/
def encF : AValue → Value
  | .uint x => .num x.val
  | .boolean b => .bool b
  | _ => .undef

/-- An argument: a plain one (`none`), or a record `id` of `u32`/Boolean fields
whose names (distinct) the table gives. -/
def GoodR (tab : Tab) : Option Nat → AValue → Prop
  | none, v => Good v
  | some id, v => ∃ ns vs, v = .record id vs ∧ tab.names id = some ns ∧ ns.length = vs.length ∧
      ns.Nodup ∧ ∀ x ∈ vs, GoodF x

/-- How an argument is passed: a record as an object of its named fields. -/
def inputR (tab : Tab) : AValue → Input
  | .record id vs => .record (((tab.names id).getD []).zip (vs.map input))
  | v => input v

/-- The parameter type the executor reads an argument at. -/
def tyOfR (tab : Tab) : AValue → Ty
  | .record id vs => .obj (((tab.names id).getD []).zip (vs.map ftyOf))
  | v => tyOf v

/-- The checker's entry for parameter `i`. -/
def entOf (tab : Tab) (i : Nat) : Option Nat → Ent
  | none => .scalar (.param i)
  | some id => .record id (((tab.names id).getD []).map (SExpr.pfield i))

theorem allocFields_good (h : Heap) : ∀ (ns : List Name) (vs : List AValue), (∀ x ∈ vs, GoodF x) →
    allocateFields h (ns.zip (vs.map input)) = (ns.zip (vs.map encF), h)
  | [], _, _ => by simp [allocateFields]
  | _ :: _, [], _ => by simp [allocateFields]
  | k :: ns, v :: vs, g => by
    have gv := g v (by simp)
    have ih := allocFields_good h ns vs (fun x hx => g x (by simp [hx]))
    cases v <;> simp [GoodF] at gv <;> simp [allocateFields, allocate, input, encF, ih]

/-- An argument and the value the export receives for it. -/
def ArgRel (tab : Tab) (c : Ctx) : Option Nat → AValue → Value → Prop
  | none, v, w => Enc c v w
  | some id, v, w => ∃ ns vs a, v = .record id vs ∧ tab.names id = some ns ∧ ns.length = vs.length ∧
      ns.Nodup ∧ (∀ x ∈ vs, GoodF x) ∧ w = .ref a ∧ c.heap[a]? = some (.record (ns.zip (vs.map encF)))

theorem alloc_arg (tab : Tab) (h : Heap) (o : Option Nat) (v : AValue) (g : GoodR tab o v) :
    ∃ w h1, allocate h (inputR tab v) = (w, h ++ h1) ∧
      ∀ c : Ctx, (∀ (a : Nat) x, (h ++ h1)[a]? = some x → c.heap[a]? = some x) → ArgRel tab c o v w := by
  cases o with
  | none =>
    simp only [GoodR] at g
    cases v <;> simp [AeneasJsCoreRead.Good] at g
    case uint x => exact ⟨.num x.val, [], by simp [inputR, input, allocate], fun c _ => by simp [ArgRel, Enc]⟩
    case boolean b => exact ⟨.bool b, [], by simp [inputR, input, allocate], fun c _ => by simp [ArgRel, Enc]⟩
    case byte x => exact ⟨.num x.val, [], by simp [inputR, input, allocate], fun c _ => by simp [ArgRel, Enc]⟩
    case long x => exact ⟨.big x.val, [], by simp [inputR, input, allocate], fun c _ => by simp [ArgRel, Enc]⟩
    case bytes sl =>
      exact ⟨.ref h.length, [.bytes (sl.val.map (·.val))], by simp [inputR, input, allocate],
        fun c hc => ⟨h.length, rfl, hc _ _ (by simp), g⟩⟩
  | some id =>
    obtain ⟨ns, vs, rfl, hn, hl, hd, gf⟩ := g
    refine ⟨.ref h.length, [.record (ns.zip (vs.map encF))], ?_,
      fun c hc => ⟨ns, vs, h.length, rfl, hn, hl, hd, gf, rfl, hc _ _ (by simp)⟩⟩
    simp [inputR, hn, allocate, allocFields_good h ns vs gf]

theorem fields_den (c : Ctx) (i : Nat) (L : List (Name × Value))
    (hf : ∀ k, evalE c [] (.pfield i k) = L.lookup k) :
    ∀ (ns : List Name) (vs : List AValue), ns.Nodup → ns.length = vs.length → (∀ x ∈ vs, GoodF x) →
    (∀ k ∈ ns, L.lookup k = (ns.zip (vs.map encF)).lookup k) →
    List.Forall₂ (Den c []) (ns.map (SExpr.pfield i)) vs
  | [], [], _, _, _, _ => .nil
  | [], _ :: _, _, hl, _, _ => by simp at hl
  | _ :: _, [], _, hl, _, _ => by simp at hl
  | k :: ns, v :: vs, hd, hl, g, hL => by
    have hk := hL k (by simp)
    simp only [List.map_cons, List.zip_cons_cons, List.lookup_cons_self] at hk
    have nd := List.nodup_cons.mp hd
    refine .cons ⟨encF v, by rw [hf, hk], ?_⟩ (fields_den c i L hf ns vs nd.2 (by simpa using hl)
      (fun x hx => g x (by simp [hx])) (fun k' hk' => ?_))
    · have gv := g v (by simp)
      cases v <;> simp [GoodF] at gv <;> simp [Enc, encF]
    · have ne : k' ≠ k := fun e => nd.1 (e ▸ hk')
      rw [hL k' (by simp [hk'])]
      simp [List.lookup, beq_eq_false_iff_ne.mpr ne]

theorem okFields_zip (L : List (Name × Value)) :
    ∀ (ns : List Name) (vs : List AValue), ns.Nodup → ns.length = vs.length → (∀ x ∈ vs, GoodF x) →
    (∀ k ∈ ns, L.lookup k = (ns.zip (vs.map encF)).lookup k) →
    okFields L (ns.zip (vs.map ftyOf)) = true
  | [], _, _, _, _, _ => by simp [okFields]
  | _ :: _, [], _, hl, _, _ => by simp at hl
  | k :: ns, v :: vs, hd, hl, g, hL => by
    have hk := hL k (by simp)
    simp only [List.map_cons, List.zip_cons_cons, List.lookup_cons_self] at hk
    have nd := List.nodup_cons.mp hd
    have ih := okFields_zip L ns vs nd.2 (by simpa using hl) (fun x hx => g x (by simp [hx])) (fun k' hk' => by
      have ne : k' ≠ k := fun e => nd.1 (e ▸ hk')
      rw [hL k' (by simp [hk'])]
      simp [List.lookup, beq_eq_false_iff_ne.mpr ne])
    simp only [okFields, List.map_cons, List.zip_cons_cons, List.all_cons, Bool.and_eq_true] at ih ⊢
    refine ⟨?_, ih⟩
    rw [hk]
    have gv := g v (by simp)
    cases v <;> simp [GoodF] at gv <;> simp [okScalar, encF, ftyOf, u32_val_le]

/-- The checker's entry for payload enum parameter `i` in the arm for variant `n`:
the record whose tag is the variant's index, whose slots the variant uses are the
argument's properties, and whose other slots hold their defaults. -/
def payEnt (tab : Tab) (id i : Nat) (n : String) : Option Ent := do
  let vars ← tab.views id
  let k ← vars.findIdx? (·.1 == n)
  let (_, keys) ← vars[k]?
  let ds ← tab.defaults id
  some (.record id ((List.range ds.length).map fun j =>
    if j = 0 then .lit k else
    match keys.find? (·.2 == j) with
    | some (key, _) => .pfield i key
    | none => ds.getD j (.lit 0)))

/-- Payload enum argument `i` (record `id`), whose `$tag` is one of `names`. -/
def PayRel (tab : Tab) (ctx : Ctx) (i id : Nat) (names : List String) (v : AValue) : Prop :=
  ∃ n ∈ names, fieldOf ctx i "$tag" = some (.str n) ∧ ∃ e, payEnt tab id i n = some e ∧ EntRel ctx [] e v

/-- Payload enum parameters: the JavaScript tests their `$tag`s; in the arm for
variant `n` of parameter `i` the checker reads `i` as `payEnt`'s record. -/
def chkDisp (tab : Tab) (cal : Callee) (src : AeneasScalar.Tree) :
    List Ent → List (Nat × Nat × List String) → Tree → Bool
  | penv, [], t => chkT tab cal penv [] [] 0 src t
  | _, (_, _, []) :: _, _ => true
  | penv, (i, id, names) :: rest, .branch (.atom (.tagIs i' n)) y no =>
    i' == i && names.contains n &&
    (match payEnt tab id i n with
      | some e => chkDisp tab cal src (penv.set i e) rest y
      | none => false) &&
    chkDisp tab cal src penv ((i, id, names.erase n) :: rest) no
  | _, _, _ => false

section
variable (tab : Tab) (calls : AeneasScalar.CallResolver) (ctx : Ctx) (cal : Callee)
  (hcal : CalSound ctx tab.lax calls cal) (hfn : FnsOk tab calls)
include hcal hfn

set_option linter.unusedTactic false in
theorem chkDisp_sound (src : AeneasScalar.Tree) : ∀ (t : Tree) (penv : List Ent)
    (pays : List (Nat × Nat × List String)) (P : List AValue),
    chkDisp tab cal src penv pays t = true →
    (∀ j v e, P[j]? = some v → penv[j]? = some e → j ∉ pays.map (·.1) → EntRel ctx [] e v) →
    (∀ x ∈ pays, ∃ v, P[x.1]? = some v ∧ PayRel tab ctx x.1 x.2.1 x.2.2 v) →
    Sim tab.lax (VRel tab ctx) (AeneasScalar.evalCalls calls P [] src) (fun f => evalT { ctx with fuel := f } [] t) := by
  intro t
  induction t with
  | branch c y no ihy ihn =>
    intro penv pays P h hP hpay
    rcases pays with _ | ⟨⟨i, id, _ | ⟨n0, ns⟩⟩, rest⟩
    · exact chkT_sound tab calls ctx cal hcal hfn src penv [] [] P [] _ [] h
        (fun j v e hv he => hP j v e hv he (by simp)) ⟨rfl, fun _ _ _ hv _ => by simp at hv⟩ (facts_nil _ _)
    · obtain ⟨v, -, n, hn, -⟩ := hpay _ (List.mem_cons_self ..)
      simp at hn
    rcases c with ⟨e⟩ | _ | _ <;> try (simp [chkDisp] at h; done)
    cases e <;> try (simp [chkDisp] at h; done)
    rename_i i' n
    simp only [chkDisp, Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨⟨⟨rfl, hc⟩, hy⟩, hno⟩ := h
    obtain ⟨v, hv, m, hm, htag, e0, he0, hrel⟩ := hpay _ (List.mem_cons_self ..)
    have hev : ∀ f, evalE ({ ctx with fuel := f } : Ctx) [] (.tagIs i' n) = some (.bool (decide (m = n))) := by
      intro f; simp only [fieldOf] at htag ⊢; simp [evalE, fieldOf, htag]
    by_cases hmn : m = n
    · subst hmn
      cases hpe : payEnt tab id i' m <;> simp [hpe] at hy
      rw [he0] at hpe; cases hpe
      have := ihy (penv.set i' e0) rest P hy ?_ ?_
      · refine sim_congr_ev this ⟨0, fun f _ => ?_⟩
        simp [evalT, Cond.expr, hev]
      · intro j w e hw he hj
        by_cases hji : j = i'
        · subst hji; rw [hv] at hw; cases hw
          simp only [List.getElem?_set_self'] at he
          cases hp : penv[j]? <;> simp [hp] at he; exact he ▸ hrel
        · rw [List.getElem?_set_ne (Ne.symm hji)] at he
          exact hP j w e hw he (by simp at hj ⊢; exact ⟨hji, hj⟩)
      · intro x hx; exact hpay x (List.mem_cons_of_mem _ hx)
    · have := ihn penv ((i', id, (n0 :: ns).erase n) :: rest) P hno ?_ ?_
      · refine sim_congr_ev this ⟨0, fun f _ => ?_⟩
        simp [evalT, Cond.expr, hev, hmn]
      · intro j w e hw he hj; exact hP j w e hw he (by simpa using hj)
      · intro x hx
        rcases List.mem_cons.1 hx with rfl | hx
        · exact ⟨v, hv, m, List.mem_erase_of_ne hmn |>.2 hm, htag, e0, he0, hrel⟩
        · exact hpay x (List.mem_cons_of_mem _ hx)
  | _ =>
    intro penv pays P h hP hpay
    rcases pays with _ | ⟨⟨i, id, _ | ⟨n0, ns⟩⟩, rest⟩
    · exact chkT_sound tab calls ctx cal hcal hfn src penv [] [] P [] _ [] h
        (fun j v e hv he => hP j v e hv he (by simp)) ⟨rfl, fun _ _ _ hv _ => by simp at hv⟩ (facts_nil _ _)
    · obtain ⟨v, -, n, hn, -⟩ := hpay _ (List.mem_cons_self ..)
      simp at hn
    · simp [chkDisp] at h
end

/-! ### Payload enum parameters -/

/-- How a parameter crosses the boundary: a plain value, a record `id` of
`u32`/Boolean fields, or a payload enum lowered to record `id`. -/
inductive PKind where
  | plain
  | record (id : Nat)
  | pay (id : Nat)
  /-- An `i32`, passed as a number. -/
  | signed
  /-- A `&str`, passed as a string of its text. -/
  | text
  deriving DecidableEq, Repr

/-- The JavaScript type of a slot that holds `d` when unused. -/
def dty : SExpr → FTy
  | .boolean _ => .bool
  | _ => .u32

/-- An unused slot holds its default. -/
def defOk : SExpr → AValue → Prop
  | .lit n, .uint x => x.val = n
  | .boolean b, .boolean b' => b' = b
  | _, _ => False

/-- What `GoodP` gives, in the form the proofs use. -/
def GoodPParts (tab : Tab) (id : Nat) (vs : List AValue) : Prop :=
  ∃ vars ds, ∃ x : U32, ∃ nm keys, tab.views id = some vars ∧ tab.defaults id = some ds ∧
    vs.length = ds.length ∧ vs[0]? = some (.uint x) ∧
    vars.findIdx? (·.1 == nm) = some x.val ∧ vars[x.val]? = some (nm, keys) ∧
    (keys.map (·.1)).Nodup ∧ "$tag" ∉ keys.map (·.1) ∧
    (∀ kj ∈ keys, ∃ w, vs[kj.2]? = some w ∧ GoodF w ∧ ftyOf w = dty (ds.getD kj.2 (.lit 0))) ∧
    (∀ j w, vs[j]? = some w → j ≠ 0 → (∀ kj ∈ keys, kj.2 ≠ j) → defOk (ds.getD j (.lit 0)) w)

/-- Slots `j, j + 1, …` of a lowered payload enum value, with their defaults:
a slot a key reads holds a field of the slot's type, any other slot but the
tag (slot 0) its default. -/
def SlotsOk (keys : List (Name × Nat)) : Nat → List AValue → List SExpr → Prop
  | _, [], [] => True
  | j, w :: vs, d :: ds => (match keys.find? (·.2 == j) with
      | some _ => j ≠ 0 ∧ GoodF w ∧ ftyOf w = dty d
      | none => j = 0 ∨ defOk d w) ∧ SlotsOk keys (j + 1) vs ds
  | _, _, _ => False

/-- A payload enum value as the exporter lowers it: slot 0 holds the index `x` of
its variant `nm`, the slots the variant uses hold `u32`/Boolean fields of their
slot's type, and the other slots their defaults. -/
def GoodP (tab : Tab) (id : Nat) (vs : List AValue) : Prop :=
  ∃ vars ds, ∃ x : U32, ∃ nm keys, tab.views id = some vars ∧ tab.defaults id = some ds ∧
    vs[0]? = some (.uint x) ∧ vars[x.val]? = some (nm, keys) ∧ vars.findIdx? (·.1 == nm) = some x.val ∧
    (keys.map (·.1)).Nodup ∧ "$tag" ∉ keys.map (·.1) ∧ (keys.all fun kj => kj.2 < ds.length) = true ∧
    SlotsOk keys 0 vs ds

theorem slotsOk_length {keys : List (Name × Nat)} : ∀ (j : Nat) (vs : List AValue) (ds : List SExpr),
    SlotsOk keys j vs ds → vs.length = ds.length
  | _, [], [], _ => rfl
  | j, _ :: vs, _ :: ds, h => by simp [slotsOk_length (j + 1) vs ds h.2]
  | _, [], _ :: _, h => h.elim
  | _, _ :: _, [], h => h.elim

theorem slotsOk_get {keys : List (Name × Nat)} : ∀ (j : Nat) (vs : List AValue) (ds : List SExpr),
    SlotsOk keys j vs ds → ∀ i w d, vs[i]? = some w → ds[i]? = some d →
    (match keys.find? (·.2 == j + i) with
      | some _ => j + i ≠ 0 ∧ GoodF w ∧ ftyOf w = dty d
      | none => j + i = 0 ∨ defOk d w)
  | _, [], _, _, _, _, _, hw, _ => by simp at hw
  | _, _ :: _, [], h, _, _, _, _, _ => h.elim
  | j, w0 :: vs, d0 :: ds, h, 0, w, d, hw, hd => by
    simp at hw hd; subst hw hd; simpa using h.1
  | j, _ :: vs, _ :: ds, h, i + 1, w, d, hw, hd => by
    have := slotsOk_get (j + 1) vs ds h.2 i w d (by simpa using hw) (by simpa using hd)
    rwa [show j + (i + 1) = j + 1 + i by omega]

theorem GoodP.parts {tab : Tab} {id : Nat} {vs : List AValue} (g : GoodP tab id vs) : GoodPParts tab id vs := by
  obtain ⟨vars, ds, x, nm, keys, hv, hd, h0, hk, hfind, hnd, htag, hlt, hs⟩ := g
  have hlen := slotsOk_length 0 vs ds hs
  refine ⟨vars, ds, x, nm, keys, hv, hd, hlen, h0, hfind, hk, hnd, htag, fun kj hkj => ?_, fun j w hw j0 hj => ?_⟩
  · have hl : kj.2 < ds.length := by simpa using List.all_eq_true.1 hlt kj hkj
    have hd' : ds[kj.2]? = some ds[kj.2] := List.getElem?_eq_getElem hl
    have hw' : vs[kj.2]? = some vs[kj.2] := List.getElem?_eq_getElem (hlen ▸ hl)
    have := slotsOk_get 0 vs ds hs kj.2 _ _ hw' hd'
    simp only [Nat.zero_add] at this
    cases hf : keys.find? (·.2 == kj.2) with
    | none => exact absurd (List.find?_eq_none.1 hf kj hkj) (by simp)
    | some _ =>
      rw [hf] at this
      exact ⟨_, hw', this.2.1, by rw [this.2.2, List.getD_eq_getElem?_getD, hd', Option.getD_some]⟩
  · have hl : j < ds.length := hlen ▸ (List.getElem?_eq_some_iff.mp hw).1
    have hd' : ds[j]? = some ds[j] := List.getElem?_eq_getElem hl
    have := slotsOk_get 0 vs ds hs j w _ hw hd'
    simp only [Nat.zero_add] at this
    cases hf : keys.find? (·.2 == j) with
    | some kj =>
      have := List.find?_some hf
      exact absurd (by simpa using this) (hj kj (List.mem_of_find?_eq_some hf))
    | none =>
      rw [hf] at this
      rcases this with h | h
      · exact absurd h j0
      · rwa [List.getD_eq_getElem?_getD, hd', Option.getD_some]

/-- The variant a lowered payload enum value holds. -/
def payVar (tab : Tab) (id : Nat) (vs : List AValue) : Option (Name × List (Name × Nat)) :=
  match (vs[0]? : Option AValue) with
  | some (.uint x) => (tab.views id).bind (·[x.val]?)
  | _ => none

/-- The fields of the variant: each key with the value of its slot. -/
def payFields (vs : List AValue) (keys : List (Name × Nat)) : List (Name × AValue) :=
  keys.map fun kj => (kj.1, vs.getD kj.2 (.boolean false))

/-- How a payload enum is passed: `{ $tag: nm, key: value, … }`. -/
def payInput (tab : Tab) (id : Nat) (vs : List AValue) : Input :=
  match payVar tab id vs with
  | some (nm, keys) => .record (("$tag", .str nm) :: (payFields vs keys).map fun p => (p.1, AeneasJsCoreRead.input p.2))
  | none => .undef

def GoodK (tab : Tab) : PKind → AValue → Prop
  | .plain, v => AeneasJsCoreRead.Good v
  | .record id, v => GoodR tab (some id) v
  | .pay id, v => ∃ vs, v = .record id vs ∧ GoodP tab id vs
  | .signed, v => ∃ x : I32, v = .signed x
  -- Below ECMAScript's longest string (2^53 - 1 code units).
  | .text, v => ∃ view, v = .str view ∧ (utf16 ((AeneasBorrowedText.decode view).getD "")).length < 9007199254740992

def inputK (tab : Tab) : PKind → AValue → Input
  | .pay id, .record _ vs => payInput tab id vs
  | .signed, .signed x => .num x.val
  | .text, .str view => .str ((AeneasBorrowedText.decode view).getD "")
  | _, v => inputR tab v

/-- The JavaScript type of payload enum `id`: each variant's keys with their slot types. -/
def payTy (tab : Tab) (id : Nat) : Ty :=
  .pay (((tab.views id).getD []).map fun nk =>
    (nk.1, nk.2.map fun kj => (kj.1, dty (((tab.defaults id).getD []).getD kj.2 (.lit 0)))))

def tyOfK (tab : Tab) : PKind → AValue → Ty
  | .pay id, _ => payTy tab id
  | .signed, _ => .i32
  | .text, _ => .text
  | _, v => tyOfR tab v

def entK (tab : Tab) (i : Nat) : PKind → Ent
  | .plain => .scalar (.param i)
  | .record id => entOf tab i (some id)
  | .pay _ => .scalar (.param i)
  | .signed => .signed (.param i)
  | .text => .text (.param i)

def paramEntsKFrom (tab : Tab) : Nat → List PKind → List Ent
  | _, [] => []
  | i, o :: ids => entK tab i o :: paramEntsKFrom tab (i + 1) ids

def paramEntsK (tab : Tab) (ids : List PKind) : List Ent := paramEntsKFrom tab 0 ids

def paysFrom (tab : Tab) : Nat → List PKind → List (Nat × Nat × List String)
  | _, [] => []
  | i, .pay id :: ids => (i, id, ((tab.views id).getD []).map (·.1)) :: paysFrom tab (i + 1) ids
  | i, _ :: ids => paysFrom tab (i + 1) ids

/-- The payload enum parameters: index, record, variant names. -/
def paysOf (tab : Tab) (ids : List PKind) : List (Nat × Nat × List String) := paysFrom tab 0 ids

theorem paramEntsKFrom_get (tab : Tab) : ∀ (j : Nat) (ids : List PKind) (i : Nat),
    (paramEntsKFrom tab j ids)[i]? = ids[i]?.map (entK tab (j + i))
  | _, [], _ => by simp [paramEntsKFrom]
  | j, o :: ids, 0 => by simp [paramEntsKFrom]
  | j, o :: ids, i + 1 => by
    simp only [paramEntsKFrom, List.getElem?_cons_succ, paramEntsKFrom_get tab (j + 1) ids i]
    rw [show j + 1 + i = j + (i + 1) by omega]

theorem paysFrom_mem (tab : Tab) : ∀ (j : Nat) (ids : List PKind) x, x ∈ paysFrom tab j ids →
    ∃ i, x.1 = j + i ∧ ids[i]? = some (.pay x.2.1) ∧ x.2.2 = ((tab.views x.2.1).getD []).map (·.1)
  | _, [], _, h => by simp [paysFrom] at h
  | j, o :: ids, x, h => by
    cases o with
    | pay id =>
      simp only [paysFrom, List.mem_cons] at h
      rcases h with rfl | h
      · exact ⟨0, by simp, rfl, rfl⟩
      · obtain ⟨i, h1, h2, h3⟩ := paysFrom_mem tab (j + 1) ids x h
        exact ⟨i + 1, by omega, by simpa using h2, h3⟩
    | _ =>
      simp only [paysFrom] at h
      obtain ⟨i, h1, h2, h3⟩ := paysFrom_mem tab (j + 1) ids x h
      exact ⟨i + 1, by omega, by simpa using h2, h3⟩

theorem paysFrom_pay (tab : Tab) : ∀ (j : Nat) (ids : List PKind) (i : Nat) id,
    ids[i]? = some (.pay id) → j + i ∈ (paysFrom tab j ids).map (·.1)
  | _, [], _, _, h => by simp at h
  | j, o :: ids, 0, id, h => by simp at h; subst h; simp [paysFrom]
  | j, o :: ids, i + 1, id, h => by
    have := paysFrom_pay tab (j + 1) ids i id (by simpa using h)
    rw [show j + (i + 1) = j + 1 + i by omega]
    cases o <;> simp only [paysFrom, List.map_cons, List.mem_cons] <;> simp_all

theorem paysFrom_not (tab : Tab) : ∀ (j : Nat) (ids : List PKind) (i : Nat),
    j + i ∈ (paysFrom tab j ids).map (·.1) → ∃ id, ids[i]? = some (.pay id) := by
  intro j ids i h
  obtain ⟨x, hx, hx1⟩ := List.mem_map.1 h
  obtain ⟨i', h1, h2, -⟩ := paysFrom_mem tab j ids x hx
  have : i' = i := by omega
  subst this; exact ⟨_, h2⟩

theorem forall₂_of_get {α β : Type} {R : α → β → Prop} : ∀ (l1 : List α) (l2 : List β), l1.length = l2.length →
    (∀ (i : Nat) a b, l1[i]? = some a → l2[i]? = some b → R a b) → List.Forall₂ R l1 l2
  | [], [], _, _ => .nil
  | [], _ :: _, h, _ => by simp at h
  | _ :: _, [], h, _ => by simp at h
  | a :: l1, b :: l2, h, hr => .cons (hr 0 a b rfl rfl)
      (forall₂_of_get l1 l2 (by simpa using h) (fun i a b ha hb => hr (i + 1) a b (by simpa using ha) (by simpa using hb)))

theorem lookup_map_of_mem {β γ : Type} (g : Name × β → γ) : ∀ (l : List (Name × β)) k b,
    (l.map (·.1)).Nodup → (k, b) ∈ l → (l.map fun p => (p.1, g p)).lookup k = some (g (k, b))
  | [], _, _, _, h => by simp at h
  | (k', b') :: l, k, b, hd, h => by
    simp only [List.map_cons, List.nodup_cons] at hd
    rcases List.mem_cons.1 h with e | h
    · cases e; simp
    · have ne : k ≠ k' := fun e => hd.1 (e ▸ List.mem_map.2 ⟨_, h, rfl⟩)
      simp [List.lookup, beq_eq_false_iff_ne.mpr ne, lookup_map_of_mem g l k b hd.2 h]

theorem lookup_map_of_findIdx {β γ : Type} (g : Name × β → γ) : ∀ (l : List (Name × β)) (k : Nat) nm b,
    l.findIdx? (·.1 == nm) = some k → l[k]? = some (nm, b) →
    (l.map fun p => (p.1, g p)).lookup nm = some (g (nm, b))
  | [], _, _, _, h, _ => by simp at h
  | (n', b') :: l, k, nm, b, h, hk => by
    rw [List.findIdx?_cons] at h
    by_cases e : n' = nm
    · subst e; simp at h; subst h; simp at hk; cases hk; simp
    · simp [e] at h
      obtain ⟨k', hk', rfl⟩ := h
      have ne : nm ≠ n' := Ne.symm e
      simp [List.lookup, beq_eq_false_iff_ne.mpr ne, lookup_map_of_findIdx g l k' nm b hk' (by simpa using hk)]

theorem allocFields_map (h : Heap) : ∀ (fs : List (Name × AValue)), (∀ x ∈ fs, GoodF x.2) →
    allocateFields h (fs.map fun p => (p.1, AeneasJsCoreRead.input p.2)) = (fs.map fun p => (p.1, encF p.2), h)
  | [], _ => by simp [allocateFields]
  | (k, v) :: fs, g => by
    have gv := g (k, v) (by simp)
    have ih := allocFields_map h fs (fun x hx => g x (by simp [hx]))
    simp only [List.map_cons, allocateFields]
    have e : ∀ h0, (allocate h0 (input v)).2 = h0 := by intro h0; cases v <;> simp [GoodF] at gv <;> rfl
    rw [e, ih]
    cases v <;> simp [GoodF] at gv <;> rfl

theorem enc_encF (c : Ctx) (w : AValue) (g : GoodF w) : AeneasJsCoreRead.Enc c w (encF w) := by
  cases w <;> simp [GoodF] at g <;> simp [Enc, encF]

theorem okScalar_encF (w : AValue) (g : GoodF w) : okScalar (encF w) (ftyOf w) = true := by
  cases w <;> simp [GoodF] at g <;> simp [okScalar, encF, ftyOf, u32_val_le]


/-- An argument and the value the export receives for it. -/
def ArgRelK (tab : Tab) (c : Ctx) : PKind → AValue → Value → Prop
  | .plain, v, w => Enc c v w
  | .record id, v, w => ArgRel tab c (some id) v w
  | .pay id, v, w => ∃ vs a nm keys, v = .record id vs ∧ GoodP tab id vs ∧ payVar tab id vs = some (nm, keys) ∧
      w = .ref a ∧ c.heap[a]? = some (.record (("$tag", .str nm) :: (payFields vs keys).map fun p => (p.1, encF p.2)))
  | .signed, v, w => ∃ x : I32, v = .signed x ∧ w = .num x.val
  | .text, v, w => ∃ view, v = .str view ∧ (utf16 ((AeneasBorrowedText.decode view).getD "")).length < 9007199254740992 ∧
      w = .str ((AeneasBorrowedText.decode view).getD "")

theorem payVar_of {tab : Tab} {id : Nat} {vs : List AValue} {vars : List (Name × List (Name × Nat))} {x : U32}
    {nm : Name} {keys : List (Name × Nat)} (hv : tab.views id = some vars) (h0 : vs[0]? = some (.uint x))
    (hk : vars[x.val]? = some (nm, keys)) : payVar tab id vs = some (nm, keys) := by
  simp [payVar, h0, hv, hk]

theorem payFields_good {vs : List AValue} {keys : List (Name × Nat)}
    (h : ∀ kj ∈ keys, ∃ w, vs[kj.2]? = some w ∧ GoodF w ∧ True) : ∀ x ∈ payFields vs keys, GoodF x.2 := by
  intro x hx
  simp only [payFields, List.mem_map] at hx
  obtain ⟨kj, hkj, rfl⟩ := hx
  obtain ⟨w, hw, g, -⟩ := h kj hkj
  simpa [List.getD_eq_getElem?_getD, hw] using g

theorem alloc_argK (tab : Tab) (h : Heap) (o : PKind) (v : AValue) (g : GoodK tab o v) :
    ∃ w h1, allocate h (inputK tab o v) = (w, h ++ h1) ∧
      ∀ c : Ctx, (∀ (a : Nat) x, (h ++ h1)[a]? = some x → c.heap[a]? = some x) → ArgRelK tab c o v w := by
  cases o with
  | plain => exact alloc_arg tab h none v g
  | record id => exact alloc_arg tab h (some id) v g
  | pay id =>
    obtain ⟨vs, rfl, gp⟩ := g
    obtain ⟨vars, ds, x, nm, keys, hv, hd, hlen, h0, hfind, hk, hnd, htag, hused, hdef⟩ := gp.parts
    have pv := payVar_of hv h0 hk
    have gf := payFields_good (vs := vs) (keys := keys) (fun kj hkj => by
      obtain ⟨w, hw, g, -⟩ := hused kj hkj; exact ⟨w, hw, g, trivial⟩)
    refine ⟨.ref h.length, [.record (("$tag", .str nm) :: (payFields vs keys).map fun p => (p.1, encF p.2))], ?_,
      fun c hc => ⟨vs, h.length, nm, keys, rfl, gp,
        pv, rfl, hc _ _ (by simp)⟩⟩
    simp only [inputK, payInput, pv, allocate, allocateFields]
    rw [allocFields_map h _ gf]
  | signed =>
    obtain ⟨x, rfl⟩ := g
    exact ⟨.num x.val, [], by simp [inputK, allocate], fun c _ => ⟨x, rfl, rfl⟩⟩
  | text =>
    obtain ⟨view, rfl, hl⟩ := g
    exact ⟨.str _, [], by simp [inputK, allocate], fun c _ => ⟨view, rfl, hl, rfl⟩⟩

theorem alloc_relK (tab : Tab) : ∀ (ids : List PKind) (args : List AValue) (h : Heap),
    List.Forall₂ (GoodK tab) ids args →
    ∃ ws h', allocateAll h (List.zipWith (inputK tab) ids args) = (ws, h ++ h') ∧ ws.length = args.length ∧
      ∀ (i : Nat) o v, ids[i]? = some o → args[i]? = some v → ∃ w, ws[i]? = some w ∧
        ∀ c : Ctx, (∀ (a : Nat) x, (h ++ h')[a]? = some x → c.heap[a]? = some x) → ArgRelK tab c o v w
  | _, _, h, .nil => ⟨[], [], by simp [allocateAll], rfl, fun i o v ho hv => by simp at hv⟩
  | o :: ids, v :: args, h, .cons g rest => by
    obtain ⟨w, h1, ha, hw⟩ := alloc_argK tab h o v g
    obtain ⟨ws, h2, hal, hlen, hr⟩ := alloc_relK tab ids args (h ++ h1) rest
    refine ⟨w :: ws, h1 ++ h2, by simp [allocateAll, ha, hal], by simp [hlen], ?_⟩
    intro i o' v' ho hv
    cases i with
    | zero =>
      simp at ho hv; subst ho hv
      exact ⟨w, rfl, fun c hc => hw c (fun a x hx => hc a x (by
        rw [← List.append_assoc, List.getElem?_append_left (List.getElem?_eq_some_iff.mp hx).1]; exact hx))⟩
    | succ i =>
      obtain ⟨w', hw', e⟩ := hr i o' v' (by simpa using ho) (by simpa using hv)
      exact ⟨w', by simpa using hw', fun c hc => e c (fun a x hx => hc a x (by simpa using hx))⟩

theorem lookup_payFields {vs : List AValue} {keys : List (Name × Nat)} (hnd : (keys.map (·.1)).Nodup)
    {key : Name} {j : Nat} (hm : (key, j) ∈ keys) :
    ((payFields vs keys).map fun p => (p.1, encF p.2)).lookup key = some (encF (vs.getD j (.boolean false))) := by
  simp only [payFields, List.map_map]
  exact lookup_map_of_mem (fun kj => encF (vs.getD kj.2 (.boolean false))) keys key j hnd hm

theorem den_lit (c : Ctx) (x : U32) : Den c [] (.lit x.val) (.uint x) :=
  ⟨.num x.val, by simp [evalE, u32_val_le], rfl⟩

theorem den_default (c : Ctx) (d : SExpr) (w : AValue) (h : defOk d w) : Den c [] d w := by
  cases d <;> cases w <;> simp [defOk] at h
  case lit.uint n x => subst h; exact den_lit c x
  case boolean.boolean b b' => subst h; exact ⟨.bool b', by simp [evalE], rfl⟩

theorem payRel_of (tab : Tab) (c : Ctx) (i id : Nat) (v : AValue) (w : Value) (hw : c.args[i]? = some w)
    (a : ArgRelK tab c (.pay id) v w) : PayRel tab c i id (((tab.views id).getD []).map (·.1)) v := by
  obtain ⟨vs, ad, nm, keys, rfl, gp, pv, rfl, ha⟩ := a
  obtain ⟨vars, ds, x, nm', keys', hv, hd, hlen, h0, hfind, hk, hnd, htag, hused, hdef⟩ := gp.parts
  rw [payVar_of hv h0 hk] at pv
  cases pv
  refine ⟨nm, ?_, by simp [fieldOf, hw, ha, List.lookup],
    .record id ((List.range ds.length).map fun j => if j = 0 then .lit x.val else
      match keys.find? (·.2 == j) with
      | some (key, _) => .pfield i key
      | none => ds[j]?.getD (.lit 0)), by simp [payEnt, hv, hfind, hk, hd], vs, rfl, ?_⟩
  · simp only [hv, Option.getD_some]
    exact List.mem_map.2 ⟨(nm, keys), List.mem_of_getElem? hk, rfl⟩
  refine forall₂_of_get _ _ (by simp [hlen]) (fun j s b hs hb => ?_)
  simp only [List.getElem?_map] at hs
  by_cases hj : j < ds.length
  · rw [List.getElem?_range hj] at hs
    simp only [Option.map_some, Option.some.injEq] at hs
    subst hs
    by_cases j0 : j = 0
    · subst j0; rw [h0] at hb; cases hb; simp only [ite_true]; exact den_lit c x
    · simp only [j0, ite_false]
      cases hf : keys.find? (·.2 == j) with
      | some kj =>
        obtain ⟨key, j'⟩ := kj
        have hm := List.mem_of_find?_eq_some hf
        have hj' := List.find?_some hf
        simp at hj'; subst hj'
        obtain ⟨w', hw', g, -⟩ := hused _ hm
        rw [hb] at hw'; cases hw'
        have ne : key ≠ "$tag" := fun e => htag (e ▸ List.mem_map.2 ⟨_, hm, rfl⟩)
        refine ⟨encF b, ?_, enc_encF c b g⟩
        simp only [evalE, fieldOf, hw, ha, List.lookup, beq_eq_false_iff_ne.mpr ne]
        rw [lookup_payFields hnd hm]
        simp [List.getD_eq_getElem?_getD, hb]
      | none =>
        simp only
        rw [← List.getD_eq_getElem?_getD]
        refine den_default c _ b (hdef j b hb j0 (fun kj hkj e => ?_))
        have := List.find?_eq_none.1 hf kj hkj
        simp [e] at this
  · simp [hj] at hs

theorem okTy_pay (tab : Tab) (h : Heap) (id : Nat) (vs : List AValue) (a : Nat) (nm : Name) (keys : List (Name × Nat))
    (gp : GoodP tab id vs) (pv : payVar tab id vs = some (nm, keys))
    (ha : h[a]? = some (.record (("$tag", .str nm) :: (payFields vs keys).map fun p => (p.1, encF p.2)))) :
    okTy h (.ref a) (payTy tab id) = true := by
  obtain ⟨vars, ds, x, nm', keys', hv, hd, hlen, h0, hfind, hk, hnd, htag, hused, hdef⟩ := gp.parts
  rw [payVar_of hv h0 hk] at pv
  cases pv
  have hl := lookup_map_of_findIdx (fun nk => nk.2.map fun kj => (kj.1, dty (ds.getD kj.2 (.lit 0))))
    vars x.val nm keys hfind hk
  simp only [payTy, hv, hd, Option.getD_some, okTy, ha, List.lookup, beq_self_eq_true]
  rw [hl]
  simp only [okFields, List.all_map, List.all_eq_true, Function.comp]
  intro kj hkj
  have ne : kj.1 ≠ "$tag" := fun e => htag (e ▸ List.mem_map.2 ⟨_, hkj, rfl⟩)
  obtain ⟨w, hw, g, ht⟩ := hused kj hkj
  simp only [List.lookup, beq_eq_false_iff_ne.mpr ne]
  rw [lookup_payFields hnd (show (kj.1, kj.2) ∈ keys from hkj)]
  simp only [List.getD_eq_getElem?_getD, hw, Option.getD_some]
  rw [← List.getD_eq_getElem?_getD, ← ht]
  exact okScalar_encF w g

theorem allOk_ofK (tab : Tab) (c : Ctx) : ∀ (ids : List PKind) (args : List AValue) (ws : List Value),
    List.Forall₂ (GoodK tab) ids args → ws.length = args.length →
    (∀ (i : Nat) o v, ids[i]? = some o → args[i]? = some v → ∃ w, ws[i]? = some w ∧ ArgRelK tab c o v w) →
    allOk c.heap ws (List.zipWith (tyOfK tab) ids args) = true
  | _, _, [], .nil, _, _ => rfl
  | _, _, _ :: _, .nil, hl, _ => by simp at hl
  | o :: ids, v :: args, [], .cons _ _, hl, _ => by simp at hl
  | o :: ids, v :: args, w :: ws, .cons g rest, hl, hr => by
    obtain ⟨w', hw, e⟩ := hr 0 o v rfl rfl
    simp at hw; subst hw
    have ih := allOk_ofK tab c ids args ws rest (by simpa using hl)
      (fun i o' v' ho hv => by simpa using hr (i + 1) o' v' (by simpa using ho) (by simpa using hv))
    simp only [List.zipWith_cons_cons, allOk, ih, Bool.and_true]
    cases o with
    | plain =>
      have : tyOfK tab .plain v = tyOf v := by cases v <;> simp [GoodK, AeneasJsCoreRead.Good] at g <;> rfl
      rw [this]; exact AeneasJsCoreRead.okTy_tyOf c v _ g e
    | record id =>
      obtain ⟨ns, vs, a, rfl, hn, hl', hd, gf, rfl, ha⟩ := e
      simp only [tyOfK, tyOfR, hn, Option.getD_some, okTy, ha]
      exact okFields_zip _ ns vs hd hl' gf (fun _ _ => rfl)
    | pay id =>
      obtain ⟨vs, a, nm, keys, rfl, gp, pv, rfl, ha⟩ := e
      exact okTy_pay tab c.heap id vs a nm keys gp pv ha
    | signed =>
      obtain ⟨x, rfl, rfl⟩ := e
      have h1 := x.hmin; have h2 := x.hmax
      simp [I32.min, I32.max] at h1 h2
      simp only [tyOfK, okTy]
      exact decide_eq_true (by omega)
    | text =>
      obtain ⟨view, rfl, -, rfl⟩ := e
      simp only [tyOfK, okTy]

/-- The export theorem for record and payload enum arguments, for a tree that
evaluates as the executor's tree. -/
theorem export_sound_of_k {k : Nat} {prog : Program} {path : String} {exported : Name} {tys : List Ty}
    {target : Tree} (hcomp : ∃ t, symExport k prog path exported tys = some t ∧ ∀ ps, evalT ps [] t = evalT ps [] target)
    (tab : Tab) (calls : AeneasScalar.CallResolver) (hf : FnsOk tab calls) (d : Nat) (ids : List PKind)
    {src : AeneasScalar.Tree}
    (hck : chkDisp tab (calleeAt tab d) src (paramEntsK tab ids) (paysOf tab ids) target = true)
    (args : List AValue) (good : List.Forall₂ (GoodK tab) ids args) (htys : List.zipWith (tyOfK tab) ids args = tys) :
    (∀ v, AeneasScalar.evalCalls calls args [] src = .ok v →
      ∃ fuel w h, callExport fuel prog path exported (List.zipWith (inputK tab) ids args) = .ok (w, h) ∧
        Returns tab v w h) ∧
    (∀ e, AeneasScalar.evalCalls calls args [] src = .fail e → Claim tab.lax e →
      ∃ fuel, callExport fuel prog path exported (List.zipWith (inputK tab) ids args) = .error .thrown) := by
  subst htys
  obtain ⟨ws, h', hal, hlen, hr⟩ := alloc_relK tab ids args [] good
  let ctx : Ctx := ⟨ws, [] ++ h', 0⟩
  have hr' : ∀ (i : Nat) o v, ids[i]? = some o → args[i]? = some v → ∃ w, ws[i]? = some w ∧ ArgRelK tab ctx o v w :=
    fun i o v ho hv => by
      obtain ⟨w, hw, e⟩ := hr i o v ho hv
      exact ⟨w, hw, e ctx (fun a x hx => hx)⟩
  have hP : ∀ j v e, args[j]? = some v → (paramEntsK tab ids)[j]? = some e →
      j ∉ (paysOf tab ids).map (·.1) → EntRel ctx [] e v := by
    intro i v e hv he hnp
    simp only [paramEntsK, paramEntsKFrom_get, Nat.zero_add] at he
    obtain ⟨o, ho, rfl⟩ := Option.map_eq_some_iff.mp he
    obtain ⟨w, hw, a⟩ := hr' i o v ho hv
    cases o with
    | plain => exact ⟨w, by simp [evalE, ctx, hw], a⟩
    | record id =>
      obtain ⟨ns, vs, ad, rfl, hn, hl, hd, gf, rfl, ha⟩ := a
      refine ⟨vs, rfl, ?_⟩
      simp only [hn, Option.getD_some]
      exact fields_den ctx i _ (fun k => by simp only [ctx, List.nil_append] at ha; simp [evalE, fieldOf, ctx, hw, ha]) ns vs hd hl gf (fun _ _ => rfl)
    | pay id =>
      exact absurd (by simpa [paysOf] using paysFrom_pay tab 0 ids i id ho) hnp
    | signed =>
      obtain ⟨x, rfl, rfl⟩ := a
      exact ⟨x, rfl, by simp [evalE, ctx, hw]⟩
    | text =>
      obtain ⟨view, rfl, hl, rfl⟩ := a
      exact ⟨view, rfl, hl, by simp [evalE, ctx, hw]⟩
  have hpay : ∀ x ∈ paysOf tab ids, ∃ v, args[x.1]? = some v ∧ PayRel tab ctx x.1 x.2.1 x.2.2 v := by
    intro x hx
    obtain ⟨i, h1, h2, h3⟩ := paysFrom_mem tab 0 ids x hx
    have hl := good.length_eq
    have hi : i < args.length := by rw [← hl]; exact (List.getElem?_eq_some_iff.mp h2).1
    obtain ⟨w, hw, a⟩ := hr' i _ args[i] h2 (List.getElem?_eq_getElem hi)
    refine ⟨args[i], by rw [h1, Nat.zero_add]; exact List.getElem?_eq_getElem hi, ?_⟩
    rw [h1, Nat.zero_add, h3]
    exact payRel_of tab ctx i x.2.1 _ w hw a
  have S := chkDisp_sound tab calls ctx (calleeAt tab d) (calleeAt_sound tab calls hf ctx d) hf src target
    _ _ args hck hP hpay
  have typed : allOk ([] ++ h') (pad (List.zipWith (tyOfK tab) ids args).length ws)
      (List.zipWith (tyOfK tab) ids args) = true := by
    have hl := good.length_eq
    simp only [List.length_zipWith, hl, Nat.min_self]
    rw [← hlen, AeneasJsCoreSound.pad_length]
    exact allOk_ofK tab ctx ids args ws good hlen hr'
  exact export_core_sim hcomp tab calls args _ ws h' hal S typed

/-- The checker on an executor tree with payload enum dispatch, or on the tree
with repeated checked operations reusing their first result. -/
def chkTopK (tab : Tab) (cal : Callee) (ids : List PKind) (src : AeneasScalar.Tree) (target : Tree) : Bool :=
  chkDisp tab cal src (paramEntsK tab ids) (paysOf tab ids) target ||
  chkDisp tab cal src (paramEntsK tab ids) (paysOf tab ids) target.reuse

/-- **Generic export theorem with record and payload enum arguments.** As
`export_sound`, where an argument may also be a record of `u32`/Boolean fields,
passed as an object of its named fields, or a payload enum, passed as
`{ $tag: variant, key: field, … }`. -/
theorem export_sound_k {k : Nat} {prog : Program} {path : String} {exported : Name} {tys : List Ty}
    {target : Tree} (hc : (symExport k prog path exported tys).map Tree.canon = some target.canon)
    (tab : Tab) (calls : AeneasScalar.CallResolver) (hf : FnsOk tab calls) (d : Nat) (ids : List PKind)
    {src : AeneasScalar.Tree} (hck : chkTopK tab (calleeAt tab d) ids src target = true)
    (args : List AValue) (good : List.Forall₂ (GoodK tab) ids args) (htys : List.zipWith (tyOfK tab) ids args = tys) :
    (∀ v, AeneasScalar.evalCalls calls args [] src = .ok v →
      ∃ fuel w h, callExport fuel prog path exported (List.zipWith (inputK tab) ids args) = .ok (w, h) ∧
        Returns tab v w h) ∧
    (∀ e, AeneasScalar.evalCalls calls args [] src = .fail e → Claim tab.lax e →
      ∃ fuel, callExport fuel prog path exported (List.zipWith (inputK tab) ids args) = .error .thrown) := by
  obtain ⟨t, hts, he⟩ := AeneasJsCoreScalar.computes hc
  rcases Bool.or_eq_true_iff.mp hck with h | h
  · exact export_sound_of_k ⟨t, hts, he⟩ tab calls hf d ids h args good htys
  · exact export_sound_of_k ⟨t, hts, fun ps => by rw [he, reuse_evalT]⟩ tab calls hf d ids h args good htys

theorem export_agrees_k {k : Nat} {prog : Program} {path : String} {exported : Name} {tys : List Ty}
    {target : Tree} (hc : (symExport k prog path exported tys).map Tree.canon = some target.canon)
    (tab : Tab) (calls : AeneasScalar.CallResolver) (hf : FnsOk tab calls) (d : Nat) (ids : List PKind)
    {src : AeneasScalar.Tree} (hck : chkTopK tab (calleeAt tab d) ids src target = true)
    (args : List AValue) (good : List.Forall₂ (GoodK tab) ids args) (htys : List.zipWith (tyOfK tab) ids args = tys)
    {β : Type} (enc : β → AValue) {model : Result β}
    (source : AeneasScalar.evalCalls calls args [] src = (do return enc (← model))) :
    (∀ r, model = .ok r →
      ∃ fuel w h, callExport fuel prog path exported (List.zipWith (inputK tab) ids args) = .ok (w, h) ∧
        Returns tab (enc r) w h) ∧
    (∀ e, model = .fail e → Claim tab.lax e →
      ∃ fuel, callExport fuel prog path exported (List.zipWith (inputK tab) ids args) = .error .thrown) := by
  obtain ⟨hok, hfail⟩ := export_sound_k hc tab calls hf d ids hck args good htys
  exact ⟨fun r hr => hok _ (by rw [source, hr]; simp [Functor.map]),
    fun e he c => hfail e (by rw [source, he]; simp [Functor.map]) c⟩

/-- `b`, hidden from the elaborator. Certificates claim `kernelOnly (chkT ..) = true`
by `decide +kernel`: the kernel unfolds it as usual, but when the claim is false the
elaborator's `whnf`, which rewords the error, stops here instead of re-running the
whole checker (which can exhaust memory). -/
@[irreducible] def kernelOnly (b : Bool) : Bool := b

theorem of_kernelOnly {b : Bool} (h : kernelOnly b = true) : b = true := by
  unfold kernelOnly at h; exact h

end AeneasJsCoreCheck
