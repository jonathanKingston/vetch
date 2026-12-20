import Std

/-! A caller owns a single receiver for each invocation. The state includes
any changes made by getters, setters and push, even when they throw. -/
namespace LiveWordVectors

abbrev Step (σ ε α : Type) := σ → Except ε α × σ

def bindStep (op : Step σ ε α) (next : α → Step σ ε β) : Step σ ε β :=
  fun s => match op s with
    | (.ok value, t) => next value t
    | (.error e, t) => (.error e, t)

def readAt (length : Step σ ε Nat) (read : Nat → Step σ ε α)
    (bounds : ε) (index : Nat) : Step σ ε α :=
  bindStep length fun n t => if index < n then read index t else (.error bounds, t)

theorem checked_read (length : Step σ ε Nat) (read : Nat → Step σ ε α)
    (bounds : ε) (index n : Nat) (s t : σ) (size : length s = (.ok n, t)) (ok : index < n) :
    readAt length read bounds index s = read index t := by
  simp [readAt, bindStep, size, ok]

theorem shortened (guard : Step σ ε Unit) (length : Step σ ε Nat)
    (read : Nat → Step σ ε α) (bounds : ε) (index n : Nat) (s t u : σ)
    (accepted : guard s = (.ok (), t)) (size : length t = (.ok n, u))
    (outside : n ≤ index) :
    bindStep guard (fun _ => readAt length read bounds index) s = (.error bounds, u) := by
  simp [readAt, bindStep, accepted, size, Nat.not_lt.mpr outside]

theorem length_throw (length : Step σ ε Nat) (read : Nat → Step σ ε α)
    (bounds token : ε) (index : Nat) (s t : σ) (stop : length s = (.error token, t)) :
    readAt length read bounds index s = (.error token, t) := by
  simp [readAt, bindStep, stop]

-- The public result is the receiver or Unit. Neither observes the push result.
def push (invoke : α → γ → Step σ ε Unit) (receiver : α) (value : γ)
    (result : β) : Step σ ε β :=
  bindStep (invoke receiver value) fun _ t => (.ok result, t)

theorem owned (invoke : α → γ → Step σ ε Unit) (receiver : α) (value : γ)
    (s t : σ) (done : invoke receiver value s = (.ok (), t)) :
    push invoke receiver value receiver s = (.ok receiver, t) := by
  simp [push, bindStep, done]

theorem borrowed (invoke : α → γ → Step σ ε Unit) (receiver : α) (value : γ)
    (s t : σ) (done : invoke receiver value s = (.ok (), t)) :
    push invoke receiver value () s = (.ok (), t) := by
  simp [push, bindStep, done]

theorem committed_throw (invoke : α → γ → Step σ ε Unit) (receiver : α) (value : γ)
    (result : β) (s t : σ) (token : ε) (stop : invoke receiver value s = (.error token, t)) :
    push invoke receiver value result s = (.error token, t) := by
  simp [push, bindStep, stop]

#print axioms checked_read
#print axioms shortened
#print axioms length_throw
#print axioms owned
#print axioms borrowed
#print axioms committed_throw
-- The accepted LLBC caller widens a u32 argument to usize before the
-- live Index call. The source width bound is exclusive, even at MAX.
def widen (i : Nat) (wide : Bool) : Nat :=
  i % (if wide then 4294967296 * 4294967296 else 4294967296)

theorem argument_read (length : Step σ ε Nat) (read : Nat → Step σ ε α)
    (bounds : ε) (i : Nat) (wide : Bool) (word : i < 4294967296) :
    readAt length read bounds (widen i wide) = readAt length read bounds i := by
  have h : widen i wide = i := by
    unfold widen
    apply Nat.mod_eq_of_lt
    cases wide <;> simp <;> omega
  rw [h]

theorem last_word (wide : Bool) : widen 4294967295 wide = 4294967295 := by
  cases wide <;> decide

theorem read_failure (length : Step σ ε Nat) (read : Nat → Step σ ε α)
    (bounds token : ε) (i n : Nat) (s t u : σ) (size : length s = (.ok n, t))
    (inside : i < n) (failed : read i t = (.error token, u)) :
    readAt length read bounds i s = (.error token, u) := by
  rw [checked_read length read bounds i n s t size inside, failed]

#print axioms argument_read
#print axioms last_word
#print axioms read_failure
-- A move of an owned argument returns the receiver itself. The guard
-- can have arbitrary state effects and may stop the transfer.
def transfer (guard : Step σ ε Unit) (receiver : α) : Step σ ε α :=
  bindStep guard fun _ t => (.ok receiver, t)

theorem transfer_identity (guard : Step σ ε Unit) (receiver : α) (s t : σ)
    (ok : guard s = (.ok (), t)) :
    transfer guard receiver s = (.ok receiver, t) := by
  simp [transfer, bindStep, ok]

theorem transfer_failure (guard : Step σ ε Unit) (receiver : α) (s t : σ)
    (e : ε) (stop : guard s = (.error e, t)) :
    transfer guard receiver s = (.error e, t) := by
  simp [transfer, bindStep, stop]

-- The live removal operation includes the splice method call followed
-- by reading the first property of its return. These may fail separately.
def removeAt (length : Step σ ε Nat) (splice : Nat → Step σ ε α)
    (first : α → Step σ ε β) (bounds : ε) (index : Nat) : Step σ ε β :=
  readAt length (fun i => bindStep (splice i) first) bounds index

theorem short_remove (length : Step σ ε Nat) (splice : Nat → Step σ ε α)
    (first : α → Step σ ε β) (bounds : ε) (n i : Nat) (s t : σ)
    (size : length s = (.ok n, t)) (short : n ≤ i) :
    removeAt length splice first bounds i s = (.error bounds, t) := by
  simp [removeAt, readAt, bindStep, size, Nat.not_lt.mpr short]

theorem after_remove (length : Step σ ε Nat) (splice : Nat → Step σ ε α)
    (first : α → Step σ ε β) (bounds : ε) (n i : Nat) (s t u : σ) (result : α)
    (size : length s = (.ok n, t)) (inside : i < n) (done : splice i t = (.ok result, u)) :
    removeAt length splice first bounds i s = first result u := by
  simp [removeAt, readAt, bindStep, size, inside, done]

theorem splice_throw (length : Step σ ε Nat) (splice : Nat → Step σ ε α)
    (first : α → Step σ ε β) (bounds token : ε) (n i : Nat) (s t u : σ)
    (size : length s = (.ok n, t)) (inside : i < n) (stop : splice i t = (.error token, u)) :
    removeAt length splice first bounds i s = (.error token, u) := by
  simp [removeAt, readAt, bindStep, size, inside, stop]

#print axioms transfer_identity
#print axioms transfer_failure
#print axioms short_remove
#print axioms after_remove
#print axioms splice_throw
-- Decode the observed element directly. In particular false is a value,
-- and a numeric zero does not cross the Boolean boundary.
inductive Observed where
  | boolean : Bool → Observed
  | number : Nat → Observed

def boolElement : Observed → Option Bool
  | .boolean b => some b
  | .number _ => none

theorem bool_roundtrip (b : Bool) : boolElement (.boolean b) = some b := by rfl

theorem bool_reject_number (n : Nat) : boolElement (.number n) = none := by rfl

def observeBool (op : Step σ ε Observed) (invalid : ε) : Step σ ε Bool :=
  bindStep op fun x t => match boolElement x with
    | some b => (.ok b, t)
    | none => (.error invalid, t)

theorem invalid_after_read (op : Step σ ε Observed) (invalid : ε) (s t : σ) (n : Nat)
    (h : op s = (.ok (.number n), t)) :
    observeBool op invalid s = (.error invalid, t) := by
  simp [observeBool, bindStep, h, boolElement]

#print axioms bool_roundtrip
#print axioms bool_reject_number
#print axioms invalid_after_read

-- One observation of an array element, classified before any numeric
-- coercion. The Number classification and raw IEEE representation are
-- assumptions of this model. Bounds and observation order use readAt above.
inductive Numeric where
  | integer : Int → Numeric
  | negZero
  | otherNumber : BitVec 64 → Numeric
  | foreignValue

def signedElement : Numeric → Option Int
  | .integer n => if -2147483648 ≤ n ∧ n < 2147483648 then some n else none
  | .negZero => none
  | _ => none

def realElement : Numeric → Option Numeric
  | .foreignValue => none
  | n => some n

theorem signed_accepted (n i : Int) :
    signedElement (.integer n) = some i ↔ -2147483648 ≤ n ∧ n < 2147483648 ∧ i = n := by
  unfold signedElement
  split <;> simp_all <;> omega

theorem signed_negative_zero : signedElement .negZero = none := by rfl

theorem real_negative_zero : realElement .negZero = some .negZero := by rfl

theorem real_bits (b : BitVec 64) :
    realElement (.otherNumber b) = some (.otherNumber b) := by rfl

def decodeAfter (observe : Step σ ε Numeric) (decode : Numeric → Option α)
    (invalid : ε) : Step σ ε α :=
  bindStep observe fun x t => match decode x with
    | some y => (.ok y, t)
    | none => (.error invalid, t)

theorem post_effect_invalid (observe : Step σ ε Numeric) (decode : Numeric → Option α)
    (invalid : ε) (s t : σ) (x : Numeric) (done : observe s = (.ok x, t))
    (refused : decode x = none) : decodeAfter observe decode invalid s = (.error invalid, t) := by
  simp [decodeAfter, bindStep, done, refused]

theorem post_effect_throw (observe : Step σ ε Numeric) (decode : Numeric → Option α)
    (invalid token : ε) (s t : σ) (stop : observe s = (.error token, t)) :
    decodeAfter observe decode invalid s = (.error token, t) := by
  simp [decodeAfter, bindStep, stop]

#print axioms signed_accepted
#print axioms signed_negative_zero
#print axioms real_negative_zero
#print axioms real_bits
#print axioms post_effect_invalid
#print axioms post_effect_throw

-- Every effect includes the live method lookup and the write itself.
-- State belongs to the caller even when the method throws after a write.
def pushes (invoke : γ → Step σ ε Unit) : List γ → Step σ ε Unit
  | [] => fun s => (.ok (), s)
  | x :: xs => bindStep (invoke x) fun _ => pushes invoke xs

theorem slot_order (invoke : γ → Step σ ε Unit) (arg : Fin n → γ)
    (order : List (Fin n)) :
    pushes (fun i => invoke (arg i)) order = pushes invoke (order.map arg) := by
  induction order with
  | nil => rfl
  | cons i is ih => simp only [pushes, List.map_cons, ih]

theorem push_sequence (invoke : γ → Step σ ε Unit) (xs ys : List γ) :
    pushes invoke (xs ++ ys) = bindStep (pushes invoke xs) (fun _ => pushes invoke ys) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    funext s
    simp only [List.cons_append, pushes, ih, bindStep]
    cases invoke x s with
    | mk result t => cases result <;> rfl

theorem series_failure (invoke : γ → Step σ ε Unit) (xs ys : List γ) (x : γ)
    (s t u : σ) (token : ε) (done : pushes invoke xs s = (.ok (), t))
    (failed : invoke x t = (.error token, u)) :
    pushes invoke (xs ++ x :: ys) s = (.error token, u) := by
  rw [push_sequence]
  simp [bindStep, pushes, done, failed]

#print axioms slot_order
#print axioms push_sequence
#print axioms series_failure

-- Offset arithmetic is checked in the argument width even on a 64-bit
-- target. Only success may observe the receiver's current length.
def offsetRead (length : Step σ ε Nat) (read : Nat → Step σ ε α)
    (overflow bounds : ε) (wide : Bool) (i k : Nat) (subtract : Bool) : Step σ ε α :=
  if (if subtract then i < k else 4294967296 ≤ i + k) then
    fun s => (.error overflow, s)
  else readAt length read bounds (widen (if subtract then i - k else i + k) wide)

theorem before_length (length : Step σ ε Nat) (read : Nat → Step σ ε α)
    (overflow bounds : ε) (wide : Bool) (s : σ) (i k : Nat) (large : 4294967296 ≤ i + k) :
    offsetRead length read overflow bounds wide i k false s = (.error overflow, s) := by
  simp [offsetRead, large]

theorem before_zero (length : Step σ ε Nat) (read : Nat → Step σ ε α)
    (overflow bounds : ε) (wide : Bool) (s : σ) (i k : Nat) (small : i < k) :
    offsetRead length read overflow bounds wide i k true s = (.error overflow, s) := by
  simp [offsetRead, small]

theorem after_add (length : Step σ ε Nat) (read : Nat → Step σ ε α)
    (overflow bounds : ε) (wide : Bool) (i k : Nat) (fits : i + k < 4294967296) :
    offsetRead length read overflow bounds wide i k false = readAt length read bounds (i + k) := by
  simpa [offsetRead, Nat.not_le.mpr fits] using argument_read length read bounds (i + k) wide fits

theorem after_sub (length : Step σ ε Nat) (read : Nat → Step σ ε α)
    (overflow bounds : ε) (wide : Bool) (i k : Nat) (fits : i < 4294967296) (ok : k ≤ i) :
    offsetRead length read overflow bounds wide i k true = readAt length read bounds (i - k) := by
  simpa [offsetRead, Nat.not_lt.mpr ok] using argument_read length read bounds (i - k) wide (by omega)

#print axioms before_length
#print axioms before_zero
#print axioms after_add
#print axioms after_sub

-- The length belongs to the state left by the final successful push.
-- A method lookup may throw, re-enter or mutate the caller's array.
section
variable (invoke : γ → Step σ ε Unit) (xs : List γ) (length : Step σ ε Nat)
    (splice : Nat → Step σ ε α) (first : α → Step σ ε β) (bounds : ε) (i : Nat)
    (s t u : σ)

def pushRemove := bindStep (pushes invoke xs) fun _ => removeAt length splice first bounds i

theorem failed_prefix (token : ε) (failed : pushes invoke xs s = (.error token, t)) :
    pushRemove invoke xs length splice first bounds i s = (.error token, t) := by
  simp [pushRemove, bindStep, failed]

theorem committed_prefix (done : pushes invoke xs s = (.ok (), t)) :
    pushRemove invoke xs length splice first bounds i s = removeAt length splice first bounds i t := by
  simp [pushRemove, bindStep, done]

theorem shortened_after_push (n : Nat) (done : pushes invoke xs s = (.ok (), t))
    (size : length t = (.ok n, u)) (short : n ≤ i) :
    pushRemove invoke xs length splice first bounds i s = (.error bounds, u) := by
  rw [committed_prefix invoke xs length splice first bounds i s t done]
  exact short_remove length splice first bounds n i t u size short

theorem failed_splice_after_push (n : Nat) (r : σ) (token : ε)
    (done : pushes invoke xs s = (.ok (), t)) (size : length t = (.ok n, u))
    (inside : i < n) (stop : splice i u = (.error token, r)) :
    pushRemove invoke xs length splice first bounds i s = (.error token, r) := by
  rw [committed_prefix invoke xs length splice first bounds i s t done]
  exact splice_throw length splice first bounds token n i t u r size inside stop
end

#print axioms failed_prefix
#print axioms committed_prefix
#print axioms shortened_after_push
#print axioms failed_splice_after_push

-- Capture each successful scalar. A subsequent access must observe the
-- state left by that access, even when both literal indices are equal.
section
variable (length : Step σ ε Nat) (read : Nat → Step σ ε α) (bounds : ε)
    (op : α → α → Except ε α) (i j : Nat) (s t u : σ)

def pairRead := bindStep (readAt length read bounds i) fun x =>
  bindStep (readAt length read bounds j) fun y state => (op x y, state)

theorem first_stop (token : ε) (h : readAt length read bounds i s = (.error token, t)) :
    pairRead length read bounds op i j s = (.error token, t) := by
  simp [pairRead, bindStep, h]

theorem second_stop (x : α) (token : ε)
    (h : readAt length read bounds i s = (.ok x, t))
    (k : readAt length read bounds j t = (.error token, u)) :
    pairRead length read bounds op i j s = (.error token, u) := by
  simp [pairRead, bindStep, h, k]

theorem checked_after_reads (x y : α)
    (h : readAt length read bounds i s = (.ok x, t))
    (k : readAt length read bounds j t = (.ok y, u)) :
    pairRead length read bounds op i j s = (op x y, u) := by
  simp [pairRead, bindStep, h, k]
end

#print axioms first_stop
#print axioms second_stop
#print axioms checked_after_reads

-- The signed range check runs after the second observation and retains
-- its state on a trap. A floating operation is an opaque function on bits.
def narrowSigned (overflow : ε) (z : Int) : Except ε Int :=
  if -2147483648 ≤ z ∧ z < 2147483648 then .ok z else .error overflow

theorem signed_overflow_after_reads (length : Step σ ε Nat) (read : Nat → Step σ ε Int)
    (bounds overflow : ε) (combine : Int → Int → Int) (i j : Nat) (s t u : σ) (x y : Int)
    (first : readAt length read bounds i s = (.ok x, t))
    (second : readAt length read bounds j t = (.ok y, u))
    (outside : combine x y < -2147483648 ∨ 2147483648 ≤ combine x y) :
    pairRead length read bounds (fun a b => narrowSigned overflow (combine a b)) i j s =
      (.error overflow, u) := by
  rw [checked_after_reads length read bounds _ i j s t u x y first second]
  unfold narrowSigned
  split
  · omega
  · rfl

theorem float_operands (length : Step σ ε Nat) (read : Nat → Step σ ε (BitVec 64))
    (bounds : ε) (combine : BitVec 64 → BitVec 64 → BitVec 64) (i j : Nat) (s t u : σ)
    (x y : BitVec 64) (first : readAt length read bounds i s = (.ok x, t))
    (second : readAt length read bounds j t = (.ok y, u)) :
    pairRead length read bounds (fun a b => .ok (combine a b)) i j s = (.ok (combine x y), u) :=
  checked_after_reads length read bounds _ i j s t u x y first second

theorem signed_upper : narrowSigned true 2147483648 = .error true := by rfl
theorem signed_lower : narrowSigned true (-2147483648) = .ok (-2147483648) := by rfl

#print axioms signed_overflow_after_reads
#print axioms float_operands
#print axioms signed_upper
#print axioms signed_lower

-- This model uses mathematical products. It assumes the host implements
-- the checked scalar operation and the two separately observed reads.
def checkedProduct (overflow : ε) (x y : Nat) : Except ε Nat :=
  if x * y < 4294967296 then .ok (x * y) else .error overflow

section
variable (length : Step σ ε Nat) (read : Nat → Step σ ε Nat) (bounds overflow : ε)
    (i j x y : Nat) (s t u : σ)
    (first : readAt length read bounds i s = (.ok x, t))
    (second : readAt length read bounds j t = (.ok y, u))

include first second in
theorem product_fits (fits : x * y < 4294967296) :
    pairRead length read bounds (checkedProduct overflow) i j s = (.ok (x * y), u) := by
  rw [checked_after_reads length read bounds (checkedProduct overflow) i j s t u x y first second]
  simp [checkedProduct, fits]

include first second in
theorem product_overflow (tooLarge : 4294967296 ≤ x * y) :
    pairRead length read bounds (checkedProduct overflow) i j s = (.error overflow, u) := by
  rw [checked_after_reads length read bounds (checkedProduct overflow) i j s t u x y first second]
  simp [checkedProduct, Nat.not_lt.mpr tooLarge]

end

theorem product_limit : checkedProduct true 65535 65537 = .ok 4294967295 := by rfl
theorem product_exceeds : checkedProduct true 65536 65536 = .error true := by rfl

#print axioms product_fits
#print axioms product_overflow
#print axioms product_limit
#print axioms product_exceeds

-- Resolve each index against the immutable parameters of this invocation.
-- A host read can change the vector, but cannot change these arguments.
inductive IndexSource where
  | constant (index : Nat)
  | argument (slot : Nat)

def indexAt (args : List Nat) : IndexSource → Option Nat
  | .constant i => some i
  | .argument k => args[k]?

def indexedReads (length : Step σ ε Nat) (read : Nat → Step σ ε Nat)
    (bounds : ε) (op : Nat → Nat → Except ε Nat) (args : List Nat)
    (a b : IndexSource) : Option (Step σ ε Nat) := do
  let i ← indexAt args a
  let j ← indexAt args b
  pure (pairRead length read bounds op i j)

section
variable (length : Step σ ε Nat) (read : Nat → Step σ ε Nat)
    (bounds : ε) (op : Nat → Nat → Except ε Nat)

theorem reversed_arguments (i j : Nat) :
    indexedReads length read bounds op [i,j] (.argument 1) (.argument 0)
      = some (pairRead length read bounds op j i) := by rfl

theorem repeated_argument (i : Nat) :
    indexedReads length read bounds op [i] (.argument 0) (.argument 0)
      = some (pairRead length read bounds op i i) := by rfl

theorem missing_argument (i j : Nat) :
    indexedReads length read bounds op [i] (.constant j) (.argument 1)
      = none := by rfl

theorem carried_argument (args : List Nat) (a b : IndexSource) (i j x y : Nat) (s t u : σ)
    (left : indexAt args a = some i) (right : indexAt args b = some j)
    (h : readAt length read bounds i s = (.ok x, t))
    (k : readAt length read bounds j t = (.ok y, u)) :
    (indexedReads length read bounds op args a b).map (fun f => f s) = some (op x y, u) := by
  simp [indexedReads, left, right, checked_after_reads length read bounds op i j s t u x y h k]

end

#print axioms reversed_arguments
#print axioms repeated_argument
#print axioms missing_argument
#print axioms carried_argument

-- The Aeneas source certifies a read of a pure vector. Interpreting that
-- vector as a JS receiver requires an additional observation contract.
-- The guard checks the array, then its scalar selector. A successful
-- guard may already have changed the receiver through a getter.
section FunctionalRead
variable (length : Step σ ε Nat) (read : Nat → Step σ ε α)
  (guard : Step σ ε Unit) (overflow bounds : ε)

def liveIndex (i k : Nat) (sub : Bool) : Step σ ε α :=
  bindStep guard fun _ => offsetRead length read overflow bounds true i k sub

theorem guard_stops (i k : Nat) (sub : Bool) (s t : σ) (e : ε)
    (failed : guard s = (.error e, t)) :
    liveIndex length read guard overflow bounds i k sub s = (.error e, t) := by
  simp [liveIndex, bindStep, failed]

theorem no_length_on_overflow (i k : Nat) (s t : σ) (ok : guard s = (.ok (), t))
    (large : 4294967296 ≤ i + k) :
    liveIndex length read guard overflow bounds i k false s = (.error overflow, t) := by
  simp [liveIndex, bindStep, ok, before_length length read overflow bounds true t i k large]

theorem live_selector (i k : Nat) (s t : σ) (ok : guard s = (.ok (), t))
    (fits : i + k < 4294967296) :
    liveIndex length read guard overflow bounds i k false s =
      readAt length read bounds (i + k) t := by
  rw [liveIndex, after_add length read overflow bounds true i k fits]
  simp [bindStep, ok]

theorem stable_read (xs : List α) (s t u v : σ) (i k : Nat)
    (ok : guard s = (.ok (), t)) (fits : i + k < 4294967296)
    (size : length t = (.ok xs.length, u)) (inside : i + k < xs.length)
    (element : read (i + k) u = (.ok xs[i + k], v)) :
    liveIndex length read guard overflow bounds i k false s = (.ok xs[i + k], v) := by
  rw [live_selector length read guard overflow bounds i k s t ok fits,
    checked_read length read bounds (i + k) xs.length t u size inside, element]

theorem changed_length (s t u : σ) (i k n : Nat)
    (ok : guard s = (.ok (), t)) (fits : i < 4294967296) (enough : k ≤ i)
    (size : length t = (.ok n, u)) (short : n ≤ i - k) :
    liveIndex length read guard overflow bounds i k true s = (.error bounds, u) := by
  rw [liveIndex, after_sub length read overflow bounds true i k fits enough]
  exact shortened guard length read bounds (i - k) n s t u ok size short

#print axioms guard_stops
#print axioms no_length_on_overflow
#print axioms live_selector
#print axioms stable_read
#print axioms changed_length
end FunctionalRead

-- A record guard can itself call a getter. Project the field again after
-- validation, then retain that particular array through its length and read.
section FieldRead
variable (guard : Step σ ε Unit) (project : Step σ ε ρ)
    (size : ρ → Step σ ε Nat) (get : ρ → Nat → Step σ ε α) (bounds : ε)

def fieldIndex (i : Nat) : Step σ ε α :=
  bindStep guard fun _ => bindStep project fun receiver =>
    readAt (size receiver) (get receiver) bounds i

theorem field_throw (i : Nat) (s t u : σ) (e : ε)
    (ok : guard s = (.ok (), t)) (failed : project t = (.error e, u)) :
    fieldIndex guard project size get bounds i s = (.error e, u) := by
  simp [fieldIndex, bindStep, ok, failed]

theorem field_receiver (i n : Nat) (s t u v : σ) (receiver : ρ)
    (ok : guard s = (.ok (), t)) (borrow : project t = (.ok receiver, u))
    (len : size receiver u = (.ok n, v)) (inside : i < n) :
    fieldIndex guard project size get bounds i s = get receiver i v := by
  simp [fieldIndex, readAt, bindStep, ok, borrow, len, inside]

theorem field_short (i n : Nat) (s t u v : σ) (receiver : ρ)
    (ok : guard s = (.ok (), t)) (borrow : project t = (.ok receiver, u))
    (len : size receiver u = (.ok n, v)) (short : n ≤ i) :
    fieldIndex guard project size get bounds i s = (.error bounds, v) := by
  simp [fieldIndex, readAt, bindStep, ok, borrow, len, Nat.not_lt.mpr short]

#print axioms field_throw
#print axioms field_receiver
#print axioms field_short
end FieldRead

-- The outer tag is the null test on the argument itself. A present
-- wrapper reuses fieldIndex, so a getter during validation cannot stand
-- in for the later borrow. Its fallback never handles an indexing error.
section OptionalRead
variable (guard : Step σ ε Unit) (project : Step σ ε ρ)
    (size : ρ → Step σ ε Nat) (get : ρ → Nat → Step σ ε α)
    (bounds : ε) (fallback : α)

def optionalIndex (present : Bool) (i : Nat) : Step σ ε α :=
  bindStep guard fun _ =>
    if present then bindStep project fun receiver =>
      readAt (size receiver) (get receiver) bounds i
    else fun t => (.ok fallback, t)

theorem optional_guard_error (present : Bool) (i : Nat) (s t : σ) (e : ε)
    (failed : guard s = (.error e, t)) :
    optionalIndex guard project size get bounds fallback present i s = (.error e, t) := by
  simp [optionalIndex, bindStep, failed]

theorem optional_absent (i : Nat) (s t : σ) (ok : guard s = (.ok (), t)) :
    optionalIndex guard project size get bounds fallback false i s = (.ok fallback, t) := by
  simp [optionalIndex, bindStep, ok]

theorem optional_present (i : Nat) :
    optionalIndex guard project size get bounds fallback true i =
      fieldIndex guard project size get bounds i := by
  simp [optionalIndex, fieldIndex]

theorem optional_stable (xs : List α) (i : Nat) (s t u v w : σ) (receiver : ρ)
    (ok : guard s = (.ok (), t)) (borrow : project t = (.ok receiver, u))
    (len : size receiver u = (.ok xs.length, v)) (inside : i < xs.length)
    (item : get receiver i v = (.ok xs[i], w)) :
    optionalIndex guard project size get bounds fallback true i s = (.ok xs[i], w) := by
  rw [optional_present, field_receiver guard project size get bounds i xs.length s t u v
    receiver ok borrow len inside, item]

theorem optional_short (i n : Nat) (s t u v : σ) (receiver : ρ)
    (ok : guard s = (.ok (), t)) (borrow : project t = (.ok receiver, u))
    (len : size receiver u = (.ok n, v)) (short : n ≤ i) :
    optionalIndex guard project size get bounds fallback true i s = (.error bounds, v) := by
  rw [optional_present]
  exact field_short guard project size get bounds i n s t u v receiver ok borrow len short

#print axioms optional_guard_error
#print axioms optional_absent
#print axioms optional_present
#print axioms optional_stable
#print axioms optional_short
end OptionalRead

-- Stable observations give the pure pair. Each length and element still
-- has its own state transition in the live interpretation.
theorem stable_pair (length : Step σ ε Nat) (read : Nat → Step σ ε α)
    (bounds : ε) (op : α → α → Except ε α) (xs : List α)
    (i j : Nat) (s t u v w : σ) (left : i < xs.length) (right : j < xs.length)
    (size₁ : length s = (.ok xs.length, t)) (first : read i t = (.ok xs[i], u))
    (size₂ : length u = (.ok xs.length, v)) (second : read j v = (.ok xs[j], w)) :
    pairRead length read bounds op i j s = (op xs[i] xs[j], w) := by
  apply checked_after_reads length read bounds op i j s u w xs[i] xs[j]
  · rw [checked_read length read bounds i xs.length s t size₁ left, first]
  · rw [checked_read length read bounds j xs.length u v size₂ right, second]

#print axioms stable_pair

end LiveWordVectors
