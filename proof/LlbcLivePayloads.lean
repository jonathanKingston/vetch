import Std

/-! Abstract getter schedules for the checked live payload specialization.
The state may include aliases, a heap and an observation trace. A read can
mutate it even when raising an arbitrary exception token. The public guard
and the private field use are separate reads. -/
namespace LlbcLivePayloads

abbrev Step (σ ε α : Type) := σ → Except ε α × σ

def bindStep (read : Step σ ε α) (next : α → Step σ ε β) : Step σ ε β :=
  fun s => match read s with
    | (.ok v, t) => next v t
    | (.error e, t) => (.error e, t)

def guard (read : Step σ ε α) (error : ε) (test : α → Bool) (next : Step σ ε β) :=
  bindStep read fun v t =>
    if test v then next t else (.error error, t)

-- A stronger pure predicate on each captured local does not change the
-- read schedule on the admitted domain. Failed reads need no hypothesis.
theorem guard_agrees (read : Step σ ε α) (error : ε) (old live : α → Bool)
    (admitted : ∀ s v t, read s = (.ok v, t) → live v = true)
    (implies : ∀ v, live v = true → old v = true) (next : Step σ ε β) :
    guard read error live next = guard read error old next := by
  funext s
  cases h : read s with
  | mk result t =>
    cases result with
    | ok v =>
      have hv := admitted s v t h
      simp [guard, bindStep, h, hv, implies v hv]
    | error _ => simp [guard, bindStep, h]

def triple (read : Step σ ε α) (error : ε) (a b c : α → Bool) (next : Step σ ε β) :=
  guard read error a (guard read error b (guard read error c next))

-- The continuation is arbitrary. It may validate a second argument which
-- mutates the first, or throw before the body observes the first again.
theorem three_observations (read : Step σ ε α) (error : ε) (a b c valid : α → Bool)
    (admitted : ∀ s v t, read s = (.ok v, t) → valid v = true)
    (ha : ∀ v, valid v = true → a v = true) (hb : ∀ v, valid v = true → b v = true)
    (hc : ∀ v, valid v = true → c v = true) (next : Step σ ε β) :
    triple read error valid valid valid next = triple read error a b c next := by
  unfold triple
  rw [guard_agrees read error a valid admitted ha,
      guard_agrees read error b valid admitted hb,
      guard_agrees read error c valid admitted hc]

theorem invalid_second (read : Step σ ε α) (error : ε) (valid : α → Bool)
    (next : Step σ ε β) (s t u : σ) (a b : α)
    (first : read s = (.ok a, t)) (ok : valid a = true)
    (second : read t = (.ok b, u)) (bad : valid b = false) :
    triple read error valid valid valid next s = (.error error, u) := by
  simp [triple, guard, bindStep, first, ok, second, bad]

-- The caller is exported. Its callee may or may not be selected in the
-- public manifest. The same argument identity flows across both checks.
def forward (selected : Bool) (check : Step σ ε β → Step σ ε β) (body : Step σ ε β) :=
  check (if selected then check body else body)

theorem forward_agrees (selected : Bool) (read : Step σ ε α) (error : ε)
    (a b c valid : α → Bool) (body : Step σ ε β)
    (admitted : ∀ s v t, read s = (.ok v, t) → valid v = true)
    (ha : ∀ v, valid v = true → a v = true) (hb : ∀ v, valid v = true → b v = true)
    (hc : ∀ v, valid v = true → c v = true) :
    forward selected (triple read error valid valid valid) body =
      forward selected (triple read error a b c) body := by
  have h : triple read error valid valid valid (β := β) =
      triple read error a b c := funext (three_observations read error a b c valid admitted ha hb hc)
  rw [h]

-- A nested discriminant selects the branch. A subsequent projection starts
-- again at the parent place and can yield a different child identity.
def nested (parent : Step σ ε α) (tag : α → Step σ ε Bool)
    (field : α → Step σ ε β) (other : Step σ ε β) :=
  bindStep parent fun item => bindStep (tag item) fun selected =>
    if selected then bindStep parent field else other

theorem fresh_child (parent : Step σ ε α) (tag : α → Step σ ε Bool)
    (field : α → Step σ ε β) (other : Step σ ε β) (s t u w : σ) (x y : α)
    (first : parent s = (.ok x, t)) (branch : tag x t = (.ok true, u))
    (later : parent u = (.ok y, w)) :
    nested parent tag field other s = field y w := by
  simp [nested, bindStep, first, branch, later]

theorem throwing_child (parent : Step σ ε α) (tag : α → Step σ ε Bool)
    (field : α → Step σ ε β) (other : Step σ ε β) (s t u w : σ) (x : α) (token : ε)
    (first : parent s = (.ok x, t)) (branch : tag x t = (.ok true, u))
    (later : parent u = (.error token, w)) :
    nested parent tag field other s = (.error token, w) := by
  simp [nested, bindStep, first, branch, later]

-- Concrete witnesses project the radius reads alone. The final addition
-- uses a bound scalar twice, so a fifth property access would be observable.
def nextRadius : Step Nat Unit Nat := fun n => (.ok (n+1), n+1)
def valid (n : Nat) : Bool := decide (n < 2^32)
def checkRadius (read : Step σ Unit Nat) (next : Step σ Unit β) :=
  triple read () valid valid valid next

theorem circle :
    checkRadius nextRadius (bindStep nextRadius fun r s => (.ok (r+r), s)) 0 =
      (.ok 8, 4) := by rfl

theorem public_callee :
    forward true (checkRadius nextRadius) nextRadius 0 = (.ok 7, 7) := by rfl

theorem private_callee :
    forward false (checkRadius nextRadius) nextRadius 0 = (.ok 4, 4) := by rfl

def firstArg : Step (Nat × Nat) Unit Nat := fun s => (.ok s.1, s)
def secondArg : Step (Nat × Nat) Unit Nat := fun s => (.ok 2, (10, s.2 + 1))
def addArgs := bindStep firstArg fun a => bindStep secondArg fun b s => (.ok (a+b), s)

theorem cross_argument :
    checkRadius firstArg (checkRadius secondArg addArgs) (7, 0) = (.ok 12, (10, 4)) := by rfl

-- Each guard rereads a complete field path. The path may revisit an
-- ancestor multiple times and each access may replace its child or throw.
def fieldPath (read : Nat → Nat → Step σ ε Nat) (root : Nat) :
    List Nat → Step σ ε Nat
  | [] => fun s => (.ok root, s)
  | key :: tail => bindStep (read root key) fun child => fieldPath read child tail

theorem path_continuation (read : Nat → Nat → Step σ ε Nat)
    (startPath endPath : List Nat) (root : Nat) :
    fieldPath read root (startPath ++ endPath) =
      bindStep (fieldPath read root startPath) (fun child => fieldPath read child endPath) := by
  induction startPath generalizing root with
  | nil => rfl
  | cons key tail ih =>
    funext s
    cases h : read root key s with
    | mk result t =>
      cases result <;> simp [fieldPath, bindStep, h, ih]

theorem two_live_product_reads (read : Nat → Nat → Step σ ε Nat)
    (root : Nat) (startPath left right : List Nat)
    (combine : Nat → Nat → Step σ ε β) :
    bindStep (fieldPath read root (startPath ++ left)) (fun a =>
      bindStep (fieldPath read root (startPath ++ right)) (combine a)) =
    bindStep (bindStep (fieldPath read root startPath) fun child => fieldPath read child left)
      (fun a => bindStep (bindStep (fieldPath read root startPath) fun child => fieldPath read child right)
        (combine a)) := by
  rw [path_continuation read startPath left, path_continuation read startPath right]

theorem stopped_product_read (read : Nat → Nat → Step σ ε Nat)
    (root : Nat) (startPath rest : List Nat) (s t : σ) (failure : ε)
    (stop : fieldPath read root startPath s = (.error failure, t)) :
    fieldPath read root (startPath ++ rest) s = (.error failure, t) := by
  rw [path_continuation]
  simp [bindStep, stop]

-- The public guard may observe or change the heap. A direct owned move
-- keeps the original identity and must neither reread nor rebuild fields.
def transfer (check : Step σ ε Unit) (original : α) : Step σ ε α :=
  bindStep check fun _ t => (.ok original, t)

theorem transfer_after_check (check : Step σ ε Unit) (original : α) (s t : σ)
    (passed : check s = (.ok (), t)) :
    transfer check original s = (.ok original, t) := by
  simp [transfer, bindStep, passed]

theorem transfer_stops (check : Step σ ε Unit) (original : α) (s t : σ) (token : ε)
    (failed : check s = (.error token, t)) :
    transfer check original s = (.error token, t) := by
  simp [transfer, bindStep, failed]

theorem transfer_alias (check : Step σ ε Unit) (original : α) (next : α → Step σ ε β) :
    bindStep (transfer check original) next = bindStep check (fun _ => next original) := by
  funext s
  cases h : check s with
  | mk result t => cases result <;> simp [transfer, bindStep, h]

-- The public wrapper guards the receiver first and then each scalar.
-- The private body cannot run if any later scalar guard fails.
def guardedReceiver (receiver scalars : Step σ ε Unit) (body : Step σ ε α) :=
  bindStep receiver fun _ => bindStep scalars fun _ => body

theorem receiver_before_scalar (receiver scalars : Step σ ε Unit)
    (body : Step σ ε α) (s t u : σ) (e : ε)
    (checked : receiver s = (.ok (), t)) (bad : scalars t = (.error e, u)) :
    guardedReceiver receiver scalars body s = (.error e, u) := by
  simp [guardedReceiver, bindStep, *]

theorem fresh_after_scalars (receiver scalars : Step σ ε Unit)
    (body : Step σ ε α) (s t u : σ)
    (checked : receiver s = (.ok (), t)) (passed : scalars t = (.ok (), u)) :
    guardedReceiver receiver scalars body s = body u := by
  simp [guardedReceiver, bindStep, *]

#print axioms receiver_before_scalar
#print axioms fresh_after_scalars
#print axioms transfer_after_check
#print axioms transfer_stops
#print axioms transfer_alias
#print axioms path_continuation
#print axioms two_live_product_reads
#print axioms stopped_product_read
#print axioms guard_agrees
#print axioms three_observations
#print axioms invalid_second
#print axioms forward_agrees
#print axioms public_callee
#print axioms private_callee
#print axioms fresh_child
#print axioms throwing_child
#print axioms circle
#print axioms cross_argument
-- The signed guard evaluates integer, lower bound, upper bound and
-- negative zero independently. The body reads the field once more.
def signedGuard (read : Step σ ε α) (error : ε) (a b c d : α → Bool) (next : Step σ ε β) :=
  triple read error a b c (guard read error d next)

theorem signed_fresh (read : Step σ ε α) (error : ε) (a b c d : α → Bool)
    (s t u v w z : σ) (i j k l result : α)
    (r1 : read s = (.ok i,t)) (h1 : a i = true)
    (r2 : read t = (.ok j,u)) (h2 : b j = true)
    (r3 : read u = (.ok k,v)) (h3 : c k = true)
    (r4 : read v = (.ok l,w)) (h4 : d l = true)
    (r5 : read w = (.ok result,z)) :
    signedGuard read error a b c d read s = (.ok result,z) := by
  simp [signedGuard, triple, guard, bindStep, r1, r2, r3, r4, r5, h1, h2, h3, h4]

theorem signed_stops (read : Step σ ε α) (error : ε) (a b c d : α → Bool)
    (s t u v w : σ) (i j k : α) (token : ε) (next : Step σ ε β)
    (r1 : read s = (.ok i,t)) (h1 : a i = true)
    (r2 : read t = (.ok j,u)) (h2 : b j = true)
    (r3 : read u = (.ok k,v)) (h3 : c k = true)
    (r4 : read v = (.error token,w)) :
    signedGuard read error a b c d next s = (.error token,w) := by
  simp [signedGuard, triple, guard, bindStep, r1, r2, r3, r4, h1, h2, h3]

theorem signed_count :
    signedGuard nextRadius () valid valid valid valid nextRadius 0 = (.ok 5, 5) := by rfl

#print axioms signed_count
#print axioms signed_fresh
#print axioms signed_stops

-- A pure matcher can collapse the second observation after a failed
-- pattern. Keep it explicit at the browser boundary. The replay table
-- must agree at the selected tag, even though a later read may change it.
def rematch (read : Step σ ε ι) (first : ι → Bool)
    (selected : Step σ ε α) (table : ι → α) : Step σ ε α :=
  bindStep read fun tag =>
    if first tag then selected else bindStep read fun later state => (.ok (table later), state)

theorem rematch_stable (read : Step σ ε ι) (first : ι → Bool)
    (selected : Step σ ε α) (table pureArm : ι → α) (s : σ) (tag : ι)
    (stable : read s = (.ok tag,s)) (same : first tag = false → table tag = pureArm tag) :
    rematch read first selected table s =
      if first tag then selected s else (.ok (pureArm tag),s) := by
  cases h : first tag with
  | true => simp [rematch, bindStep, stable,h]
  | false => simp [rematch, bindStep, stable,h,same h]

theorem rematch_after_fallthrough (read : Step σ ε ι) (first : ι → Bool)
    (selected : Step σ ε α) (table : ι → α) (s t u : σ) (tag next : ι)
    (start : read s = (.ok tag,t)) (miss : first tag = false)
    (later : read t = (.ok next,u)) :
    rematch read first selected table s = (.ok (table next),u) := by
  simp [rematch,bindStep,start,miss,later]

theorem rematch_stops (read : Step σ ε ι) (first : ι → Bool)
    (selected : Step σ ε α) (table : ι → α) (s t u : σ) (tag : ι) (token : ε)
    (start : read s = (.ok tag,t)) (miss : first tag = false)
    (later : read t = (.error token,u)) :
    rematch read first selected table s = (.error token,u) := by
  simp [rematch,bindStep,start,miss,later]

#print axioms rematch_stable
#print axioms rematch_after_fallthrough
#print axioms rematch_stops
end LlbcLivePayloads
