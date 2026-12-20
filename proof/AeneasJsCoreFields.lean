import AeneasJsCoreSound
import JsCoreRecordEntry

/-! Checked arithmetic on stable two-word records. Both operand selections
    are fixed by a successful check of the parsed public JavaScript. The
    source equation comes from the exported Aeneas program of this build. -/
set_option Aeneas.customDoElab false

namespace AeneasJsCoreFields
open Aeneas Aeneas.Std AeneasJsCoreSound
open JsCore JsCore.Scalar JsCore.RecordGuard JsCore.RecordWorker JsCore.RecordEntry

def row (x y : U32) : Pair := ⟨x.val,y.val,u32_bounds x,u32_bounds y⟩

def pick (x y : U32) (other : Bool) := if other then y else x

def rhs (a b c d : U32) (other : Bool) : Form → U32
  | .same => pick a b other
  | .across => pick c d other
  | .scalar => c

noncomputable def operation (op : Op) (x y : U32) : Result U32 :=
  match op with
  | .add => x + y
  | .sub => x - y
  | .mul => x * y
  | .div => x / y
  | .rem => x % y

def Agrees (model : Result U32) (js : Except Fault (JsCore.Value × Heap)) : Prop :=
  (∀ r, model = .ok r → ∃ h, js = .ok (.num r.val,h)) ∧
  (∀ err, model = .fail err → js = .error .thrown)

theorem agrees_answer {model : Result U32} (op : Op) (x y : U32) (h : Heap)
    (same : (do return AeneasScalar.Value.uint (← operation op x y)) =
      (do return AeneasScalar.Value.uint (← model))) :
    Agrees model (answer op h x.val y.val) := by
  have good (z : U32) (ok : operation op x y = .ok z)
      (matchValue : op.apply x.val y.val = (z.val : Int)) :
      Agrees model (answer op h x.val y.val) := by
    rw [ok] at same
    have limits := u32_bounds z
    unfold answer
    rw [matchValue, ite_eq_left limits]
    constructor
    · intro r hr
      rw [hr] at same
      have hz : z = r := by simpa [Functor.map] using same
      exact ⟨h,by rw [hz]⟩
    · intro err he
      rw [he] at same
      simp [Functor.map] at same
  have bad {err : Error} (fail : operation op x y = .fail err)
      (outside : ¬ (0 ≤ op.apply x.val y.val ∧ op.apply x.val y.val ≤ u32Max)) :
      Agrees model (answer op h x.val y.val) := by
    rw [fail] at same
    constructor
    · intro r hr
      rw [hr] at same
      simp [Functor.map] at same
    · intro _ _
      simp [answer, outside]
  have boundX := u32_bounds x
  have boundY := u32_bounds y
  cases op with
  | add =>
    by_cases room : x.val + y.val ≤ U32.max
    · obtain ⟨z,ok,value⟩ := add_ok x y room
      exact good z ok (by simp [Op.apply,value])
    · apply bad (add_fail x y (Nat.lt_of_not_ge room))
      rw [u32_max] at room
      simp only [Op.apply,u32Max]
      omega
  | sub =>
    by_cases room : y.val ≤ x.val
    · obtain ⟨z,ok,value⟩ := sub_ok x y room
      exact good z ok (by simp only [Op.apply]; omega)
    · apply bad (sub_fail x y (Nat.lt_of_not_ge room))
      simp only [Op.apply]
      omega
  | mul =>
    by_cases room : x.val * y.val ≤ U32.max
    · obtain ⟨z,ok,value⟩ := mul_ok x y room
      exact good z ok (by simp [Op.apply,value])
    · apply bad (mul_fail x y (Nat.lt_of_not_ge room))
      rw [u32_max] at room
      simp only [Op.apply,u32Max]
      intro ⟨_,fits⟩
      exact room (by exact_mod_cast fits)
  | div =>
    by_cases zero : y.val = 0
    · exact bad (div_fail x y zero) (by simp [Op.apply, zero])
    · obtain ⟨z, ok, value⟩ := div_ok x y zero
      exact good z ok (by simp [Op.apply, zero, value])
  | rem =>
    by_cases zero : y.val = 0
    · exact bad (rem_fail x y zero) (by simp [Op.apply, zero])
    · obtain ⟨z, ok, value⟩ := rem_ok x y zero
      exact good z ok (by simp [Op.apply, zero, value])

theorem agrees {p : Program} {path publicName : String} {s : Layout} {form : Form}
    {op : Op} (left right : Bool)
    (pass : validates p path publicName s form (key s left) (key s right) op = true)
    (a b c d : U32) {model : Result U32} {tree : Result AeneasScalar.Value}
    (source : tree = (do return AeneasScalar.Value.uint (← model)))
    (same : tree = (do return AeneasScalar.Value.uint (← operation op (pick a b left) (rhs a b c d right form)))) :
    Agrees model (callExport (fuel form) p path publicName (arguments s (row a b) (row c d) form)) := by
  rw [stable pass]
  have leftVal : (row a b).read left = ((pick a b left).val : Int) := by
    cases left <;> rfl
  have rightVal : rightValue (row a b) (row c d) right form = ((rhs a b c d right form).val : Int) := by
    cases form <;> cases right <;> rfl
  rw [leftVal,rightVal]
  exact agrees_answer op _ _ _ (same.symm.trans source)

theorem agrees_shared {p : Program} {path publicName : String} {s : Layout}
    {op : Op} (left right : Bool)
    (pass : validates p path publicName s .across (key s left) (key s right) op = true)
    (a b : U32) {model : Result U32} {tree : Result AeneasScalar.Value}
    (source : tree = (do return AeneasScalar.Value.uint (← model)))
    (same : tree = (do return AeneasScalar.Value.uint (← operation op (pick a b left) (pick a b right)))) :
    ∃ n, boundTo p path publicName n = true ∧ Agrees model
      (callFunction (fuel .across) p path n [.ref 0, .ref 0] [(row a b).obj s]) := by
  obtain ⟨entry, found, run⟩ := stable_shared pass (row a b)
  refine ⟨entry, found, ?_⟩
  have read (which : Bool) : (row a b).read which = ((pick a b which).val : Int) := by
    cases which <;> rfl
  rw [run, read, read]
  exact agrees_answer op _ _ _ (same.symm.trans source)

end AeneasJsCoreFields
