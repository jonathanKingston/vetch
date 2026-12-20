import JsCoreSym
import JsCoreMono

/-!
# The map helpers the default emitter prints

`$mapOption(old)` and `$mapInsert(map, key, value)`, run on concrete values:
the executor reads a call of `$mapInsert` as a write to the map's log, and
these lemmas are what it stands on.
-/

namespace JsCore.Sym
open JsCore JsCore.Scalar
set_option linter.unusedSimpArgs false

def optionBody (v : Name) : List Stmt :=
  [.ret (some (.cond (.bin .strictEq (.var v) .undef) .null (.object .record [("value", .var v)])))]

def insertBody (m k v o g : Name) : List Stmt :=
  [.decl true [(o, some (.mapCall .get (.var m) [.var k]))],
   .eval (.mapCall .set (.var m) [.var k, .var v]), .ret (some (.call g [.var o]))]

theorem mapOption?_spec {fn : Function} (h : mapOption? fn = true) : ∃ v, fn.params = [v] ∧ fn.body = optionBody v := by
  unfold mapOption? at h
  split at h
  · rename_i v v1 v2 hp hb
    simp only [decide_eq_true_eq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨_, hp, hb⟩
  · cases h

theorem mapInsert?_spec {p : Program} {path : String} {fn : Function} (h : mapInsert? p path fn = true) :
    ∃ m k v o g path' opt, fn.params = [m, k, v] ∧ fn.body = insertBody m k v o g ∧
      m ≠ k ∧ m ≠ v ∧ k ≠ v ∧ o ≠ m ∧ o ≠ k ∧ o ≠ v ∧
      resolve p (p.length + 1) path g = some (path', opt) ∧ mapOption? opt = true := by
  unfold mapInsert? at h
  split at h
  · rename_i m k v o m1 k1 m2 k2 v2 g o1 hp hb
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, h1, h2, h3, h4, h5, h6⟩, hr⟩ := h
    split at hr
    · rename_i path' opt hres
      exact ⟨_, _, _, _, _, path', opt, hp, hb, h1, h2, h3, h4, h5, h6, hres, hr⟩
    · cases hr
  · cases h

theorem option_call {p : Program} {path path' : String} {g : Name} {fn : Function}
    (hr : resolve p (p.length + 1) path g = some (path', fn)) (ho : mapOption? fn = true) (x : Value) (h : Heap) :
    callFunction 10 p path g [x] h =
      .ok (if x = .undef then (.null, h) else (.ref h.length, h ++ [.record [("value", x)]])) := by
  obtain ⟨v, hp, hb⟩ := mapOption?_spec ho
  by_cases hx : x = .undef
  · subst hx
    simp [callFunction, hr, hp, hb, optionBody, bindParams, execList, execStmt, evalExpr, lookup, List.find?,
      binary, bind, Except.bind, pure, Except.pure]
  · simp [callFunction, hr, hp, hb, optionBody, bindParams, execList, execStmt, evalExpr, evalFields, lookup,
      List.find?, binary, hx, ObjectKind.make, bind, Except.bind, pure, Except.pure]

theorem insert_call {p : Program} {path path' : String} {g : Name} {fn : Function}
    (hr : resolve p (p.length + 1) path g = some (path', fn)) (hi : mapInsert? p path' fn = true)
    {h : Heap} {a : Nat} {en : List (Value × Value)} (ha : h[a]? = some (.map en)) (kv vv : Value) :
    callFunction 20 p path g [.ref a, kv, vv] h =
      .ok (let h' := h.set a (.map (setEntry en kv vv))
           let old := (en.lookup kv).getD .undef
           if old = .undef then (.null, h') else (.ref h'.length, h' ++ [.record [("value", old)]])) := by
  obtain ⟨m, k, v, o, g', path'', opt, hp, hb, h1, h2, h3, h4, h5, h6, hro, ho⟩ := mapInsert?_spec hi
  have hoc := option_call hro ho ((en.lookup kv).getD .undef) (h.set a (.map (setEntry en kv vv)))
  have hoc' : callFunction 14 p path' g' [(en.lookup kv).getD .undef] (h.set a (.map (setEntry en kv vv))) =
      .ok (if (en.lookup kv).getD .undef = .undef then (.null, h.set a (.map (setEntry en kv vv)))
        else (.ref (h.set a (.map (setEntry en kv vv))).length,
          h.set a (.map (setEntry en kv vv)) ++ [.record [("value", (en.lookup kv).getD .undef)]])) := by
    exact callFunction_lift (g := 14) hoc (by split <;> simp) (by omega)
  have hmk : (m == k) = false := by simpa using h1
  have hmv : (m == v) = false := by simpa using h2
  have hkv : (k == v) = false := by simpa using h3
  have hkm : (k == m) = false := by simpa using Ne.symm h1
  have hvm : (v == m) = false := by simpa using Ne.symm h2
  have hvk : (v == k) = false := by simpa using Ne.symm h3
  have hom : (o == m) = false := by simpa using h4
  have hok : (o == k) = false := by simpa using h5
  have hov : (o == v) = false := by simpa using h6
  have hmo : (m == o) = false := by simpa using Ne.symm h4
  have hko : (k == o) = false := by simpa using Ne.symm h5
  have hvo : (v == o) = false := by simpa using Ne.symm h6
  show callFunction (19 + 1) p path g [.ref a, kv, vv] h = _
  rw [callFunction.eq_2]
  simp only [hr]
  simp [hp, hb, insertBody, bindParams, execList, execStmt, execDecl, evalExpr, evalList,
    lookup, List.find?, mapCall, ha, hmk, hmv, hkv, hkm, hvm, hvk, hom, hok, hov, hmo, hko, hvo, Ne.symm h4,
    Ne.symm h5, Ne.symm h6, hoc', bind, Except.bind, pure, Except.pure]

end JsCore.Sym
