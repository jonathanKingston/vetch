import JsCore

/-! A partial equality test for the grammar of record guards and arithmetic.
    An unsupported node or exhausted depth rejects even identical subtrees.
    A positive answer proves equality of the full trees, including all names. -/
namespace JsCore.RecordSyntax

private def pairs (f : α → α → Bool) : List α → List α → Bool
  | [], [] => true
  | a :: as, b :: bs => f a b && pairs f as bs
  | _, _ => false

private theorem pairs_sound {f : α → α → Bool} (hf : ∀ a b, f a b = true → a = b)
    (as bs : List α) (h : pairs f as bs = true) : as = bs := by
  induction as generalizing bs with
  | nil => cases bs <;> simp_all [pairs]
  | cons a as ih =>
    cases bs with
    | nil => contradiction
    | cons b bs =>
      simp only [pairs, Bool.and_eq_true] at h
      rw [hf a b h.1, ih bs h.2]

private def expr : Nat → Expr → Expr → Bool
  | 0, _, _ => false
  | _+1, .lit x, .lit y => decide (x = y)
  | _+1, .undef, .undef => true
  | _+1, .bool x, .bool y => x == y
  | _+1, .null, .null => true
  | _+1, .var x, .var y => x == y
  | n+1, .object x [(k,a),(l,b)], .object y [(i,c),(j,d)] =>
    decide (x = y) && k == i && l == j && expr n a c && expr n b d
  | n+1, .field a k, .field b l => k == l && expr n a b
  | n+1, .call x as, .call y bs => x == y && pairs (expr n) as bs
  | n+1, .isInteger a, .isInteger b => expr n a b
  | n+1, .isArray a, .isArray b => expr n a b
  | n+1, .hasOwn a k, .hasOwn b l => k == l && expr n a b
  | n+1, .newError c as, .newError d bs => decide (c = d) && pairs (expr n) as bs
  | n+1, .typeOf a, .typeOf b => expr n a b
  | n+1, .not a, .not b => expr n a b
  | n+1, .bin x a b, .bin y c d => decide (x = y) && expr n a c && expr n b d
  | n+1, .and a b, .and c d => expr n a c && expr n b d
  | _+1, _, _ => false

private theorem expr_sound (n : Nat) (a b : Expr) (h : expr n a b = true) : a = b := by
  induction n generalizing a b with
  | zero => contradiction
  | succ n ih =>
    have many := pairs_sound ih
    unfold expr at h
    split at h <;> (try simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h) <;> grind

private def stmt : Nat → Stmt → Stmt → Bool
  | 0, _, _ => false
  | _+1, .decl true [(n, some a)], .decl true [(m, some b)] => n == m && expr 32 a b
  | _+1, .eval a, .eval b => expr 32 a b
  | _+1, .assign (.field a k) .set x, .assign (.field b l) .set y =>
      k == l && expr 32 a b && expr 32 x y
  | n+1, .block a, .block b => pairs (stmt n) a b
  | n+1, .branch e a none, .branch f b none => expr 32 e f && stmt n a b
  | n+1, .branch e a (some c), .branch f b (some d) => expr 32 e f && stmt n a b && stmt n c d
  | _+1, .ret (some a), .ret (some b) => expr 32 a b
  | _+1, .throw a, .throw b => expr 32 a b
  | _+1, _, _ => false

private theorem stmt_sound (n : Nat) (a b : Stmt) (h : stmt n a b = true) : a = b := by
  induction n generalizing a b with
  | zero => contradiction
  | succ n ih =>
    have many := pairs_sound ih
    have leaf := expr_sound 32
    unfold stmt at h
    split at h <;> (try simp only [Bool.and_eq_true, beq_iff_eq] at h) <;> grind

/-- A function defined in this module, with its full ordered body. -/
def resolves (p : Program) (path name : String) (args : List Name) (code : List Stmt) : Bool :=
  match resolve p (p.length + 1) path name with
  | some (file, fn) => file == path && fn.name == name && fn.params == args && pairs (stmt 16) fn.body code
  | none => false

theorem resolved {p : Program} {path name : String} {args : List Name} {code : List Stmt}
    (h : resolves p path name args code = true) :
    resolve p (p.length + 1) path name = some (path, ⟨name, args, code⟩) := by
  unfold resolves at h
  split at h
  · rename_i file fn he
    simp only [Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨⟨⟨rfl, rfl⟩, rfl⟩, hb⟩ := h
    rw [he, ← pairs_sound (stmt_sound 16) _ _ hb]
  · contradiction

end JsCore.RecordSyntax
