import Std.Tactic.BVDecide

-- BitVec additions reduce modulo 2^32. The RHS uses the FIPS 180-4 §4.1.2
-- formulas. On the left are the equivalent expressions in portable/lib.rs.
abbrev W := BitVec 32

theorem choose (x y z : W) :
    z ^^^ (x &&& (y ^^^ z)) = ((x &&& y) ^^^ ((~~~x) &&& z)) := by
  bv_decide

theorem majority (x y z : W) :
    (x &&& y) ^^^ ((x ^^^ y) &&& z) =
    ((x &&& y) ^^^ (x &&& z) ^^^ (y &&& z)) := by
  bv_decide

def rot (x : W) (n : Nat) := (x >>> n) ||| (x <<< (32 - n))

theorem sigma0 (x : W) :
    rot x 7 ^^^ rot x 18 ^^^ (x >>> 3) =
    x.rotateRight 7 ^^^ x.rotateRight 18 ^^^ (x >>> 3) := by
  unfold rot
  bv_decide

theorem sigma1 (x : W) :
    rot x 17 ^^^ rot x 19 ^^^ (x >>> 10) =
    x.rotateRight 17 ^^^ x.rotateRight 19 ^^^ (x >>> 10) := by
  unfold rot
  bv_decide

theorem big0 (x : W) :
    rot x 2 ^^^ rot x 13 ^^^ rot x 22 =
    x.rotateRight 2 ^^^ x.rotateRight 13 ^^^ x.rotateRight 22 := by
  unfold rot
  bv_decide

theorem big1 (x : W) :
    rot x 6 ^^^ rot x 11 ^^^ rot x 25 =
    x.rotateRight 6 ^^^ x.rotateRight 11 ^^^ x.rotateRight 25 := by
  unfold rot
  bv_decide

-- A single compression round with arbitrary state, constant and schedule
-- word. This is a hand model of the Rust expressions, not extracted LLBC.
abbrev State := W × W × W × W × W × W × W × W

def step (a b c d e f g h k w : W) : State :=
  let s1 := rot e 6 ^^^ rot e 11 ^^^ rot e 25
  let t1 := h + s1 + (g ^^^ (e &&& (f ^^^ g))) + k + w
  let s0 := rot a 2 ^^^ rot a 13 ^^^ rot a 22
  let t2 := s0 + ((a &&& b) ^^^ ((a ^^^ b) &&& c))
  (t1 + t2, a, b, c, d + t1, e, f, g)

def fipsStep (a b c d e f g h k w : W) : State :=
  let s1 := e.rotateRight 6 ^^^ e.rotateRight 11 ^^^ e.rotateRight 25
  let t1 := h + s1 + ((e &&& f) ^^^ ((~~~e) &&& g)) + k + w
  let s0 := a.rotateRight 2 ^^^ a.rotateRight 13 ^^^ a.rotateRight 22
  let t2 := s0 + ((a &&& b) ^^^ (a &&& c) ^^^ (b &&& c))
  (t1 + t2, a, b, c, d + t1, e, f, g)

theorem step_eq (a b c d e f g h k w : W) :
    step a b c d e f g h k w = fipsStep a b c d e f g h k w := by
  unfold step fipsStep
  simp only [choose, majority, big0, big1]

-- NIST SHA256.pdf, "abc", t = 0.
example : step 0x6a09e667 0xbb67ae85 0x3c6ef372 0xa54ff53a
    0x510e527f 0x9b05688c 0x1f83d9ab 0x5be0cd19 0x428a2f98 0x61626380 =
    (0x5d6aebcd, 0x6a09e667, 0xbb67ae85, 0x3c6ef372,
     0xfa2a4622, 0x510e527f, 0x9b05688c, 0x1f83d9ab) := by rfl

-- A review pin, deliberately separate from the algebraic results above.
-- Raw bytes catch whitespace, invalid UTF-8 and appended data too.
def main (args : List String) : IO Unit := do
  let [dir] := args | throw (IO.userError "expected output directory")
  for name in ["portable.mjs", "scalar.mjs", "direct.mjs", "direct.blocks.mjs", "llbc.mjs"] do
    let expected ← IO.FS.readBinFile ("golden/" ++ name)
    let actual ← IO.FS.readBinFile (dir ++ "/" ++ name)
    unless actual == expected do
      throw (IO.userError s!"emitted bytes changed in {name}")
    IO.println s!"{name}: matched all {actual.size} bytes"
