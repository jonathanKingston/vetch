import AeneasScalarMatcher
/- Prepared admission-unit controls over deliberately constructed Meta expressions.
These are NOT extracted Rust, generated JS or kernel preservation proofs. -/
open Lean Lean.Meta AeneasScalar AeneasScalarMatcher
private def tag (kind : Name) (bits value : Nat) : Expr :=
  mkApp2 (mkConst ``Aeneas.Std.UScalar.mk) (mkConst kind)
    (mkApp2 (mkConst ``BitVec.ofNat) (mkNatLit bits) (mkNatLit value))
private def refuses (action : MetaM Unit) (expected : String) : MetaM Unit := do
  let rejected ← try
    action
    pure false
  catch error =>
    if error.isRuntime || error.isInterrupt then throw error
    match error with
    | .internal .. => throw error
    | _ =>
      unless (← error.toMessageData.toString) == expected do
        throwError "unexpected matcher admission diagnostic: {error.toMessageData}"
      pure true
  unless rejected do throwError "matcher admission unexpectedly accepted malformed control"
private def signedTag (kind : Name) (bits value : Nat) : Expr :=
  mkApp2 (mkConst ``Aeneas.Std.IScalar.mk) (mkConst kind)
    (mkApp2 (mkConst ``BitVec.ofNat) (mkNatLit bits) (mkNatLit value))
run_meta do
  for (bits, expected) in [(0, (0:Int)), (2147483647, 2147483647),
      (2147483648, -2147483648), (4294967295, -1)] do
    let .signedLiteral n _ ← patternLiteral .i32 (signedTag ``Aeneas.Std.IScalarTy.I32 32 bits)
      | throwError "signed pattern lost its type"
    unless n == expected do throwError "signed pattern lost its sign"
  requireSubject .i32 .i32
  refuses (requireSubject .i32 .u32) "scalar matcher subject type mismatch"
  refuses (requireSubject .u32 .i32) "scalar matcher subject type mismatch"
  refuses (discard <| patternLiteral .i32 (signedTag ``Aeneas.Std.IScalarTy.I8 32 255))
    "expected i32 literal pattern"
  refuses (discard <| patternLiteral .i32 (tag ``Aeneas.Std.UScalarTy.U32 32 0))
    "expected i32 literal pattern"
  refuses (discard <| patternLiteral .i32 (signedTag ``Aeneas.Std.IScalarTy.I32 8 0))
    "expected 32-bit pattern"
  refuses (discard <| patternLiteral .i32 (signedTag ``Aeneas.Std.IScalarTy.I32 32 4294967296))
    "i32 pattern out of range"
  for n in [0, 255] do
    let .byteLiteral actual ← patternLiteral .u8 (tag ``Aeneas.Std.UScalarTy.U8 8 n)
      | throwError "byte pattern lost its width"
    unless actual.val == n do throwError "byte pattern lost its value"
  let .literal actual ← patternLiteral .u32 (tag ``Aeneas.Std.UScalarTy.U32 32 4294967295)
    | throwError "existing word pattern changed"
  unless actual.val == 4294967295 do throwError "word pattern changed"
  requireSubject .u8 .u8
  requireSubject .u32 .u32
  requireShape 0 1 0 3 false
  requireShape 0 1 0 3 true
  refuses (requireSubject .u8 .u32) "scalar matcher subject type mismatch"
  refuses (requireSubject .u32 .u8) "scalar matcher subject type mismatch"
  refuses (requireSubject .bool .u8) "scalar matcher subject type mismatch"
  refuses (requireSubject (.record 0) .u8) "scalar matcher subject type mismatch"
  refuses (discard <| patternLiteral .u8 (tag ``Aeneas.Std.UScalarTy.U32 8 255)) "expected u8 literal pattern"
  refuses (discard <| patternLiteral .u8 (tag ``Aeneas.Std.UScalarTy.U8 32 255)) "expected 8-bit pattern"
  refuses (discard <| patternLiteral .u8 (tag ``Aeneas.Std.UScalarTy.U8 8 256)) "u8 pattern out of range"
  refuses (discard <| patternLiteral .u8 (mkNatLit 255)) "expected u8 literal pattern"
  refuses (discard <| patternLiteral .u32 (tag ``Aeneas.Std.UScalarTy.U8 8 255)) "expected u32 literal pattern"
  for (params, discrs, remaining, alternatives) in [(1,1,0,2),(0,2,0,2),(0,1,1,2),(0,1,0,0)] do
    refuses (requireShape params discrs remaining alternatives false) "unsupported scalar matcher shape"
    refuses (requireShape params discrs remaining alternatives true) "unsupported loop matcher shape"
  logInfo "AENEAS FIXED MATCHER ADMISSION UNITS COMPLETE"
