import Lean
/- Source-artifact context for pointer-aware functional export. This is an
   operational join only: hashes/runtime width are not extraction preservation
   and do not prove a kernel hypothesis about System.Platform.numBits. -/
namespace AeneasSourceTarget
open Lean
structure Header where
  version : Nat
  moduleName : String
  targetKey : String
  pointerBytes : Nat
  leanPointerBits : Nat
  llbcSha256 : String
  llbcBytes : Nat
  leanSha256 : String
  leanBytes : Nat
  deriving Repr

def encode (h : Header) : String :=
  "{\"version\":" ++ toString h.version ++ ",\"module_name\":\"" ++ h.moduleName ++
  "\",\"target_key\":\"" ++ h.targetKey ++ "\",\"pointer_bytes\":" ++ toString h.pointerBytes ++
  ",\"lean_pointer_bits\":" ++ toString h.leanPointerBits ++ ",\"llbc_sha256\":\"" ++ h.llbcSha256 ++
  "\",\"llbc_bytes\":" ++ toString h.llbcBytes ++ ",\"lean_sha256\":\"" ++ h.leanSha256 ++
  "\",\"lean_bytes\":" ++ toString h.leanBytes ++ "}"

def term (h : Header) : String :=
  "(⟨" ++ toString h.version ++ "," ++ reprStr h.moduleName ++ "," ++ reprStr h.targetKey ++
  "," ++ toString h.pointerBytes ++ "," ++ toString h.leanPointerBits ++ "," ++ reprStr h.llbcSha256 ++
  "," ++ toString h.llbcBytes ++ "," ++ reprStr h.leanSha256 ++ "," ++ toString h.leanBytes ++
  "⟩ : AeneasSourceTarget.Header)"
private def text (j : Json) (field : String) : Except String String := do (← j.getObjVal? field).getStr?
private def number (j : Json) (field : String) : Except String Nat := do (← j.getObjVal? field).getNat?
private def safeModule (name : String) : Bool :=
  !name.isEmpty && (name.splitOn ".").all (fun part => !part.isEmpty &&
    (part.toList.head! == '_' || part.toList.head!.isAlpha) &&
    part.toList.all (fun c => decide (c.toNat < 128) && (c.isAlphanum || c == '_')))
private def safeKey (name : String) : Bool :=
  !name.isEmpty && name.toList.all (fun c => decide (c.toNat < 128) && (c.isAlphanum || c == '_' || c == '-' || c == '.'))
private def digest (name : String) : Bool :=
  name.toList.length == 64 && name.toList.all (fun c => c.isDigit || decide (97 ≤ c.toNat ∧ c.toNat ≤ 102))
private def decode (j : Json) : Except String Header := do
  let keys := (← j.getObj?).toArray.map Prod.fst
  unless keys.size == 9 && keys.all (fun k => #["version","module_name","target_key","pointer_bytes","lean_pointer_bits","llbc_sha256","llbc_bytes","lean_sha256","lean_bytes"].contains k) do
    throw "source target header fields mismatch"
  return ⟨← number j "version",← text j "module_name",← text j "target_key",← number j "pointer_bytes",
    ← number j "lean_pointer_bits",← text j "llbc_sha256",← number j "llbc_bytes",← text j "lean_sha256",← number j "lean_bytes"⟩
private def checked {α} (result : Except String α) : IO α :=
  match result with | .ok value => pure value | .error error => throw (IO.userError error)

-- The source driver supplies SHA256 values; the Rust frontend recomputes them
-- against exact manifest bytes. No SHA/native oracle is trusted by a theorem.
private def loadWidth (slice32 : Bool) (moduleName headerPath llbcPath leanPath : String) : IO Header := do
  let header ← checked (decode (← checked (Json.parse (← IO.FS.readFile headerPath))))
  unless header.version == 1 && header.moduleName == moduleName && safeModule moduleName &&
      safeKey header.targetKey && digest header.llbcSha256 && digest header.leanSha256 do
    throw (IO.userError "source target header identity/version mismatch")
  if slice32 then
    unless header.pointerBytes == 4 && header.leanPointerBits == 64 && System.Platform.numBits == 64 do
      throw (IO.userError "bounded byte slices require a 32-bit source and 64-bit Lean")
  else unless header.pointerBytes == 8 && header.leanPointerBits == 64 && System.Platform.numBits == 64 do
    throw (IO.userError "source target requires matching 64-bit Rust and Lean widths")
  let llbcBytes ← IO.FS.readBinFile llbcPath
  let leanBytes ← IO.FS.readBinFile leanPath
  unless llbcBytes.size == header.llbcBytes && leanBytes.size == header.leanBytes do
    throw (IO.userError "source target artifact byte count mismatch")
  let llbc ← checked (Json.parse (← IO.FS.readFile llbcPath))
  let (targetKey,pointerBytes) ← checked (do
    unless (← text llbc "charon_version") == "0.1.336" && (← (← llbc.getObjVal? "has_errors").getBool?) == false do
      throw "source target Charon version/errors mismatch"
    let translated ← llbc.getObjVal? "translated"
    unless (← text translated "preset") == "Aeneas" do throw "source target Charon preset mismatch"
    let targets ← (← translated.getObjVal? "target_information").getArr?
    unless targets.size == 1 do throw "source target requires one explicit target"
    let target := targets[0]!
    let key ← text target "key"
    let bytes ← number (← target.getObjVal? "value") "target_pointer_size"
    pure (key,bytes))
  unless targetKey == header.targetKey && pointerBytes == header.pointerBytes do
    throw (IO.userError "source target identity/width mismatch")
  return header

def load (moduleName headerPath llbcPath leanPath : String) : IO Header :=
  loadWidth false moduleName headerPath llbcPath leanPath

-- The slice and fixed-width profiles share only the 32-bit header check.
-- The operational source binding records both widths exactly as observed.
def loadSlice32 (moduleName headerPath llbcPath leanPath : String) : IO Header :=
  loadWidth true moduleName headerPath llbcPath leanPath

def loadDecisions32 (moduleName headerPath llbcPath leanPath : String) : IO Header := do
  let h ← loadWidth true moduleName headerPath llbcPath leanPath
  unless h.targetKey.startsWith "wasm32-" do
    throw (IO.userError "fixed decisions require a wasm32 target")
  return h

end AeneasSourceTarget
