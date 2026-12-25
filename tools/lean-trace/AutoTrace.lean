import Lean

open Lean Elab

structure TacticFrame where
  ctx : ContextInfo
  info : TacticInfo
  start : String.Pos.Raw
  stop : String.Pos.Raw

private def collectFrame (ctx : ContextInfo) (info : Info) (acc : Array TacticFrame) :
    Array TacticFrame :=
  match info with
  | .ofTacticInfo ti =>
    match ti.stx.getHeadInfo, ti.stx.getPos?, ti.stx.getTailPos? with
    | .original .., some start, some stop =>
      let kind := ti.stx.getKind
      if start < stop && (match ti.stx with | .node .. => true | _ => false) &&
          !([ `Lean.Parser.Term.byTactic, `Lean.Parser.Tactic.tacticSeq,
            `Lean.Parser.Tactic.tacticSeq1Indented, `Lean.Parser.Tactic.tacticSeqBracketed,
            `Lean.Parser.Tactic.traceState ] : List Name).contains kind then
        acc.push ⟨ctx, ti, start, stop⟩
      else acc
    | _, _, _ => acc
  | _ => acc

private def emit (ctx : ContextInfo) (frame : TacticFrame) (goals : List MVarId) (phase : String) :
    IO String := do
  let state := (← ctx.ppGoals goals).pretty.trimAscii.toString
  if state.length > 12000 then
    throw (IO.userError "A proof state exceeds the viewer limit.")
  let pos := ctx.fileMap.toPosition frame.start
  return (Json.mkObj [
    ("severity", toJson "information"),
    ("kind", toJson "trace"),
    ("data", toJson state),
    ("pos", Json.mkObj [("line", toJson pos.line)]),
    ("vetch", Json.mkObj [
      ("version", toJson (1 : Nat)), ("phase", toJson phase), ("column", toJson (pos.column + 1)),
      ("tactic", toJson (frame.info.stx.getKind.toString.splitOn "." |>.getLastD "tactic"))
    ])
  ]).compress

unsafe def main (args : List String) : IO UInt32 := do
  let [source, dest, sysroot] := args | throw (IO.userError "Expected source and output path.")
  initSearchPath sysroot
  enableInitializersExecution
  let input ← IO.FS.readFile source
  if input.utf8ByteSize > 262144 then throw (IO.userError "Source exceeds 256 KiB.")
  let inputCtx := Parser.mkInputContext input source
  let opts := Lean.Elab.async.set {} false
  let setup stx := pure <| .ok {
    imports := stx.imports
    isModule := stx.isModule
    mainModuleName := `VetchTraceInput
    opts
  }
  let snap ← Language.Lean.process setup none { inputCtx with }
  let hasErrors ← (Language.toSnapshotTree snap).runAndReport opts false {}
  if hasErrors then return 1
  let some trees := Language.Lean.foldCmdSnaps? snap (#[] : Array InfoTree) (fun acc cmd =>
    match cmd.elabSnap.infoTreeSnap.get.infoTree? with
    | some tree => acc.push tree
    | none => acc)
    | throw (IO.userError "Lean did not finish elaborating this file.")
  let frames := trees.foldl (fun acc tree => tree.foldInfo collectFrame acc) #[]
  if frames.isEmpty then throw (IO.userError "No source tactics have recorded goals.")
  if frames.size > 100 then throw (IO.userError "Use a file with at most 100 recorded tactics.")
  let mut rows : Array String := #[]
  for frame in frames do
    let before := { frame.ctx with mctx := frame.info.mctxBefore }
    let after := { frame.ctx with mctx := frame.info.mctxAfter }
    rows := rows.push (← emit before frame frame.info.goalsBefore "before")
    rows := rows.push (← emit after frame frame.info.goalsAfter "after")
  let output := String.intercalate "\n" rows.toList ++ "\n"
  if output.utf8ByteSize > 262144 then throw (IO.userError "Capture exceeds 256 KiB.")
  IO.FS.writeFile dest output
  return 0
