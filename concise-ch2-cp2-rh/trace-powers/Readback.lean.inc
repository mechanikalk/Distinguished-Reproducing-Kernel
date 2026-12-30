/- Only the audit driver imports this bridge. Its proof is checked again
   against the empty-kernel replay before reading a single statement. -/
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint in
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH in
theorem recoverRecorded (Z : Prop) (book :
    ∀ (Y : Type) (R : Y → Y → Prop) (i : Y) (A B : Y → Y → Y → Prop),
      rax_solution R i A B → hs_member A B Z) : Z :=
  powers_model.elim fun X hX => hX.elim fun Q hQ => hQ.elim fun e he =>
    he.elim fun K hK => hK.elim fun L data => hs_member_read (book X Q e K L data.2.1)

#print axioms recoverRecorded

/- Specialize every checked record to the closed model and require the
   original, unmodified type including all binders. The new proofs are
   temporary tests. None is fed back into the original dependency graph. -/
private def readRecords (input : Pool) (checked : Environment) :
    Elab.Command.CommandElabM Nat := do
  let reader := `ModularAudit.recoverRecorded
  let some (.thmInfo rule) := (← getEnv).find? reader | throwError "Missing readback theorem"
  let mut k := checked.toKernelEnv
  match k.addDeclCore 0 (.thmDecl rule) none with
  | .ok next => k := next
  | .error ex => throwError s!"Readback rule failed: {← ex.toMessageData {} |>.toString}"
  let mut count := 0
  for n in input.keys.toArray.qsort Name.lt do
    let some (.thmInfo v) := k.find? n | continue
    let recordName := Name.num `ModularAudit.Readback count
    let some (.thmInfo stored) := k.find? recordName | throwError s!"Missing record for {n}"
    let book := mkConst recordName (stored.levelParams.map Level.param)
    let proof := mkApp2 (mkConst reader) v.type book
    let out : TheoremVal := {
      name := Name.num `ModularAudit.Recovered count
      levelParams := v.levelParams, type := v.type, value := proof }
    if n == `Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH.powers_model then
      match k.addDeclCore 0 (.thmDecl {out with type := mkConst `False}) none with
      | .ok _ => throwError "Incorrect readback type accepted"
      | .error _ => IO.println "Changed readback type rejected"
    match k.addDeclCore 0 (.thmDecl out) none with
    | .ok next => k := next
    | .error ex => throwError s!"Readback failed at {n}: {← ex.toMessageData {} |>.toString}"
    count := count + 1
  unless k.constants.toList.length == checked.constants.toList.length + count + 1 do
    throwError "Unexpected readback count"
  IO.println s!"Read back {count} entire theorem statements using powers_model"
  return count
