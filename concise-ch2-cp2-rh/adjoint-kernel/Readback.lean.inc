/- Use the original verified reader once on its own stored theorem
   and once on the stored writer. Subsequent checks use the recovered
   rules. The audit never supplies a theorem to the original pool. -/
private def readRecords (input : Pool) (checked : Environment) :
    Elab.Command.CommandElabM Nat := do
  let reader := `Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH.joined_readback
  let writer := `Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.hs_member_write
  let mut k := checked.toKernelEnv
  let ordered := input.keys.toArray.qsort Name.lt
  let mut idx := 0
  let mut readSlot := none
  let mut writeSlot := none
  for n in ordered do
    let some (.thmInfo _) := k.find? n | continue
    if n == reader then readSlot := some idx
    if n == writer then writeSlot := some idx
    idx := idx + 1
  let some ri := readSlot | throwError "Reader absent from the replay"
  let some wi := writeSlot | throwError "Writer absent from the replay"
  let recoveredReader := `ModularAudit.ReaderFromRecord
  let recoveredWriter := `ModularAudit.WriterFromRecord
  for (n, slot, rebuilt) in [(reader, ri, recoveredReader), (writer, wi, recoveredWriter)] do
    let some (.thmInfo v) := k.find? n | throwError "Missing rule"
    unless v.levelParams.isEmpty do throwError "Unexpected rule universes"
    let entry := mkConst (Name.num `ModularAudit.Readback slot)
    let out : TheoremVal := {
      name := rebuilt, levelParams := [], type := v.type,
      value := mkApp2 (mkConst reader) v.type entry }
    if n == reader then
      let wrong := mkConst (Name.num `ModularAudit.Readback wi)
      let bad := mkApp2 (mkConst reader) v.type wrong
      match k.addDeclCore 0 (.thmDecl { out with value := bad }) none with
      | .ok _ => throwError "Reader and writer were interchangeable"
      | .error _ => IO.println "Interchanged rule records rejected"
    match k.addDeclCore 0 (.thmDecl out) none with
    | .ok next => k := next
    | .error ex => throwError s!"Rule recovery failed at {n}: {← ex.toMessageData {} |>.toString}"
  IO.println "Recorded reader and writer recovered"
  let mut count := 0
  for n in ordered do
    let some (.thmInfo v) := k.find? n | continue
    let recordName := Name.num `ModularAudit.Readback count
    let some (.thmInfo stored) := k.find? recordName | throwError s!"Missing record for {n}"
    let book := mkConst recordName (stored.levelParams.map Level.param)
    let prior := mkApp2 (mkConst recoveredReader) v.type book
    let again := mkApp2 (mkConst recoveredWriter) v.type prior
    let proof := mkApp2 (mkConst recoveredReader) v.type again
    let out : TheoremVal := {
      name := Name.num `ModularAudit.Recovered count
      levelParams := v.levelParams, type := v.type, value := proof }
    if n == `Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH.joined_model then
      match k.addDeclCore 0 (.thmDecl {out with type := mkConst `False}) none with
      | .ok _ => throwError "Incorrect readback type accepted"
      | .error _ => IO.println "Changed readback type rejected"
    match k.addDeclCore 0 (.thmDecl out) none with
    | .ok next => k := next
    | .error ex => throwError s!"Readback failed at {n}: {← ex.toMessageData {} |>.toString}"
    count := count + 1
  unless k.constants.toList.length == checked.constants.toList.length + count + 2 do
    throwError "Unexpected readback count"
  IO.println s!"Read back {count} entire theorem statements using joined_readback"
  return count
