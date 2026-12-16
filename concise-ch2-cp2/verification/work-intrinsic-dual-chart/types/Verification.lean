  let targets := ("TARGETLIST".splitOn " ").toArray.map String.toName
  let addedFixes : List (Name × Name) := #[EXTRAFIX].toList
  let (extra,bindings,details,raw) ← pullRules env checked targets addedFixes
  let some (.axiomInfo rule) := env.checked.get.find? `Quot.sound
    | throwError "Expected the historical rule"
  let .ok kernel := checked.toKernelEnv.addDeclCore 0 (.axiomDecl rule) none
    | throwError "Failed to add the comparison rule"
  let some (.axiomInfo ext) := env.checked.get.find? `propext
    | throwError "Expected historical propext"
  let .ok kernel := kernel.addDeclCore 0 (.axiomDecl ext) none
    | throwError "Failed to add historical propext"
  let historical ← checkKernel raw (Environment.ofKernelEnv kernel)
  let verified ← checkKernel extra checked
  let mut reductions := #[]
  for n in targets do
    let m := threadName n
    let some (.thmInfo old) := env.checked.get.find? n | throwError "Missing {n}"
    let some (.thmInfo exactOld) := historical.checked.get.find? n | throwError "Missing exact {n}"
    let some (.thmInfo new) := verified.checked.get.find? m | throwError "Missing conditional {m}"
    let (_,q) := ((CollectAxioms.collect n).run historical).run {}
    let (_,a) := ((CollectAxioms.collect m).run verified).run {}
    let refs := q.axioms.toList.mergeSort Name.lt
    unless !refs.isEmpty && refs.all (fun k => k == `Quot.sound || k == `propext) && a.axioms.isEmpty &&
        old.type == exactOld.type && old.levelParams == exactOld.levelParams &&
        old.levelParams == new.levelParams && (verified.checked.get.find? n).isNone do
      throwError "Scope mismatch {n}"
    let bad := Declaration.thmDecl {new with name := `Bad ++ n, value := mkSort .zero}
    match verified.toKernelEnv.addDeclCore 0 bad none with
    | .ok _ => throwError "Corrupt proof passed"
    | .error _ => pure ()
    let ty ← liftTermElabM do return (← Meta.ppExpr old.type).pretty 110
    reductions := reductions.push (toJson (#[n.toString,m.toString,ty] ++ (refs.map toString).toArray))
  let checked := verified
  input := extra.toList.foldl (fun mp (n,c) => mp.insert n c) input
  roundTrip env bindings raw extra
