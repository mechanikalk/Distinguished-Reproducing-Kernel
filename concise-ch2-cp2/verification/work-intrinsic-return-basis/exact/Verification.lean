  let targets := ("TARGETLIST".splitOn " ").toArray.map String.toName
  let addedFixes : List (Name × Name) := #[EXTRAFIX].toList
  let localNames := #[`Concise.Front.Lifted.movement,`Concise.Front.Lifted.eqEight,
    `Concise.Front.Lifted.jointProof,`Concise.Front.Lifted.eightAll,`Concise.Front.Lifted.pointAll,`Concise.Front.Lifted.momentAll,
    `Concise.Front.Lifted.metricAll,`Concise.Front.Lifted.chartAll,`Concise.Front.Lifted.signAll,
    `Concise.Front.Lifted.geometricAll]
  let (extra,bindings,details,raw) ← pullRules env checked (targets ++ localNames) addedFixes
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
  let some (.defnInfo bundle) := historical.checked.get.find? `Concise.Front.Lifted.allTargets
    | throwError "Missing conjunction"
  let mut convertedProofs := #[]
  let mut rest := bundle.value.replace fun e =>
    if e.isConstOf `Concise.Front.Lifted.allTargets._proof_1 ||
        e.isConstOf `Concise.Front.tailConclusion._proof_1 ||
        e.isConstOf `Concise.Front.Lifted.tail._proof_1 then
      (historical.checked.get.find? e.constName!).bind (·.value? true)
    else none
  for i in [:targets.size] do
    let n := targets[i]!
    let some (.thmInfo old) := env.checked.get.find? n | throwError "Unknown {n}"
    if i + 1 == targets.size then
      unless rest == old.type do throwError "Last conjunct differs {n}"
    else
      unless rest.isAppOfArity `And 2 do throwError "Wrong conjunction {n}"
      unless rest.getAppArgs[0]! == old.type do
        unless n == `Concise.TrianglePhase.affineTail_lift &&
            Kernel.isDefEqGuarded historical {} rest.getAppArgs[0]! old.type do
          throwError "Different conjunct {n}"
        convertedProofs := convertedProofs.push n.toString
      rest := rest.appArg!
  let mut bridges := #[]
  for n in localNames do
    let m := threadName n
    let some (.thmInfo data) := verified.checked.get.find? m | throwError "Missing bridge {m}"
    let (_,rawRefs) := ((CollectAxioms.collect n).run historical).run {}
    let (_,newRefs) := ((CollectAxioms.collect m).run verified).run {}
    unless rawRefs.axioms.toList == [`Quot.sound] && newRefs.axioms.isEmpty &&
        bindings[n]! == [some (.succ .zero)] do
      throwError "Unexpected bridge dependence {n} {rawRefs.axioms.toList}"
    let bad := Declaration.thmDecl {data with name := `BadJoint ++ n, value := mkSort .zero}
    match verified.toKernelEnv.addDeclCore 0 bad none with
    | .ok _ => throwError "Corrupt bridge accepted"
    | .error _ => pure ()
    let ty ← liftTermElabM do return (← Meta.ppExpr data.type).pretty 110
    bridges := bridges.push (toJson #[n.toString,m.toString,ty])
  let checked := verified
  input := extra.toList.foldl (fun mp (n,c) => mp.insert n c) input
  roundTrip env bindings raw extra
