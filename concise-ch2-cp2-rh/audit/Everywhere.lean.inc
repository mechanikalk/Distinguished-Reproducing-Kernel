  -- Specialize the return equivalence to this exact conjunction. The
  -- application proof is rebuilt by projecting the conjunction alone.
  let general := ns ++ `register_everywhere
  let some (.thmInfo every) := input[general]? | throwError "Missing return equivalence"
  let mut everywhere := every.type
  for term in #[z,family,mkConst a u,translated] do
    unless everywhere.isForall do throwError "Missing inventory binder"
    everywhere := everywhere.bindingBody!.instantiate1 term
  let (carrier,relationLaw) := splitBinders `input everywhere
  unless everywhere.isForall && everywhere.bindingBody!.isForall &&
      everywhere.bindingBody!.bindingBody!.isAppOfArity `Iff 2 &&
      carrier.size == 2 &&
      relationLaw.getAppArgs[0]! == mkApp2 (mkConst `Concise.ContactInput.datum) carrier[0]!.x carrier[1]!.x do
    throwError "Expected precisely a relation and its carrier"
  let allInputs := `ModularAudit.AllInputs
  let fromRoster := `ModularAudit.InputsFromRoster
  let it := mkForall `storedRoster .default z everywhere
  let ep := fromInput (mkApp4 (lookup general) z family source projected)
  let complete := [
    (fromRoster,it,ep),
    (allInputs,everywhere,mkApp (mkConst fromRoster u) (mkConst a u))]
