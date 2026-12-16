import Lean

/- Read locally generated data without importing the source project.
   Recheck every declaration from an empty trust-zero environment.
   Run only on the hash-verified phase selection files for this Lean version. -/
set_option maxRecDepth 16000
set_option maxHeartbeats 0
open Lean

private def checkKernel (input : Std.HashMap Name ConstantInfo) (start : Environment) :
    IO Environment := do
  let mut pending : Array (Name × NameSet × Declaration) := #[]
  for (n, c) in input.toList do
    let mut deps := c.getUsedConstantsAsSet
    let decl : Declaration ← match c with
      | .thmInfo v => pure (.thmDecl v)
      | .defnInfo v => pure (.defnDecl v)
      | .opaqueInfo v => pure (.opaqueDecl v)
      | .inductInfo v => do
        if v.all.head? != some n then continue
        deps := {}
        let mut types := #[]
        for name in v.all do
          let info := input[name]!.inductiveVal!
          let mut ctors := #[]
          for dep in info.type.getUsedConstants do deps := deps.insert dep
          for key in info.ctors do
            let typ := input[key]!.type
            for dep in typ.getUsedConstants do deps := deps.insert dep
            ctors := ctors.push ({ name := key, type := typ } : Constructor)
          types := types.push ({ name, type := info.type, ctors := ctors.toList } : InductiveType)
        for name in v.all do deps := deps.erase name
        pure (.inductDecl v.levelParams v.numParams types.toList false)
      | .ctorInfo _ | .recInfo _ => continue
      | _ => throw (IO.userError s!"Unsupported {n}")
    pending := pending.push (n, deps, decl)
  let mut k := start.toKernelEnv
  while !pending.isEmpty do
    let mut todo := #[]
    for (n, deps, decl) in pending do
      if deps.toList.all (fun m => (k.find? m).isSome) then
        match k.addDeclCore 0 decl none with
        | .ok after => k := after
        | .error ex => throw (IO.userError s!"Kernel rejected {n}: {← ex.toMessageData {} |>.toString}")
      else
        todo := todo.push (n, deps, decl)
    if todo.size == pending.size then
      for (n, deps, decl) in todo do
        if let .inductDecl .. := decl then
          IO.println s!"Blocked {n} on {deps.toList.filter (fun m => (k.find? m).isNone)}"
      throw (IO.userError s!"Unresolved kernel dependencies for {todo[0]!.1} ({todo.size} pending)")
    pending := todo
  return Environment.ofKernelEnv k

private def kindOf : ConstantInfo → String
  | .thmInfo _ => "theorem"
  | .defnInfo _ => "definition"
  | .inductInfo _ => "inductive"
  | .ctorInfo _ => "constructor"
  | .recInfo _ => "recursor"
  | .axiomInfo _ => "axiom"
  | .quotInfo _ => "quotient"
  | .opaqueInfo _ => "opaque"


def main (args : List String) : IO Unit := do
  let negative := args.length == 2 && args[1]? == some "--negative"
  let file :: _ := args | throw (IO.userError "Expected a proof archive")
  unless args.length == 1 || negative do throw (IO.userError "Unexpected argument")
  let (data,_) ← readModuleData file
  unless data.imports.isEmpty && data.entries.isEmpty && data.extraConstNames.isEmpty &&
      data.constNames == data.constants.map ConstantInfo.name do
    throw (IO.userError "Unexpected module content")
  let mut input : Std.HashMap Name ConstantInfo := {}
  let mut proofs := 0
  for c in data.constants do
    if c.isAxiom || c.isUnsafe || c.isPartial || c.name == `sorryAx || input.contains c.name then
      throw (IO.userError s!"Rejected {c.name}")
    if let .quotInfo _ := c then throw (IO.userError "Quotient primitive")
    if let .thmInfo _ := c then proofs := proofs+1
    input := input.insert c.name c
  let roots : Array Name := #[
    `Concise.FieldModel.PhaseGrowth.fraction_raw,
    `Concise.FieldModel.PhaseGrowth.fraction,
    `Concise.FieldModel.PhaseGrowth.limited_add,
    `Concise.FieldModel.PhaseGrowth.limited_mul,
    `Concise.FieldModel.PhaseGrowth.limited_root,
    `Concise.FieldModel.PhaseGrowth.limited_upper,
    `Concise.FieldModel.PhaseGrowth.rational_images,
    `Concise.FieldModel.PhaseGrowth.quadratic_split,
    `Concise.FieldModel.PhaseGrowth.quadratic_images,
    `Concise.FieldModel.PhaseGrowth.request_images,
    `Concise.FieldModel.PhaseGrowth.ground_induction,
    `Concise.FieldModel.PhaseGrowth.limited_fraction,
    `Concise.FieldModel.PhaseGrowth.twist_bound,
    `Concise.FieldModel.PhaseGrowth.ground_bound,
    `Concise.FieldModel.PhaseGrowth.bounded_parameters,
    `Concise.FieldModel.PhaseGrowth.bounded_six,
    `Concise.FieldModel.PhaseGrowth.chart_inverse,
    `Concise.FieldModel.PhaseGrowth.chart_involutive,
    `Concise.FieldModel.PhaseGrowth.chart_read,
    `Concise.FieldModel.PhaseGrowth.fixed_cube,
    `Concise.FieldModel.PhaseGrowth.read_squares,
    `Concise.FieldModel.PhaseGrowth.fixed_read,
    `Concise.FieldModel.PhaseGrowth.read_diag_fixed,
    `Concise.FieldModel.PhaseGrowth.read_diag_positive,
    `Concise.FieldModel.PhaseGrowth.diagonal_read,
    `Concise.FieldModel.PhaseGrowth.fixed_norm_iff_one,
    `Concise.FieldModel.PhaseGrowth.skew_unit,
    `Concise.FieldModel.PhaseGrowth.axial_stable,
    `Concise.FieldModel.PhaseGrowth.swap,
    `Concise.FieldModel.PhaseGrowth.equality_of_gram,
    `Concise.FieldModel.PhaseGrowth.fixed_scale,
    `Concise.FieldModel.PhaseGrowth.norm_witness,
    `Concise.FieldModel.PhaseGrowth.scale_diagonal,
    `Concise.FieldModel.PhaseGrowth.stable_iff,
    `Concise.FieldModel.PhaseGrowth.ray_tables,
    `Concise.FieldModel.PhaseGrowth.ray_transfer,
    `Concise.FieldModel.PhaseGrowth.ray_origin,
    `Concise.FieldModel.PhaseGrowth.stable_scalar,
    `Concise.FieldModel.PhaseGrowth.ray_iff,
    `Concise.FieldModel.PhaseGrowth.full_first,
    `Concise.FieldModel.PhaseGrowth.full_self,
    `Concise.FieldModel.PhaseGrowth.full_adjoint_minus,
    `Concise.FieldModel.PhaseGrowth.full_coeff,
    `Concise.FieldModel.PhaseGrowth.full_radial,
    `Concise.FieldModel.PhaseGrowth.full_inverse,
    `Concise.FieldModel.PhaseGrowth.full_negative,
    `Concise.FieldModel.PhaseGrowth.compact_first,
    `Concise.FieldModel.PhaseGrowth.compact_adjoint,
    `Concise.FieldModel.PhaseGrowth.compact_reverse_direction,
    `Concise.FieldModel.PhaseGrowth.compact_skew_part,
    `Concise.FieldModel.PhaseGrowth.compact_inverse,
    `Concise.FieldModel.PhaseGrowth.compact_right_inverse,
    `Concise.FieldModel.PhaseGrowth.compact_orthogonal,
    `Concise.FieldModel.PhaseGrowth.first_time,
    `Concise.FieldModel.PhaseGrowth.nonpole,
    `Concise.FieldModel.PhaseGrowth.coefficients,
    `Concise.FieldModel.PhaseGrowth.boosts_iff,
    `Concise.FieldModel.PhaseGrowth.paired,
    `Concise.FieldModel.PhaseGrowth.value_fixed,
    `Concise.FieldModel.PhaseGrowth.val_equal,
    `Concise.FieldModel.PhaseGrowth.fixed_inverse,
    `Concise.FieldModel.PhaseGrowth.split_parts,
    `Concise.FieldModel.PhaseGrowth.unique_parts,
    `Concise.FieldModel.PhaseGrowth.coordinates_of_root,
    `Concise.FieldModel.PhaseGrowth.four_of_return,
    `Concise.FieldModel.PhaseGrowth.from_coordinates,
    `Concise.FieldModel.PhaseGrowth.from_four,
    `Concise.FieldModel.PhaseGrowth.complex_iff,
    `Concise.FieldModel.PhaseGrowth.asymmetric_iff,
    `Concise.FieldModel.PhaseGrowth.complexification,
    `Concise.FieldModel.PhaseGrowth.fixed_line,
    `Concise.FieldModel.PhaseGrowth.transport_negative,
    `Concise.FieldModel.PhaseGrowth.reverse_tables,
    `Concise.FieldModel.PhaseGrowth.reverse_negative,
    `Concise.FieldModel.PhaseGrowth.one_table,
    `Concise.FieldModel.PhaseGrowth.diag_iff,
    `Concise.FieldModel.PhaseGrowth.diagonal_value,
    `Concise.FieldModel.PhaseGrowth.lift_iff,
    `Concise.FieldModel.PhaseGrowth.cubic_four,
    `Concise.FieldModel.PhaseGrowth.direct_gram,
    `Concise.FieldModel.PhaseGrowth.direct_scale,
    `Concise.FieldModel.PhaseGrowth.direct_lift,
    `Concise.FieldModel.PhaseGrowth.equal_stabilizers,
    `Concise.FieldModel.PhaseGrowth.table_selection,
    `Concise.FieldModel.PhaseGrowth.boost_selection,
    `Concise.FieldModel.PhaseGrowth.joint_cycle,
    `Concise.FieldModel.PhaseGrowth.constant_column,
    `Concise.FieldModel.PhaseGrowth.constant_row,
    `Concise.FieldModel.PhaseGrowth.symmetric_label,
    `Concise.FieldModel.PhaseGrowth.comparison_read,
    `Concise.FieldModel.PhaseGrowth.symmetric_iff,
    `Concise.FieldModel.PhaseGrowth.unrestricted,
    `Concise.FieldModel.PhaseGrowth.cell_selection,
    `Concise.FieldModel.PhaseGrowth.cell_boosts,
    `Concise.FieldModel.PhaseGrowth.cell_transfer,
    `Concise.FieldModel.PhaseGrowth.real_base,
    `Concise.FieldModel.PhaseGrowth.selected_complex,
    `Concise.FieldModel.PhaseGrowth.twisted_case,
    `Concise.FieldModel.PhaseGrowth.recorded_selection]
  for name in roots do
    let some (.thmInfo _) := input[name]? | throw (IO.userError s!"Missing extension theorem {name}")
  -- The negative control replaces just the proof of the selection theorem by Prop in memory. An ordinary replay leaves it untouched.
  if negative then
    let key := `Concise.FieldModel.PhaseGrowth.cell_selection
    let some (.thmInfo original) := input[key]? | throw (IO.userError "Missing control")
    input := input.insert key (.thmInfo {original with value := mkSort .zero})
  let start ← mkEmptyEnvironment 0
  unless start.constants.toList.isEmpty && start.header.moduleNames.isEmpty &&
      start.header.trustLevel == 0 do throw (IO.userError "Expected empty environment")
  let checked ← checkKernel input start
  unless checked.header.moduleNames.isEmpty && checked.header.trustLevel == 0 do
    throw (IO.userError "Unexpected kernel configuration")
  for (n, c) in input.toList do
    let some d := checked.checked.get.find? n | throw (IO.userError s!"Not replayed {n}")
    match c, d with
    | .ctorInfo a, .ctorInfo b => unless a == b do throw (IO.userError s!"Constructor {n}")
    | .recInfo a, .recInfo b => unless a == b do throw (IO.userError s!"Recursor {n}")
    | .ctorInfo _, _ | .recInfo _, _ => throw (IO.userError s!"Wrong kind {n}")
    | _, _ => pure ()
    unless kindOf c == kindOf d && c.type == d.type && c.levelParams == d.levelParams &&
        c.value? true == d.value? true do throw (IO.userError s!"Changed constant {n}")

  unless checked.constants.toList.length == input.size do
    throw (IO.userError "Unexpected final kernel size")
  IO.println s!"Checked {input.size} declarations including {proofs} proofs with no imports, no axioms and trust level zero"
  -- Rebuild the receipts from the checked archive independently in each pass.
  for early in [false, true] do
    let mut recorded : List Name := []
    let mut universal : List Name := []
    let mut k := checked.toKernelEnv
    let rule := if early then `Concise.FieldModel.early_constructed else `Concise.FieldModel.verify_proof
    let some (.thmInfo rv) := k.find? rule | throw (IO.userError "Missing recording theorem")
    unless rv.levelParams.isEmpty do throw (IO.userError "Polymorphic recording theorem")
    let bit := if early then `Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Range.Early else `Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.VerifiedBit
    let full := if early then `Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Range.record_early else `Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Release.record
    let some (.thmInfo sv) := k.find? full | throw (IO.userError "Bad solution rule")
    unless sv.levelParams.isEmpty do throw (IO.userError "Polymorphic solution rule")
    let mut idx := 0
    for n in input.keys.toArray.qsort Name.lt do
      let some (.thmInfo v) := k.find? n | continue
      let arg := mkConst n (v.levelParams.map Level.param)
      let value := mkApp2 (mkConst rule) v.type arg
      let applied := rv.type.bindingBody!.instantiate1 v.type
      let ty := applied.bindingBody!.instantiate1 arg
      unless ty.isAppOfArity bit 3 && ty.appArg! == v.type &&
          ty.appFn!.appArg!.isConstOf `Concise.FieldModel.constructedTable do
        throw (IO.userError s!"Unexpected membership type for {n}")
      let name := Name.num `GrowthChecked.membership idx
      let decl : Declaration := .thmDecl {name, levelParams := v.levelParams, type := ty, value}
      match k.addDeclCore 0 decl none with
      | .ok after => k := after
      | .error ex => throw (IO.userError s!"Recording rejected for {n}: {← ex.toMessageData {} |>.toString}")
      recorded := n :: recorded
      let model := if early then `Concise.FieldModel.early_complex else `Concise.FieldModel.record_temperature
      let some (.thmInfo mv) := k.find? model | throw (IO.userError "Missing model rule")
      let mt := (mv.type.bindingBody!.instantiate1 v.type).bindingBody!.instantiate1 arg
      unless mt.isAppOfArity bit 3 && mt.appArg! == v.type &&
          mt.appFn!.appArg!.isAppOfArity `Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Probes.Entries 2 &&
          mt.appFn!.appArg!.appArg!.isAppOfArity `Concise.FieldModel.compactPoint 2 do
        throw (IO.userError s!"Incorrect model table for {n}")
      let note : Declaration := .thmDecl {
        name := Name.num `GrowthChecked.complex idx
        levelParams := v.levelParams, type := mt, value := mkApp2 (mkConst model) v.type arg }
      match k.addDeclCore 0 note none with
      | .ok after => k := after
      | .error _ => throw (IO.userError s!"Model recording rejected for {n}")
      -- Instantiate the result for every table passing WholeComparison.
      -- The proof argument is the original theorem, never its fixed-table receipt.
      let sol := (sv.type.bindingBody!.instantiate1 v.type).bindingBody!.instantiate1 arg
      let mut body := sol
      for i in [:3] do
        unless body.isForall do throw (IO.userError s!"Missing solution binder for {n}")
        if i == 2 then
          unless body.bindingDomain!.isAppOfArity `Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.WholeComparison 2 &&
              body.bindingDomain!.appArg! == mkBVar 0 do
            throw (IO.userError "Unexpected universal premise")
        body := body.bindingBody!
      unless body.isAppOfArity bit 3 && body.appArg! == v.type &&
          body.appFn!.appArg! == mkBVar 1 && body.appFn!.appFn!.appArg! == mkBVar 2 do
        throw (IO.userError s!"Incorrect solution attribution for {n}")
      let check : Declaration := .thmDecl {
        name := Name.num `GrowthChecked.everyRealization idx
        levelParams := v.levelParams
        type := sol
        value := mkApp2 (mkConst full) v.type arg }
      match k.addDeclCore 0 check none with
      | .ok after => k := after
      | .error ex => throw (IO.userError s!"Universal recording rejected for {n}: {← ex.toMessageData {} |>.toString}")
      universal := n :: universal
      idx := idx + 1
    unless recorded.length == proofs && roots.all (fun n => recorded.contains n) do
      throw (IO.userError "Missing theorem membership")
    unless universal == recorded do throw (IO.userError "Unequal membership scopes")
    unless k.constants.toList.length == checked.constants.toList.length + 2 * recorded.length + universal.length do
      throw (IO.userError "Unexpected post-recording kernel size")
    let scope := if early then "first-step and all radial fixed-state" else "verified-bit"
    IO.println s!"Verified {recorded.length} {scope} memberships each on the constructed table, on the countable complex model and universally under WholeComparison"
