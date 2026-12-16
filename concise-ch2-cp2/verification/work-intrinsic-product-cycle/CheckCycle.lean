import Lean

/- Read locally generated data without importing the source project.
   Recheck every declaration from an empty trust-zero environment.
   Run only on the hash-verified product files for this Lean version. -/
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
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Cycle.edge_square,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Cycle.root,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Cycle.orthogonal,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Cycle.flip,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Cycle.turn_cube,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Cycle.emitted,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Cycle.output_iff,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Cycle.phase_iff,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Cycle.orientations,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Cycle.central,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Cycle.roots,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Cycle.joint,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Cycle.edge_zero,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Cycle.product_cycle,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Cycle.loop_iff,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Cycle.rotate_pair,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Cycle.reproduces,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Cycle.twice_iff,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Cycle.four_iff,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Cycle.half_moves,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Cycle.scalar_skew,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Cycle.phase_skew,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Cycle.phase_skew_iff,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Cycle.phase_operator_iff,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Cycle.plane_total,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Cycle.plane_onto,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Cycle.plane_square,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Cycle.plane_fourth,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Cycle.plane_pair,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Cycle.plane_skew,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Cycle.plane_add,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Cycle.plane_scale,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Cycle.plane_bridge,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Cycle.plane_move,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Cycle.plane_nonscalar,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Cycle.plane_kernel,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Cycle.plane_operator,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Cycle.exchange_reverse,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Cycle.exchange_total,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Cycle.exchange_coords,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Cycle.exchange_rows,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Cycle.exchange_add,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Cycle.exchange_scale,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Cycle.exchange_pair,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Cycle.exchange_adjoint,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Cycle.exchange_table,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Cycle.reflection,
    `Concise.ClaudeModel.CycleForms.boost_self,
    `Concise.ClaudeModel.CycleForms.compact_skew,
    `Concise.ClaudeModel.CycleForms.compact_self_minus,
    `Concise.ClaudeModel.CycleForms.boost_skew_minus,
    `Concise.ClaudeModel.CycleForms.boost_iff,
    `Concise.ClaudeModel.CycleForms.compact_iff,
    `Concise.ClaudeModel.CycleForms.H_self,
    `Concise.ClaudeModel.CycleForms.H_adjoint_minus,
    `Concise.ClaudeModel.CycleForms.U_adjoint,
    `Concise.ClaudeModel.CycleForms.U_self_minus,
    `Concise.ClaudeModel.CycleForms.H_inverse,
    `Concise.ClaudeModel.CycleForms.U_inverse,
    `Concise.ClaudeModel.CycleForms.H_preserves,
    `Concise.ClaudeModel.CycleForms.U_preserves,
    `Concise.ClaudeModel.CycleForms.H_cubic,
    `Concise.ClaudeModel.CycleForms.U_cubic,
    `Concise.ClaudeModel.CycleForms.H_iff,
    `Concise.ClaudeModel.CycleForms.U_iff,
    `Concise.ClaudeModel.CycleForms.H_example,
    `Concise.ClaudeModel.CycleForms.U_example,
    `Concise.ClaudeModel.CycleForms.projector_idempotent,
    `Concise.ClaudeModel.CycleForms.projector_self,
    `Concise.ClaudeModel.CycleForms.projector_self_minus,
    `Concise.ClaudeModel.CycleForms.boost_square,
    `Concise.ClaudeModel.CycleForms.compact_square,
    `Concise.ClaudeModel.CycleForms.boost_cube,
    `Concise.ClaudeModel.CycleForms.compact_cube,
    `Concise.ClaudeModel.CycleForms.compact_fourth,
    `Concise.ClaudeModel.CycleForms.boost_projection,
    `Concise.ClaudeModel.CycleForms.scalar_of_commute,
    `Concise.ClaudeModel.CycleForms.commute_iff_scalar,
    `Concise.ClaudeModel.CycleForms.compact_chart,
    `Concise.ClaudeModel.CycleForms.hyperbolic_chart,
    `Concise.ClaudeModel.CycleForms.commute,
    `Concise.ClaudeModel.CycleForms.dual_rotation,
    `Concise.ClaudeModel.CycleForms.act_twice,
    `Concise.ClaudeModel.CycleForms.shift,
    `Concise.ClaudeModel.CycleForms.sign,
    `Concise.ClaudeModel.CycleForms.shift_iff,
    `Concise.ClaudeModel.CycleForms.products_iff,
    `Concise.ClaudeModel.CycleForms.one_label,
    `Concise.ClaudeModel.CycleForms.preserve,
    `Concise.ClaudeModel.CycleForms.exact_iff,
    `Concise.ClaudeModel.CycleForms.products,
    `Concise.ClaudeModel.CycleForms.central_operator,
    `Concise.ClaudeModel.CycleForms.central_converse,
    `Concise.ClaudeModel.CycleForms.forced_skew,
    `Concise.ClaudeModel.CycleForms.square_commutant,
    `Concise.ClaudeModel.CycleForms.four_products,
    `Concise.ClaudeModel.CycleForms.same_direction_pair,
    `Concise.FieldModel.chartInv_zero,
    `Concise.FieldModel.chartInv_nonzero,
    `Concise.FieldModel.chart_compact,
    `Concise.FieldModel.chart_denominator,
    `Concise.FieldModel.chart_negative,
    `Concise.FieldModel.chart_partners,
    `Concise.FieldModel.raw_negative_obstruction,
    `Concise.FieldModel.product_test,
    `Concise.FieldModel.product_phase,
    `Concise.FieldModel.product_reports,
    `Concise.FieldModel.product_average,
    `Concise.FieldModel.moved_shift,
    `Concise.FieldModel.average_shift,
    `Concise.FieldModel.normalizing_weight,
    `Concise.FieldModel.unnormalized,
    `Concise.FieldModel.both_tables,
    `Concise.FieldModel.central_test,
    `Concise.FieldModel.Euclid.complex_map,
    `Concise.FieldModel.Euclid.complex_products,
    `Concise.FieldModel.no_real_products,
    `Concise.FieldModel.Euclid.real_products,
    `Concise.FieldModel.recorded_products]
  for name in roots do
    let some (.thmInfo _) := input[name]? | throw (IO.userError s!"Missing extension theorem {name}")
  -- The negative control replaces just the proof of the joint theorem by Prop in memory. An ordinary replay leaves it untouched.
  if negative then
    let key := `Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Cycle.joint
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
      let name := Name.num `CycleChecked.membership idx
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
        name := Name.num `CycleChecked.complex idx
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
        name := Name.num `CycleChecked.everyRealization idx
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
