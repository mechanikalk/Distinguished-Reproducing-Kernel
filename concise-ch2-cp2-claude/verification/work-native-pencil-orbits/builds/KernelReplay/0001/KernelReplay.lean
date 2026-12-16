import NativePencilOrbitDual
import Lean

/-! Construct a new, empty kernel environment for each family of proofs.
Collect the subterms from the source environment, which is discarded as
a source of typing judgments when replay starts. Reject all axiom,
quotient, partial and unsafe declarations. The kernel itself regenerates
the constructors and recursors. The audit compares the requested ones.
-/
set_option maxRecDepth 16000
set_option maxHeartbeats 0
open Lean

private def named (ns : List Name) : Json :=
  toJson ((ns.toArray.qsort Name.lt).map Name.toString)

/- The elaborator normalizes private names from different modules to
the same short name. Submit directly to the type-checking kernel with
the original full names, including all private module components. -/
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

private def verifyFamily (env : Environment) (roots : List Name) (defs : Bool := false) : IO Json := do
  let mut input : Std.HashMap Name ConstantInfo := {}
  let mut inds : List Name := []
  for r in roots do
    match defs, env.checked.get.find? r with
    | false, some (.thmInfo _) => pure ()
    | true, some (.defnInfo _) => pure ()
    | _, _ => throw (IO.userError s!"Unexpected root kind {r}")
    let (_, closure) := ((CollectAxioms.collect r).run env).run {}
    for n in closure.visited.toList do
      if input.contains n then continue
      let some c := env.checked.get.find? n | throw (IO.userError s!"Missing {n}")
      if c.isAxiom || c.isUnsafe || c.isPartial then throw (IO.userError s!"Rejected {n}")
      match c with
      | .quotInfo _ => throw (IO.userError s!"Quotient primitive {n}")
      | .inductInfo _ => inds := n :: inds
      | _ => pure ()
      input := input.insert n c
  for n in inds do
    let i := input[n]!.inductiveVal!
    for m in i.all ++ i.ctors do
      unless input.contains m do throw (IO.userError s!"Incomplete family {n}, missing {m}")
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
    unless c.type == d.type && c.levelParams == d.levelParams &&
        c.value? true == d.value? true do throw (IO.userError s!"Changed constant {n}")
  let mut generated := []
  for (n, c) in checked.constants.toList do
    if !input.contains n then
      match c with
      | .recInfo _ => generated := n :: generated
      | _ => throw (IO.userError s!"Unexpected additional declaration {n}")
  let kind := if defs then "definitions" else "proofs"
  IO.println s!"Replayed {roots.length} {kind} from {input.size} declarations, kernel generated {generated.length} additional recursors"
  return Json.mkObj [("roots", named roots), ("submitted", named input.keys),
    ("inductives", named inds), ("generated_recursors", named generated),
    ("checked_size", toJson checked.constants.toList.length),
    ("initial_size", toJson start.constants.toList.length),
    ("trust_level", toJson checked.header.trustLevel.toNat),
    ("import_count", toJson checked.header.moduleNames.size)]

open Elab Command in
run_cmd do
  let env ← getEnv
  let direct := [
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Spine.plus_medial,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Spine.plus_assoc,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Spine.crossing,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Spine.separate,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Spine.corner,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Spine.aligned_axis,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Spine.vertical,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Spine.high,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Spine.upright,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Spine.change,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Spine.read,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Spine.live,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Spine.silent,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Spine.axis_slide,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Spine.exchange_grid,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Spine.exchange_ray,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Spine.horizontal_section,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Spine.divide_right,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Spine.cancel_right,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Spine.unit_pair,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Spine.unit_form,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Spine.origin_form,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Spine.compact_row,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Spine.compact_zero,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Spine.anchor_from_column,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Spine.compact_anchor,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Spine.parallel_axis,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Spine.parallel_product,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.contact_of_planar,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.TableOrbits.exchange,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.TableOrbits.homogeneous,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.table_orbits,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.table_orbits_of_dual,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.table_orbits_iff,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.TableSpine.spine,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.table_spine_iff,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.raw_spine,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.spine_of_raw,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.switch_data,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.exchange_of_panel,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.center_of_panel,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.spine_of_panel,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.spine_of_planar,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Transport.bridge,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.table_transport,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.along_of_mobile,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.CompactData.spine,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.CompactData.drawing,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.compact_iff,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.paired_iff,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Spine.diagonal,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Spine.slide_check,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Spine.split,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Spine.own_probe,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Spine.not_two,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Spine.double_zero,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Spine.right_dist,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Spine.perpendicular_crossing,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Spine.four,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.four_aligned,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Spine.aligned_probe,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Spine.reciprocal_probe,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Spine.common_silent,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Spine.orthogonal,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Spine.separates,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Spine.cover,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Spine.labels,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Spine.height,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Spine.live_grid,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Spine.projection,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Spine.associate,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Spine.mul_assoc,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Spine.left_dist,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Spine.inverse_undo,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Spine.inverse_undo_right,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Spine.arithmetic,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.parallel_reverse,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.product_axes,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Spine.row_zero,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Spine.times_zero_right,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Spine.times_zero_left,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Spine.unit_left,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Spine.unit_right,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Spine.product,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Spine.product_nonzero,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Spine.parallel_at,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Spine.divide_left,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Spine.two_sided_inverse,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.LocalSpine.upright,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.LocalSpine.image,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.LocalSpine.read,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.LocalSpine.live,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.LocalSpine.unique,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.LocalSpine.scale,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.LocalSpine.to_image,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.LocalSpine.center,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.LocalSpine.spine,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Spine.pencil_orbit,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Spine.local_spine,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.local_iff,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Spine.marks,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Marks.spine,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Drawing.spine,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Drawing.plane,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.drawing_iff,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Spine.contact_mirror,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Spine.contact_plane,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Spine.all_probes,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Spine.compact_plane,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.local_plane,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Spine.bridge_pin,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Spine.move,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Spine.shift,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Spine.first_slide,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Spine.origin_slide,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Spine.slides,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.via_parallel,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.bridge_pencil,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.via_bridge,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.via_slide,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.via_motion,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.parallel_join,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.draw_pair,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Drawing.ratios,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Drawing.decode,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.CompactData.partner,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Paired.symmetries,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Spine.axis_unique,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Spine.axis,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Spine.thin,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Spine.detect,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Spine.symmetric,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Spine.frame,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Spine.sweep,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Spine.moves,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Spine.incidence,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Spine.planar,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.pencil_iff,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Spine.perp,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Spine.on_ray,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Spine.radial_image,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Spine.normalize,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Drawing.readings,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Drawing.recover,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.CompactData.recover,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Paired.replay,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Paired.separate,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Spine.ring,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Spine.slice,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Spine.slice_unique,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Spine.diag_point,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.one_side_iff,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.compact_state,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.closed_iff,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.ClosedDrawing.read,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Spine.predecessor,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Spine.step_iff,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Spine.compact_step,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Spine.parallel_pull,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Spine.no_double_zero]
  let other := [
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.exact_table,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.closed_generation,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Paired.solution,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.ClosedDrawing.solution,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.pencilOrbit_report,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.pencilOrbitBook_justified,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.pencilOrbitBook_iff,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.pencilOrbitBook_original,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.pencilOrbitBook_read,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.runPencilOrbit,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.supported_pencilOrbit,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.pencilOrbit_agreement]
  let base := [
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Step,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Contact,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Marks,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Drawing]
  let preliminary ← verifyFamily env [
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.CenterSlides,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.ExchangeAxes,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Aligned,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Via,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.TracksPencil,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.PencilOrbit] true
  let streams ← verifyFamily env [
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Transport,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.AlongTable,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.CompactData,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Paired] true
  let state ← verifyFamily env [
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Readings,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Recovered,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.OneSide,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.ClosedDrawing] true
  let localLaws ← verifyFamily env [
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Spine.ring,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Spine.inverse_undo,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Spine.inverse_undo_right,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Spine.own_probe,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Spine.projection]
  let definitions ← verifyFamily env base true
  let intrinsic ← verifyFamily env direct
  let full ← verifyFamily env (direct ++ other)
  let report := Json.mkObj [("initial", preliminary), ("signals", streams), ("whole", state),
    ("probe", localLaws), ("definitions", definitions), ("intrinsic", intrinsic), ("all_public", full)]
  IO.FS.writeFile "/Users/socrates/projects/physics/fpl/concise-ch2-cp2/verification/work-native-pencil-orbits/kernel-replay.json" report.pretty
