import Lean
import Concise.ProjectiveFrameCalibrationDraft
set_option maxHeartbeats 0
namespace ConciseAuditMemo

open Lean

structure Node where
  dependencies : Array Name
  isAxiom : Bool
  kind : String

def direct (env : Environment) (name : Name) : Node :=
  match env.checked.get.find? name with
  | some (.axiomInfo v) => ⟨v.type.getUsedConstants, true, "axiom"⟩
  | some (.defnInfo v) => ⟨v.type.getUsedConstants ++ v.value.getUsedConstants, false, "definition"⟩
  | some (.thmInfo v) => ⟨v.type.getUsedConstants ++ v.value.getUsedConstants, false, "theorem"⟩
  | some (.opaqueInfo v) => ⟨v.type.getUsedConstants ++ v.value.getUsedConstants, false, "opaque"⟩
  | some (.quotInfo _) => ⟨#[], false, "quotient"⟩
  | some (.ctorInfo v) => ⟨v.type.getUsedConstants, false, "constructor"⟩
  | some (.recInfo v) => ⟨v.type.getUsedConstants, false, "recursor"⟩
  | some (.inductInfo v) => ⟨v.type.getUsedConstants ++ v.ctors.toArray, false, "inductive"⟩
  | none => ⟨#[], false, "missing"⟩

structure Graph where
  nodes : NameMap Node := {}
  reverse : NameMap (Array Name) := {}
  names : Array Name := #[]
  axioms : Array Name := #[]
  edgeCount : Nat := 0

def buildGraph (env : Environment) (roots : Array Name) : Graph := Id.run do
  let mut graph : Graph := {}
  let mut pending := roots
  let mut cursor := 0
  while cursor < pending.size do
    let name := pending[cursor]!
    cursor := cursor + 1
    if graph.nodes.contains name then continue
    let node := direct env name
    graph := { graph with
      nodes := graph.nodes.insert name node
      names := graph.names.push name
      axioms := if node.isAxiom then graph.axioms.push name else graph.axioms
      edgeCount := graph.edgeCount + node.dependencies.size }
    for dependency in node.dependencies do
      let parents := (graph.reverse.find? dependency).getD #[]
      graph := { graph with reverse := graph.reverse.insert dependency (parents.push name) }
      pending := pending.push dependency
  return graph

def collectAll (graph : Graph) : NameMap (Array Name) := Id.run do
  let mut results : NameMap (Array Name) := {}
  for axiomName in graph.axioms do
    let mut visited : NameHashSet := {}
    let mut pending := #[axiomName]
    let mut cursor := 0
    while cursor < pending.size do
      let name := pending[cursor]!
      cursor := cursor + 1
      if visited.contains name then continue
      visited := visited.insert name
      let previous := (results.find? name).getD #[]
      results := results.insert name (previous.push axiomName)
      pending := pending ++ (graph.reverse.find? name).getD #[]
  return results

def sorted (results : NameMap (Array Name)) (name : Name) : Array Name :=
  ((results.find? name).getD #[]).qsort Name.lt


def pathTo (g : Graph) (root target : Name) : Array Name := Id.run do
  let mut seen : NameHashSet := {}
  let mut queue : Array (Name × Array Name) := #[(root, #[root])]
  let mut cursor := 0
  while cursor < queue.size do
    let (n,path) := queue[cursor]!
    cursor := cursor + 1
    if n == target then return path
    if seen.contains n then continue
    seen := seen.insert n
    for dep in ((g.nodes.find? n).getD ⟨#[],false,"missing"⟩).dependencies do
      queue := queue.push (dep,path.push dep)
  return #[]
end ConciseAuditMemo

open Lean Elab Command ConciseAuditMemo in
run_cmd do
  let env ← getEnv
  let mut names : Array Name := #[]
  for (name, _) in env.constants.toList do
    let some idx := env.getModuleIdxFor? name | continue
    if env.header.moduleNames[idx]! == `Concise.ProjectiveFrameCalibrationDraft then names := names.push name
  let graph := buildGraph env names
  for n in graph.names do
    if (direct env n).kind == "missing" then throwError "Missing dependency {n}"
  let memo := collectAll graph
  let mut rows : Array Json := #[]
  for n in names do
    let axs := (← collectAxioms n).qsort Name.lt
    unless axs == sorted memo n do throwError "Axiom mismatch {n}"
    for ax in axs do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do throwError "Unexpected axiom {n}:{ax}"
    rows := rows.push (Json.mkObj [("name",toJson n.toString),
      ("axioms",toJson (axs.map Name.toString)),("kind",toJson (direct env n).kind)])
  IO.FS.writeFile "/private/tmp/CH2ProjectiveFrameCalibration/owned-axioms.json" (Json.arr rows).pretty
  let mut routes : Array Json := #[]
  do
    let root := `Concise.ProjectiveFrameCalibrationDraft.normalize_fourth_point
    let required := #[`Concise.ProjectiveFrameCalibrationDraft.calibration_decomposition, `Concise.ProjectiveFrameCalibrationDraft.coefficients_nonzero]
    let forbidden := #[`Concise.ProjectiveArithmetic.add_coordinates, `Concise.ProjectiveArithmetic.add_finite, `Concise.ProjectiveArithmetic.add_readout, `Concise.ProjectiveArithmetic.neg_coordinates, `Concise.ProjectiveArithmetic.neg_finite, `Concise.ProjectiveArithmetic.neg_readout, `Concise.ProjectiveArithmetic.sub_coordinates, `Concise.ProjectiveArithmetic.sub_finite, `Concise.ProjectiveArithmetic.sub_readout, `Concise.ProjectiveArithmetic.mul_coordinates, `Concise.ProjectiveArithmetic.mul_finite, `Concise.ProjectiveArithmetic.mul_readout, `Concise.ProjectiveArithmetic.number_equivalent, `Concise.ProjectiveArithmetic.equivalent_iff_readout, `Concise.ProjectiveArithmetic.power_readout, `Concise.CarriedArithmetic.state_add_model, `Concise.CarriedArithmetic.state_neg_model, `Concise.CarriedArithmetic.state_sub_model, `Concise.CarriedArithmetic.state_mul_model, `Concise.PowerCertificateSemantics.power_of_formula, `Concise.PowerCertificateSemantics.unit_of_formula, `Concise.PowerCertificateSemantics.power_valid_of_formula, `Concise.FrameCompletionExtension.add_auxiliary_independent, `Concise.FrameCompletionExtension.neg_auxiliary_independent, `Concise.FrameCompletionExtension.sub_auxiliary_independent, `Concise.FrameCompletionExtension.mul_auxiliary_independent, `Concise.FrameCompletionExtension.power_auxiliary_independent]
    let prefixes : Array String := #["Concise.IncidenceCoordinates.", "Concise.IncidenceNegSubCoordinates.", "Concise.ProjectiveInterpretation.", "Concise.CarriedInterpretation.", "Concise.IncidenceCertificateCore.", "Concise.PowerCertificateCore."]
    let g := buildGraph env #[root]
    for n in forbidden do
      unless (env.checked.get.find? n).isSome do throwError "Unknown forbidden name {n}"
      if g.names.contains n then throwError "Forbidden dependency {root} -> {n}"
    for n in g.names do
      if prefixes.any (fun p => n.toString.startsWith p) then throwError "Forbidden prefix {root} -> {n}"
    let mut paths0 : Array Json := #[]
    for target in required do
      let path := pathTo g root target
      unless !path.isEmpty do throwError "Missing required route {root} -> {target}"
      paths0 := paths0.push (Json.mkObj [("target",toJson target.toString),("path",toJson (path.map Name.toString))])
    routes := routes.push (Json.mkObj [("root",toJson root.toString),("required",Json.arr paths0),
      ("forbidden_absent",toJson (forbidden.map Name.toString)),("forbidden_prefixes_absent",toJson prefixes),
      ("dependency_count",toJson g.names.size),("axioms",toJson ((sorted memo root).map Name.toString)),("passed",toJson true)])
  do
    let root := `Concise.ProjectiveFrameCalibrationDraft.calibrated_equivalence_exists
    let required := #[`Concise.ProjectiveFrameCalibrationDraft.calibration_decomposition, `Concise.ProjectiveFrameCalibrationDraft.coefficients_nonzero, `Concise.ProjectiveFrameCalibrationDraft.normalize_fourth_point, `Concise.ProjectiveFrameCalibrationDraft.normalization_atoms, `Concise.FrameCompletionExtension.extension, `Concise.FrameCompletionExtension.replace_inverse, `Concise.FrameCompletionExtension.auxiliaryFrame_transport, `Concise.FrameCompletionExtension.extension_fixes_numberLine]
    let forbidden := #[`Concise.ProjectiveArithmetic.add_coordinates, `Concise.ProjectiveArithmetic.add_finite, `Concise.ProjectiveArithmetic.add_readout, `Concise.ProjectiveArithmetic.neg_coordinates, `Concise.ProjectiveArithmetic.neg_finite, `Concise.ProjectiveArithmetic.neg_readout, `Concise.ProjectiveArithmetic.sub_coordinates, `Concise.ProjectiveArithmetic.sub_finite, `Concise.ProjectiveArithmetic.sub_readout, `Concise.ProjectiveArithmetic.mul_coordinates, `Concise.ProjectiveArithmetic.mul_finite, `Concise.ProjectiveArithmetic.mul_readout, `Concise.ProjectiveArithmetic.number_equivalent, `Concise.ProjectiveArithmetic.equivalent_iff_readout, `Concise.ProjectiveArithmetic.power_readout, `Concise.CarriedArithmetic.state_add_model, `Concise.CarriedArithmetic.state_neg_model, `Concise.CarriedArithmetic.state_sub_model, `Concise.CarriedArithmetic.state_mul_model, `Concise.PowerCertificateSemantics.power_of_formula, `Concise.PowerCertificateSemantics.unit_of_formula, `Concise.PowerCertificateSemantics.power_valid_of_formula, `Concise.FrameCompletionExtension.add_auxiliary_independent, `Concise.FrameCompletionExtension.neg_auxiliary_independent, `Concise.FrameCompletionExtension.sub_auxiliary_independent, `Concise.FrameCompletionExtension.mul_auxiliary_independent, `Concise.FrameCompletionExtension.power_auxiliary_independent]
    let prefixes : Array String := #["Concise.IncidenceCoordinates.", "Concise.IncidenceNegSubCoordinates.", "Concise.ProjectiveInterpretation.", "Concise.CarriedInterpretation.", "Concise.IncidenceCertificateCore.", "Concise.PowerCertificateCore."]
    let g := buildGraph env #[root]
    for n in forbidden do
      unless (env.checked.get.find? n).isSome do throwError "Unknown forbidden name {n}"
      if g.names.contains n then throwError "Forbidden dependency {root} -> {n}"
    for n in g.names do
      if prefixes.any (fun p => n.toString.startsWith p) then throwError "Forbidden prefix {root} -> {n}"
    let mut paths1 : Array Json := #[]
    for target in required do
      let path := pathTo g root target
      unless !path.isEmpty do throwError "Missing required route {root} -> {target}"
      paths1 := paths1.push (Json.mkObj [("target",toJson target.toString),("path",toJson (path.map Name.toString))])
    routes := routes.push (Json.mkObj [("root",toJson root.toString),("required",Json.arr paths1),
      ("forbidden_absent",toJson (forbidden.map Name.toString)),("forbidden_prefixes_absent",toJson prefixes),
      ("dependency_count",toJson g.names.size),("axioms",toJson ((sorted memo root).map Name.toString)),("passed",toJson true)])
  do
    let root := `Concise.ProjectiveFrameCalibrationDraft.construction_independent
    let required := #[`Concise.ProjectiveFrameCalibrationDraft.calibration_decomposition, `Concise.ProjectiveFrameCalibrationDraft.coefficients_nonzero, `Concise.ProjectiveFrameCalibrationDraft.normalize_fourth_point, `Concise.ProjectiveFrameCalibrationDraft.normalization_atoms, `Concise.FrameCompletionExtension.extension, `Concise.FrameCompletionExtension.replace_inverse, `Concise.FrameCompletionExtension.auxiliaryFrame_transport, `Concise.FrameCompletionExtension.extension_fixes_numberLine, `Concise.ProjectiveFrameCalibrationDraft.calibrated_equivalence_exists, `Concise.CarriedArithmetic.construction_transport, `Concise.CarriedArithmetic.join_transport, `Concise.CarriedArithmetic.meet_transport, `Concise.ProjectiveArithmetic.join_unique, `Concise.ProjectiveArithmetic.meet_unique]
    let forbidden := #[`Concise.ProjectiveArithmetic.add_coordinates, `Concise.ProjectiveArithmetic.add_finite, `Concise.ProjectiveArithmetic.add_readout, `Concise.ProjectiveArithmetic.neg_coordinates, `Concise.ProjectiveArithmetic.neg_finite, `Concise.ProjectiveArithmetic.neg_readout, `Concise.ProjectiveArithmetic.sub_coordinates, `Concise.ProjectiveArithmetic.sub_finite, `Concise.ProjectiveArithmetic.sub_readout, `Concise.ProjectiveArithmetic.mul_coordinates, `Concise.ProjectiveArithmetic.mul_finite, `Concise.ProjectiveArithmetic.mul_readout, `Concise.ProjectiveArithmetic.number_equivalent, `Concise.ProjectiveArithmetic.equivalent_iff_readout, `Concise.ProjectiveArithmetic.power_readout, `Concise.CarriedArithmetic.state_add_model, `Concise.CarriedArithmetic.state_neg_model, `Concise.CarriedArithmetic.state_sub_model, `Concise.CarriedArithmetic.state_mul_model, `Concise.PowerCertificateSemantics.power_of_formula, `Concise.PowerCertificateSemantics.unit_of_formula, `Concise.PowerCertificateSemantics.power_valid_of_formula, `Concise.FrameCompletionExtension.add_auxiliary_independent, `Concise.FrameCompletionExtension.neg_auxiliary_independent, `Concise.FrameCompletionExtension.sub_auxiliary_independent, `Concise.FrameCompletionExtension.mul_auxiliary_independent, `Concise.FrameCompletionExtension.power_auxiliary_independent]
    let prefixes : Array String := #["Concise.IncidenceCoordinates.", "Concise.IncidenceNegSubCoordinates.", "Concise.ProjectiveInterpretation.", "Concise.CarriedInterpretation.", "Concise.IncidenceCertificateCore.", "Concise.PowerCertificateCore."]
    let g := buildGraph env #[root]
    for n in forbidden do
      unless (env.checked.get.find? n).isSome do throwError "Unknown forbidden name {n}"
      if g.names.contains n then throwError "Forbidden dependency {root} -> {n}"
    for n in g.names do
      if prefixes.any (fun p => n.toString.startsWith p) then throwError "Forbidden prefix {root} -> {n}"
    let mut paths2 : Array Json := #[]
    for target in required do
      let path := pathTo g root target
      unless !path.isEmpty do throwError "Missing required route {root} -> {target}"
      paths2 := paths2.push (Json.mkObj [("target",toJson target.toString),("path",toJson (path.map Name.toString))])
    routes := routes.push (Json.mkObj [("root",toJson root.toString),("required",Json.arr paths2),
      ("forbidden_absent",toJson (forbidden.map Name.toString)),("forbidden_prefixes_absent",toJson prefixes),
      ("dependency_count",toJson g.names.size),("axioms",toJson ((sorted memo root).map Name.toString)),("passed",toJson true)])
  do
    let root := `Concise.ProjectiveFrameCalibrationDraft.add_independent
    let required := #[`Concise.ProjectiveFrameCalibrationDraft.calibration_decomposition, `Concise.ProjectiveFrameCalibrationDraft.coefficients_nonzero, `Concise.ProjectiveFrameCalibrationDraft.normalize_fourth_point, `Concise.ProjectiveFrameCalibrationDraft.normalization_atoms, `Concise.FrameCompletionExtension.extension, `Concise.FrameCompletionExtension.replace_inverse, `Concise.FrameCompletionExtension.auxiliaryFrame_transport, `Concise.FrameCompletionExtension.extension_fixes_numberLine, `Concise.ProjectiveFrameCalibrationDraft.calibrated_equivalence_exists, `Concise.CarriedArithmetic.construction_transport, `Concise.CarriedArithmetic.join_transport, `Concise.CarriedArithmetic.meet_transport, `Concise.ProjectiveArithmetic.join_unique, `Concise.ProjectiveArithmetic.meet_unique, `Concise.ProjectiveFrameCalibrationDraft.construction_independent]
    let forbidden := #[`Concise.ProjectiveArithmetic.add_coordinates, `Concise.ProjectiveArithmetic.add_finite, `Concise.ProjectiveArithmetic.add_readout, `Concise.ProjectiveArithmetic.neg_coordinates, `Concise.ProjectiveArithmetic.neg_finite, `Concise.ProjectiveArithmetic.neg_readout, `Concise.ProjectiveArithmetic.sub_coordinates, `Concise.ProjectiveArithmetic.sub_finite, `Concise.ProjectiveArithmetic.sub_readout, `Concise.ProjectiveArithmetic.mul_coordinates, `Concise.ProjectiveArithmetic.mul_finite, `Concise.ProjectiveArithmetic.mul_readout, `Concise.ProjectiveArithmetic.number_equivalent, `Concise.ProjectiveArithmetic.equivalent_iff_readout, `Concise.ProjectiveArithmetic.power_readout, `Concise.CarriedArithmetic.state_add_model, `Concise.CarriedArithmetic.state_neg_model, `Concise.CarriedArithmetic.state_sub_model, `Concise.CarriedArithmetic.state_mul_model, `Concise.PowerCertificateSemantics.power_of_formula, `Concise.PowerCertificateSemantics.unit_of_formula, `Concise.PowerCertificateSemantics.power_valid_of_formula, `Concise.FrameCompletionExtension.add_auxiliary_independent, `Concise.FrameCompletionExtension.neg_auxiliary_independent, `Concise.FrameCompletionExtension.sub_auxiliary_independent, `Concise.FrameCompletionExtension.mul_auxiliary_independent, `Concise.FrameCompletionExtension.power_auxiliary_independent]
    let prefixes : Array String := #["Concise.IncidenceCoordinates.", "Concise.IncidenceNegSubCoordinates.", "Concise.ProjectiveInterpretation.", "Concise.CarriedInterpretation.", "Concise.IncidenceCertificateCore.", "Concise.PowerCertificateCore."]
    let g := buildGraph env #[root]
    for n in forbidden do
      unless (env.checked.get.find? n).isSome do throwError "Unknown forbidden name {n}"
      if g.names.contains n then throwError "Forbidden dependency {root} -> {n}"
    for n in g.names do
      if prefixes.any (fun p => n.toString.startsWith p) then throwError "Forbidden prefix {root} -> {n}"
    let mut paths3 : Array Json := #[]
    for target in required do
      let path := pathTo g root target
      unless !path.isEmpty do throwError "Missing required route {root} -> {target}"
      paths3 := paths3.push (Json.mkObj [("target",toJson target.toString),("path",toJson (path.map Name.toString))])
    routes := routes.push (Json.mkObj [("root",toJson root.toString),("required",Json.arr paths3),
      ("forbidden_absent",toJson (forbidden.map Name.toString)),("forbidden_prefixes_absent",toJson prefixes),
      ("dependency_count",toJson g.names.size),("axioms",toJson ((sorted memo root).map Name.toString)),("passed",toJson true)])
  do
    let root := `Concise.ProjectiveFrameCalibrationDraft.neg_independent
    let required := #[`Concise.ProjectiveFrameCalibrationDraft.calibration_decomposition, `Concise.ProjectiveFrameCalibrationDraft.coefficients_nonzero, `Concise.ProjectiveFrameCalibrationDraft.normalize_fourth_point, `Concise.ProjectiveFrameCalibrationDraft.normalization_atoms, `Concise.FrameCompletionExtension.extension, `Concise.FrameCompletionExtension.replace_inverse, `Concise.FrameCompletionExtension.auxiliaryFrame_transport, `Concise.FrameCompletionExtension.extension_fixes_numberLine, `Concise.ProjectiveFrameCalibrationDraft.calibrated_equivalence_exists, `Concise.CarriedArithmetic.construction_transport, `Concise.CarriedArithmetic.join_transport, `Concise.CarriedArithmetic.meet_transport, `Concise.ProjectiveArithmetic.join_unique, `Concise.ProjectiveArithmetic.meet_unique, `Concise.ProjectiveFrameCalibrationDraft.construction_independent]
    let forbidden := #[`Concise.ProjectiveArithmetic.add_coordinates, `Concise.ProjectiveArithmetic.add_finite, `Concise.ProjectiveArithmetic.add_readout, `Concise.ProjectiveArithmetic.neg_coordinates, `Concise.ProjectiveArithmetic.neg_finite, `Concise.ProjectiveArithmetic.neg_readout, `Concise.ProjectiveArithmetic.sub_coordinates, `Concise.ProjectiveArithmetic.sub_finite, `Concise.ProjectiveArithmetic.sub_readout, `Concise.ProjectiveArithmetic.mul_coordinates, `Concise.ProjectiveArithmetic.mul_finite, `Concise.ProjectiveArithmetic.mul_readout, `Concise.ProjectiveArithmetic.number_equivalent, `Concise.ProjectiveArithmetic.equivalent_iff_readout, `Concise.ProjectiveArithmetic.power_readout, `Concise.CarriedArithmetic.state_add_model, `Concise.CarriedArithmetic.state_neg_model, `Concise.CarriedArithmetic.state_sub_model, `Concise.CarriedArithmetic.state_mul_model, `Concise.PowerCertificateSemantics.power_of_formula, `Concise.PowerCertificateSemantics.unit_of_formula, `Concise.PowerCertificateSemantics.power_valid_of_formula, `Concise.FrameCompletionExtension.add_auxiliary_independent, `Concise.FrameCompletionExtension.neg_auxiliary_independent, `Concise.FrameCompletionExtension.sub_auxiliary_independent, `Concise.FrameCompletionExtension.mul_auxiliary_independent, `Concise.FrameCompletionExtension.power_auxiliary_independent]
    let prefixes : Array String := #["Concise.IncidenceCoordinates.", "Concise.IncidenceNegSubCoordinates.", "Concise.ProjectiveInterpretation.", "Concise.CarriedInterpretation.", "Concise.IncidenceCertificateCore.", "Concise.PowerCertificateCore."]
    let g := buildGraph env #[root]
    for n in forbidden do
      unless (env.checked.get.find? n).isSome do throwError "Unknown forbidden name {n}"
      if g.names.contains n then throwError "Forbidden dependency {root} -> {n}"
    for n in g.names do
      if prefixes.any (fun p => n.toString.startsWith p) then throwError "Forbidden prefix {root} -> {n}"
    let mut paths4 : Array Json := #[]
    for target in required do
      let path := pathTo g root target
      unless !path.isEmpty do throwError "Missing required route {root} -> {target}"
      paths4 := paths4.push (Json.mkObj [("target",toJson target.toString),("path",toJson (path.map Name.toString))])
    routes := routes.push (Json.mkObj [("root",toJson root.toString),("required",Json.arr paths4),
      ("forbidden_absent",toJson (forbidden.map Name.toString)),("forbidden_prefixes_absent",toJson prefixes),
      ("dependency_count",toJson g.names.size),("axioms",toJson ((sorted memo root).map Name.toString)),("passed",toJson true)])
  do
    let root := `Concise.ProjectiveFrameCalibrationDraft.sub_independent
    let required := #[`Concise.ProjectiveFrameCalibrationDraft.calibration_decomposition, `Concise.ProjectiveFrameCalibrationDraft.coefficients_nonzero, `Concise.ProjectiveFrameCalibrationDraft.normalize_fourth_point, `Concise.ProjectiveFrameCalibrationDraft.normalization_atoms, `Concise.FrameCompletionExtension.extension, `Concise.FrameCompletionExtension.replace_inverse, `Concise.FrameCompletionExtension.auxiliaryFrame_transport, `Concise.FrameCompletionExtension.extension_fixes_numberLine, `Concise.ProjectiveFrameCalibrationDraft.calibrated_equivalence_exists, `Concise.CarriedArithmetic.construction_transport, `Concise.CarriedArithmetic.join_transport, `Concise.CarriedArithmetic.meet_transport, `Concise.ProjectiveArithmetic.join_unique, `Concise.ProjectiveArithmetic.meet_unique, `Concise.ProjectiveFrameCalibrationDraft.construction_independent]
    let forbidden := #[`Concise.ProjectiveArithmetic.add_coordinates, `Concise.ProjectiveArithmetic.add_finite, `Concise.ProjectiveArithmetic.add_readout, `Concise.ProjectiveArithmetic.neg_coordinates, `Concise.ProjectiveArithmetic.neg_finite, `Concise.ProjectiveArithmetic.neg_readout, `Concise.ProjectiveArithmetic.sub_coordinates, `Concise.ProjectiveArithmetic.sub_finite, `Concise.ProjectiveArithmetic.sub_readout, `Concise.ProjectiveArithmetic.mul_coordinates, `Concise.ProjectiveArithmetic.mul_finite, `Concise.ProjectiveArithmetic.mul_readout, `Concise.ProjectiveArithmetic.number_equivalent, `Concise.ProjectiveArithmetic.equivalent_iff_readout, `Concise.ProjectiveArithmetic.power_readout, `Concise.CarriedArithmetic.state_add_model, `Concise.CarriedArithmetic.state_neg_model, `Concise.CarriedArithmetic.state_sub_model, `Concise.CarriedArithmetic.state_mul_model, `Concise.PowerCertificateSemantics.power_of_formula, `Concise.PowerCertificateSemantics.unit_of_formula, `Concise.PowerCertificateSemantics.power_valid_of_formula, `Concise.FrameCompletionExtension.add_auxiliary_independent, `Concise.FrameCompletionExtension.neg_auxiliary_independent, `Concise.FrameCompletionExtension.sub_auxiliary_independent, `Concise.FrameCompletionExtension.mul_auxiliary_independent, `Concise.FrameCompletionExtension.power_auxiliary_independent]
    let prefixes : Array String := #["Concise.IncidenceCoordinates.", "Concise.IncidenceNegSubCoordinates.", "Concise.ProjectiveInterpretation.", "Concise.CarriedInterpretation.", "Concise.IncidenceCertificateCore.", "Concise.PowerCertificateCore."]
    let g := buildGraph env #[root]
    for n in forbidden do
      unless (env.checked.get.find? n).isSome do throwError "Unknown forbidden name {n}"
      if g.names.contains n then throwError "Forbidden dependency {root} -> {n}"
    for n in g.names do
      if prefixes.any (fun p => n.toString.startsWith p) then throwError "Forbidden prefix {root} -> {n}"
    let mut paths5 : Array Json := #[]
    for target in required do
      let path := pathTo g root target
      unless !path.isEmpty do throwError "Missing required route {root} -> {target}"
      paths5 := paths5.push (Json.mkObj [("target",toJson target.toString),("path",toJson (path.map Name.toString))])
    routes := routes.push (Json.mkObj [("root",toJson root.toString),("required",Json.arr paths5),
      ("forbidden_absent",toJson (forbidden.map Name.toString)),("forbidden_prefixes_absent",toJson prefixes),
      ("dependency_count",toJson g.names.size),("axioms",toJson ((sorted memo root).map Name.toString)),("passed",toJson true)])
  do
    let root := `Concise.ProjectiveFrameCalibrationDraft.mul_independent
    let required := #[`Concise.ProjectiveFrameCalibrationDraft.calibration_decomposition, `Concise.ProjectiveFrameCalibrationDraft.coefficients_nonzero, `Concise.ProjectiveFrameCalibrationDraft.normalize_fourth_point, `Concise.ProjectiveFrameCalibrationDraft.normalization_atoms, `Concise.FrameCompletionExtension.extension, `Concise.FrameCompletionExtension.replace_inverse, `Concise.FrameCompletionExtension.auxiliaryFrame_transport, `Concise.FrameCompletionExtension.extension_fixes_numberLine, `Concise.ProjectiveFrameCalibrationDraft.calibrated_equivalence_exists, `Concise.CarriedArithmetic.construction_transport, `Concise.CarriedArithmetic.join_transport, `Concise.CarriedArithmetic.meet_transport, `Concise.ProjectiveArithmetic.join_unique, `Concise.ProjectiveArithmetic.meet_unique, `Concise.ProjectiveFrameCalibrationDraft.construction_independent]
    let forbidden := #[`Concise.ProjectiveArithmetic.add_coordinates, `Concise.ProjectiveArithmetic.add_finite, `Concise.ProjectiveArithmetic.add_readout, `Concise.ProjectiveArithmetic.neg_coordinates, `Concise.ProjectiveArithmetic.neg_finite, `Concise.ProjectiveArithmetic.neg_readout, `Concise.ProjectiveArithmetic.sub_coordinates, `Concise.ProjectiveArithmetic.sub_finite, `Concise.ProjectiveArithmetic.sub_readout, `Concise.ProjectiveArithmetic.mul_coordinates, `Concise.ProjectiveArithmetic.mul_finite, `Concise.ProjectiveArithmetic.mul_readout, `Concise.ProjectiveArithmetic.number_equivalent, `Concise.ProjectiveArithmetic.equivalent_iff_readout, `Concise.ProjectiveArithmetic.power_readout, `Concise.CarriedArithmetic.state_add_model, `Concise.CarriedArithmetic.state_neg_model, `Concise.CarriedArithmetic.state_sub_model, `Concise.CarriedArithmetic.state_mul_model, `Concise.PowerCertificateSemantics.power_of_formula, `Concise.PowerCertificateSemantics.unit_of_formula, `Concise.PowerCertificateSemantics.power_valid_of_formula, `Concise.FrameCompletionExtension.add_auxiliary_independent, `Concise.FrameCompletionExtension.neg_auxiliary_independent, `Concise.FrameCompletionExtension.sub_auxiliary_independent, `Concise.FrameCompletionExtension.mul_auxiliary_independent, `Concise.FrameCompletionExtension.power_auxiliary_independent]
    let prefixes : Array String := #["Concise.IncidenceCoordinates.", "Concise.IncidenceNegSubCoordinates.", "Concise.ProjectiveInterpretation.", "Concise.CarriedInterpretation.", "Concise.IncidenceCertificateCore.", "Concise.PowerCertificateCore."]
    let g := buildGraph env #[root]
    for n in forbidden do
      unless (env.checked.get.find? n).isSome do throwError "Unknown forbidden name {n}"
      if g.names.contains n then throwError "Forbidden dependency {root} -> {n}"
    for n in g.names do
      if prefixes.any (fun p => n.toString.startsWith p) then throwError "Forbidden prefix {root} -> {n}"
    let mut paths6 : Array Json := #[]
    for target in required do
      let path := pathTo g root target
      unless !path.isEmpty do throwError "Missing required route {root} -> {target}"
      paths6 := paths6.push (Json.mkObj [("target",toJson target.toString),("path",toJson (path.map Name.toString))])
    routes := routes.push (Json.mkObj [("root",toJson root.toString),("required",Json.arr paths6),
      ("forbidden_absent",toJson (forbidden.map Name.toString)),("forbidden_prefixes_absent",toJson prefixes),
      ("dependency_count",toJson g.names.size),("axioms",toJson ((sorted memo root).map Name.toString)),("passed",toJson true)])
  do
    let root := `Concise.ProjectiveFrameCalibrationDraft.power_independent
    let required := #[`Concise.ProjectiveFrameCalibrationDraft.calibration_decomposition, `Concise.ProjectiveFrameCalibrationDraft.coefficients_nonzero, `Concise.ProjectiveFrameCalibrationDraft.normalize_fourth_point, `Concise.ProjectiveFrameCalibrationDraft.normalization_atoms, `Concise.FrameCompletionExtension.extension, `Concise.FrameCompletionExtension.replace_inverse, `Concise.FrameCompletionExtension.auxiliaryFrame_transport, `Concise.FrameCompletionExtension.extension_fixes_numberLine, `Concise.ProjectiveFrameCalibrationDraft.calibrated_equivalence_exists, `Concise.CarriedArithmetic.construction_transport, `Concise.CarriedArithmetic.join_transport, `Concise.CarriedArithmetic.meet_transport, `Concise.ProjectiveArithmetic.join_unique, `Concise.ProjectiveArithmetic.meet_unique, `Concise.ProjectiveFrameCalibrationDraft.construction_independent]
    let forbidden := #[`Concise.ProjectiveArithmetic.add_coordinates, `Concise.ProjectiveArithmetic.add_finite, `Concise.ProjectiveArithmetic.add_readout, `Concise.ProjectiveArithmetic.neg_coordinates, `Concise.ProjectiveArithmetic.neg_finite, `Concise.ProjectiveArithmetic.neg_readout, `Concise.ProjectiveArithmetic.sub_coordinates, `Concise.ProjectiveArithmetic.sub_finite, `Concise.ProjectiveArithmetic.sub_readout, `Concise.ProjectiveArithmetic.mul_coordinates, `Concise.ProjectiveArithmetic.mul_finite, `Concise.ProjectiveArithmetic.mul_readout, `Concise.ProjectiveArithmetic.number_equivalent, `Concise.ProjectiveArithmetic.equivalent_iff_readout, `Concise.ProjectiveArithmetic.power_readout, `Concise.CarriedArithmetic.state_add_model, `Concise.CarriedArithmetic.state_neg_model, `Concise.CarriedArithmetic.state_sub_model, `Concise.CarriedArithmetic.state_mul_model, `Concise.PowerCertificateSemantics.power_of_formula, `Concise.PowerCertificateSemantics.unit_of_formula, `Concise.PowerCertificateSemantics.power_valid_of_formula, `Concise.FrameCompletionExtension.add_auxiliary_independent, `Concise.FrameCompletionExtension.neg_auxiliary_independent, `Concise.FrameCompletionExtension.sub_auxiliary_independent, `Concise.FrameCompletionExtension.mul_auxiliary_independent, `Concise.FrameCompletionExtension.power_auxiliary_independent]
    let prefixes : Array String := #["Concise.IncidenceCoordinates.", "Concise.IncidenceNegSubCoordinates.", "Concise.ProjectiveInterpretation.", "Concise.CarriedInterpretation.", "Concise.IncidenceCertificateCore.", "Concise.PowerCertificateCore."]
    let g := buildGraph env #[root]
    for n in forbidden do
      unless (env.checked.get.find? n).isSome do throwError "Unknown forbidden name {n}"
      if g.names.contains n then throwError "Forbidden dependency {root} -> {n}"
    for n in g.names do
      if prefixes.any (fun p => n.toString.startsWith p) then throwError "Forbidden prefix {root} -> {n}"
    let mut paths7 : Array Json := #[]
    for target in required do
      let path := pathTo g root target
      unless !path.isEmpty do throwError "Missing required route {root} -> {target}"
      paths7 := paths7.push (Json.mkObj [("target",toJson target.toString),("path",toJson (path.map Name.toString))])
    routes := routes.push (Json.mkObj [("root",toJson root.toString),("required",Json.arr paths7),
      ("forbidden_absent",toJson (forbidden.map Name.toString)),("forbidden_prefixes_absent",toJson prefixes),
      ("dependency_count",toJson g.names.size),("axioms",toJson ((sorted memo root).map Name.toString)),("passed",toJson true)])
  do
    let root := `Concise.ProjectiveFrameCalibrationDraft.calibrated_iff_of_equivalent
    let required := #[`Concise.ProjectiveArithmetic.incident_equivalent, `Concise.ProjectiveArithmetic.equivalent_cross, `Concise.ProjectiveArithmetic.equivalent_nonzero]
    let forbidden := #[`Concise.ProjectiveArithmetic.add_coordinates, `Concise.ProjectiveArithmetic.add_finite, `Concise.ProjectiveArithmetic.add_readout, `Concise.ProjectiveArithmetic.neg_coordinates, `Concise.ProjectiveArithmetic.neg_finite, `Concise.ProjectiveArithmetic.neg_readout, `Concise.ProjectiveArithmetic.sub_coordinates, `Concise.ProjectiveArithmetic.sub_finite, `Concise.ProjectiveArithmetic.sub_readout, `Concise.ProjectiveArithmetic.mul_coordinates, `Concise.ProjectiveArithmetic.mul_finite, `Concise.ProjectiveArithmetic.mul_readout, `Concise.ProjectiveArithmetic.number_equivalent, `Concise.ProjectiveArithmetic.equivalent_iff_readout, `Concise.ProjectiveArithmetic.power_readout, `Concise.CarriedArithmetic.state_add_model, `Concise.CarriedArithmetic.state_neg_model, `Concise.CarriedArithmetic.state_sub_model, `Concise.CarriedArithmetic.state_mul_model, `Concise.PowerCertificateSemantics.power_of_formula, `Concise.PowerCertificateSemantics.unit_of_formula, `Concise.PowerCertificateSemantics.power_valid_of_formula, `Concise.FrameCompletionExtension.add_auxiliary_independent, `Concise.FrameCompletionExtension.neg_auxiliary_independent, `Concise.FrameCompletionExtension.sub_auxiliary_independent, `Concise.FrameCompletionExtension.mul_auxiliary_independent, `Concise.FrameCompletionExtension.power_auxiliary_independent]
    let prefixes : Array String := #["Concise.IncidenceCoordinates.", "Concise.IncidenceNegSubCoordinates.", "Concise.ProjectiveInterpretation.", "Concise.CarriedInterpretation.", "Concise.IncidenceCertificateCore.", "Concise.PowerCertificateCore."]
    let g := buildGraph env #[root]
    for n in forbidden do
      unless (env.checked.get.find? n).isSome do throwError "Unknown forbidden name {n}"
      if g.names.contains n then throwError "Forbidden dependency {root} -> {n}"
    for n in g.names do
      if prefixes.any (fun p => n.toString.startsWith p) then throwError "Forbidden prefix {root} -> {n}"
    let mut paths8 : Array Json := #[]
    for target in required do
      let path := pathTo g root target
      unless !path.isEmpty do throwError "Missing required route {root} -> {target}"
      paths8 := paths8.push (Json.mkObj [("target",toJson target.toString),("path",toJson (path.map Name.toString))])
    routes := routes.push (Json.mkObj [("root",toJson root.toString),("required",Json.arr paths8),
      ("forbidden_absent",toJson (forbidden.map Name.toString)),("forbidden_prefixes_absent",toJson prefixes),
      ("dependency_count",toJson g.names.size),("axioms",toJson ((sorted memo root).map Name.toString)),("passed",toJson true)])
  IO.FS.writeFile "/private/tmp/CH2ProjectiveFrameCalibration/routes.json" (Json.arr routes).pretty
  logInfo m!"Checked {names.size} owned declarations and {routes.size} routes"
