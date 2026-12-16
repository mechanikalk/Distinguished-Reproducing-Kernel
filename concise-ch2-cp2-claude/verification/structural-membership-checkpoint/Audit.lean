import Lean
import Concise.SolutionMembership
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
    if env.header.moduleNames[idx]! == `Concise.SolutionMembership then names := names.push name
  unless names.size == 18 do throwError "Unexpected module ownership {names.size}"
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
    rows := rows.push (Json.mkObj [("name",toJson n.toString),("module",toJson "Concise.SolutionMembership"),
      ("axioms",toJson (axs.map Name.toString)),("kind",toJson (direct env n).kind)])
  unless (← collectAxioms `Concise.ConstructiveCertifiedSoundness.encoded_sound).isEmpty do
    throwError "Designated-formula soundness unexpectedly has axioms"
  IO.FS.writeFile "/private/tmp/CH2StructuralMembershipIntegration/owned-axioms.json" (Json.arr rows).pretty
  let mut routes : Array Json := #[]
  do
    let root := `Concise.SolutionMembership.storedHolds_constructive_packet
    let required := #[`Concise.ConstructiveStoredFormula.storedHolds, `Drk.Logicality.NativeArithmetic.traceCertificatePacket, `Drk.Logicality.NativeArithmetic.formulaPacketView, `Drk.Logicality.NativeArithmetic.nativeFormula_prepare, `Concise.ConstructiveRoundtrip.decodeNFormula_encode, `Concise.ConstructiveCertifiedSoundness.encoded_sound]
    let forbidden := #[`Concise.SolutionMembership.proofMember_legacy_iff, `Concise.SolutionMembership.proofMember_checked, `Concise.SolutionMembership.proofMember_iff, `Concise.ConstructiveStoredFormula.storedHolds_iff, `Concise.ConstructiveStoredFormula.reproductiveHolds_iff, `Concise.ConstructiveCertifiedSoundness.legacy_checked_sound, `Concise.ConstructiveCodecs.checkTraceProofCode_eq, `Concise.ConstructiveTraceChecker.infer_eq, `Concise.ConstructiveTraceChecker.check_eq, `Drk.Logicality.NativeArithmetic.reproductiveStoredFormulaHolds_checked_packet_iff, `Drk.Logicality.NativeArithmetic.traceCertificatePacket_checked, `Drk.Logicality.NativeArithmetic.traceSupported_complete, `Drk.Logicality.NativeArithmetic.traceSupported_derivation]
    let body := #[`Concise.ConstructiveRoundtrip.decodeNFormula_encode, `Concise.ConstructiveCertifiedSoundness.encoded_sound]
    let g := buildGraph env #[root]
    let some info := env.checked.get.find? root | throwError "Missing root {root}"
    let bodyRefs := match info with
      | .thmInfo v => v.value.getUsedConstants
      | .defnInfo v => v.value.getUsedConstants
      | _ => #[]
    for n in body do
      unless bodyRefs.contains n do throwError "Missing direct body {root} -> {n}"
    for n in forbidden do
      unless (env.checked.get.find? n).isSome do throwError "Unknown forbidden name {n}"
      if g.names.contains n then throwError "Forbidden dependency {root} -> {n}"
    let prefixes : Array String := #["Drk.Logicality.NativeArithmetic.decode", "Drk.Logicality.NativeArithmetic.infer", "Drk.Logicality.NativeArithmetic.checkTrace", "Drk.Logicality.NativeArithmetic.checkNProof", "Drk.Logicality.NativeArithmetic.checkAProof"]
    for n in g.names do
      if prefixes.any (fun p => n.toString.startsWith p) then throwError "Forbidden legacy prefix {root} -> {n}"
    let mut paths : Array Json := #[]
    for target in required do
      let path := pathTo g root target
      unless !path.isEmpty do throwError "Missing required route {root} -> {target}"
      paths := paths.push (Json.mkObj [("target",toJson target.toString),("path",toJson (path.map Name.toString))])
    routes := routes.push (Json.mkObj [("root",toJson root.toString),("required",Json.arr paths),
      ("forbidden_absent",toJson (forbidden.map Name.toString)),("direct_body",toJson (body.map Name.toString)),
      ("dependency_count",toJson g.names.size),("passed",toJson true)])
  do
    let root := `Concise.SolutionMembership.reproductiveHolds_constructive_packet_iff
    let required := #[`Concise.SolutionMembership.storedHolds_constructive_packet, `Concise.ConstructiveStoredFormula.reproductiveHolds, `Drk.Logicality.NativeArithmetic.traceCertificatePacket_admissible_iff]
    let forbidden := #[`Concise.SolutionMembership.proofMember_legacy_iff, `Concise.SolutionMembership.proofMember_checked, `Concise.SolutionMembership.proofMember_iff, `Concise.ConstructiveStoredFormula.storedHolds_iff, `Concise.ConstructiveStoredFormula.reproductiveHolds_iff, `Concise.ConstructiveCertifiedSoundness.legacy_checked_sound, `Concise.ConstructiveCodecs.checkTraceProofCode_eq, `Concise.ConstructiveTraceChecker.infer_eq, `Concise.ConstructiveTraceChecker.check_eq, `Drk.Logicality.NativeArithmetic.reproductiveStoredFormulaHolds_checked_packet_iff, `Drk.Logicality.NativeArithmetic.traceCertificatePacket_checked, `Drk.Logicality.NativeArithmetic.traceSupported_complete, `Drk.Logicality.NativeArithmetic.traceSupported_derivation]
    let body := #[]
    let g := buildGraph env #[root]
    let some info := env.checked.get.find? root | throwError "Missing root {root}"
    let bodyRefs := match info with
      | .thmInfo v => v.value.getUsedConstants
      | .defnInfo v => v.value.getUsedConstants
      | _ => #[]
    for n in body do
      unless bodyRefs.contains n do throwError "Missing direct body {root} -> {n}"
    for n in forbidden do
      unless (env.checked.get.find? n).isSome do throwError "Unknown forbidden name {n}"
      if g.names.contains n then throwError "Forbidden dependency {root} -> {n}"
    let prefixes : Array String := #["Drk.Logicality.NativeArithmetic.decode", "Drk.Logicality.NativeArithmetic.infer", "Drk.Logicality.NativeArithmetic.checkTrace", "Drk.Logicality.NativeArithmetic.checkNProof", "Drk.Logicality.NativeArithmetic.checkAProof"]
    for n in g.names do
      if prefixes.any (fun p => n.toString.startsWith p) then throwError "Forbidden legacy prefix {root} -> {n}"
    let mut paths : Array Json := #[]
    for target in required do
      let path := pathTo g root target
      unless !path.isEmpty do throwError "Missing required route {root} -> {target}"
      paths := paths.push (Json.mkObj [("target",toJson target.toString),("path",toJson (path.map Name.toString))])
    routes := routes.push (Json.mkObj [("root",toJson root.toString),("required",Json.arr paths),
      ("forbidden_absent",toJson (forbidden.map Name.toString)),("direct_body",toJson (body.map Name.toString)),
      ("dependency_count",toJson g.names.size),("passed",toJson true)])
  do
    let root := `Concise.SolutionMembership.proofMember_constructive_iff
    let required := #[`Concise.SolutionMembership.ProofMember, `Concise.SolutionMembership.reproductiveHolds_constructive_packet_iff, `Concise.ConstructiveCertifiedSoundness.encoded_sound]
    let forbidden := #[`Concise.SolutionMembership.proofMember_legacy_iff, `Concise.SolutionMembership.proofMember_checked, `Concise.SolutionMembership.proofMember_iff, `Concise.ConstructiveStoredFormula.storedHolds_iff, `Concise.ConstructiveStoredFormula.reproductiveHolds_iff, `Concise.ConstructiveCertifiedSoundness.legacy_checked_sound, `Concise.ConstructiveCodecs.checkTraceProofCode_eq, `Concise.ConstructiveTraceChecker.infer_eq, `Concise.ConstructiveTraceChecker.check_eq, `Drk.Logicality.NativeArithmetic.reproductiveStoredFormulaHolds_checked_packet_iff, `Drk.Logicality.NativeArithmetic.traceCertificatePacket_checked, `Drk.Logicality.NativeArithmetic.traceSupported_complete, `Drk.Logicality.NativeArithmetic.traceSupported_derivation]
    let body := #[]
    let g := buildGraph env #[root]
    let some info := env.checked.get.find? root | throwError "Missing root {root}"
    let bodyRefs := match info with
      | .thmInfo v => v.value.getUsedConstants
      | .defnInfo v => v.value.getUsedConstants
      | _ => #[]
    for n in body do
      unless bodyRefs.contains n do throwError "Missing direct body {root} -> {n}"
    for n in forbidden do
      unless (env.checked.get.find? n).isSome do throwError "Unknown forbidden name {n}"
      if g.names.contains n then throwError "Forbidden dependency {root} -> {n}"
    let prefixes : Array String := #["Drk.Logicality.NativeArithmetic.decode", "Drk.Logicality.NativeArithmetic.infer", "Drk.Logicality.NativeArithmetic.checkTrace", "Drk.Logicality.NativeArithmetic.checkNProof", "Drk.Logicality.NativeArithmetic.checkAProof"]
    for n in g.names do
      if prefixes.any (fun p => n.toString.startsWith p) then throwError "Forbidden legacy prefix {root} -> {n}"
    let mut paths : Array Json := #[]
    for target in required do
      let path := pathTo g root target
      unless !path.isEmpty do throwError "Missing required route {root} -> {target}"
      paths := paths.push (Json.mkObj [("target",toJson target.toString),("path",toJson (path.map Name.toString))])
    routes := routes.push (Json.mkObj [("root",toJson root.toString),("required",Json.arr paths),
      ("forbidden_absent",toJson (forbidden.map Name.toString)),("direct_body",toJson (body.map Name.toString)),
      ("dependency_count",toJson g.names.size),("passed",toJson true)])
  do
    let root := `Concise.SolutionMembership.proofMember_sound
    let required := #[`Concise.ConstructiveCertifiedSoundness.encoded_sound, `Concise.ConstructiveSoundness.raw_sound]
    let forbidden := #[`Concise.SolutionMembership.proofMember_legacy_iff, `Concise.SolutionMembership.proofMember_checked, `Concise.SolutionMembership.proofMember_iff, `Concise.ConstructiveStoredFormula.storedHolds_iff, `Concise.ConstructiveStoredFormula.reproductiveHolds_iff, `Concise.ConstructiveCertifiedSoundness.legacy_checked_sound, `Concise.ConstructiveCodecs.checkTraceProofCode_eq, `Concise.ConstructiveTraceChecker.infer_eq, `Concise.ConstructiveTraceChecker.check_eq, `Drk.Logicality.NativeArithmetic.reproductiveStoredFormulaHolds_checked_packet_iff, `Drk.Logicality.NativeArithmetic.traceCertificatePacket_checked, `Drk.Logicality.NativeArithmetic.traceSupported_complete, `Drk.Logicality.NativeArithmetic.traceSupported_derivation]
    let body := #[`Concise.ConstructiveCertifiedSoundness.encoded_sound]
    let g := buildGraph env #[root]
    let some info := env.checked.get.find? root | throwError "Missing root {root}"
    let bodyRefs := match info with
      | .thmInfo v => v.value.getUsedConstants
      | .defnInfo v => v.value.getUsedConstants
      | _ => #[]
    for n in body do
      unless bodyRefs.contains n do throwError "Missing direct body {root} -> {n}"
    for n in forbidden do
      unless (env.checked.get.find? n).isSome do throwError "Unknown forbidden name {n}"
      if g.names.contains n then throwError "Forbidden dependency {root} -> {n}"
    let prefixes : Array String := #["Drk.Logicality.NativeArithmetic.decode", "Drk.Logicality.NativeArithmetic.infer", "Drk.Logicality.NativeArithmetic.checkTrace", "Drk.Logicality.NativeArithmetic.checkNProof", "Drk.Logicality.NativeArithmetic.checkAProof"]
    for n in g.names do
      if prefixes.any (fun p => n.toString.startsWith p) then throwError "Forbidden legacy prefix {root} -> {n}"
    let mut paths : Array Json := #[]
    for target in required do
      let path := pathTo g root target
      unless !path.isEmpty do throwError "Missing required route {root} -> {target}"
      paths := paths.push (Json.mkObj [("target",toJson target.toString),("path",toJson (path.map Name.toString))])
    routes := routes.push (Json.mkObj [("root",toJson root.toString),("required",Json.arr paths),
      ("forbidden_absent",toJson (forbidden.map Name.toString)),("direct_body",toJson (body.map Name.toString)),
      ("dependency_count",toJson g.names.size),("passed",toJson true)])
  do
    let root := `Concise.SolutionMembership.supported_source_iff
    let required := #[`Concise.SolutionMembership.proofMember_constructive_iff, `Concise.ConstructiveCompleteness.traceSupported_complete, `Concise.ConstructiveWitness.accepted_encoded_structural]
    let forbidden := #[`Concise.SolutionMembership.proofMember_legacy_iff, `Concise.SolutionMembership.proofMember_checked, `Concise.SolutionMembership.proofMember_iff, `Concise.ConstructiveStoredFormula.storedHolds_iff, `Concise.ConstructiveStoredFormula.reproductiveHolds_iff, `Concise.ConstructiveCertifiedSoundness.legacy_checked_sound, `Concise.ConstructiveCodecs.checkTraceProofCode_eq, `Concise.ConstructiveTraceChecker.infer_eq, `Concise.ConstructiveTraceChecker.check_eq, `Drk.Logicality.NativeArithmetic.reproductiveStoredFormulaHolds_checked_packet_iff, `Drk.Logicality.NativeArithmetic.traceCertificatePacket_checked, `Drk.Logicality.NativeArithmetic.traceSupported_complete, `Drk.Logicality.NativeArithmetic.traceSupported_derivation]
    let body := #[`Concise.SolutionMembership.proofMember_constructive_iff, `Concise.ConstructiveCompleteness.traceSupported_complete, `Concise.ConstructiveWitness.accepted_encoded_structural]
    let g := buildGraph env #[root]
    let some info := env.checked.get.find? root | throwError "Missing root {root}"
    let bodyRefs := match info with
      | .thmInfo v => v.value.getUsedConstants
      | .defnInfo v => v.value.getUsedConstants
      | _ => #[]
    for n in body do
      unless bodyRefs.contains n do throwError "Missing direct body {root} -> {n}"
    for n in forbidden do
      unless (env.checked.get.find? n).isSome do throwError "Unknown forbidden name {n}"
      if g.names.contains n then throwError "Forbidden dependency {root} -> {n}"
    let prefixes : Array String := #["Drk.Logicality.NativeArithmetic.decode", "Drk.Logicality.NativeArithmetic.infer", "Drk.Logicality.NativeArithmetic.checkTrace", "Drk.Logicality.NativeArithmetic.checkNProof", "Drk.Logicality.NativeArithmetic.checkAProof"]
    for n in g.names do
      if prefixes.any (fun p => n.toString.startsWith p) then throwError "Forbidden legacy prefix {root} -> {n}"
    let mut paths : Array Json := #[]
    for target in required do
      let path := pathTo g root target
      unless !path.isEmpty do throwError "Missing required route {root} -> {target}"
      paths := paths.push (Json.mkObj [("target",toJson target.toString),("path",toJson (path.map Name.toString))])
    routes := routes.push (Json.mkObj [("root",toJson root.toString),("required",Json.arr paths),
      ("forbidden_absent",toJson (forbidden.map Name.toString)),("direct_body",toJson (body.map Name.toString)),
      ("dependency_count",toJson g.names.size),("passed",toJson true)])
  do
    let root := `Concise.SolutionMembership.supported_solution_iff
    let required := #[`Concise.SolutionMembership.supported_source_iff, `Concise.SolutionMembership.proofMember_constructive_iff, `Concise.ConstructiveCompleteness.traceSupported_complete]
    let forbidden := #[`Concise.SolutionMembership.proofMember_legacy_iff, `Concise.SolutionMembership.proofMember_checked, `Concise.SolutionMembership.proofMember_iff, `Concise.ConstructiveStoredFormula.storedHolds_iff, `Concise.ConstructiveStoredFormula.reproductiveHolds_iff, `Concise.ConstructiveCertifiedSoundness.legacy_checked_sound, `Concise.ConstructiveCodecs.checkTraceProofCode_eq, `Concise.ConstructiveTraceChecker.infer_eq, `Concise.ConstructiveTraceChecker.check_eq, `Drk.Logicality.NativeArithmetic.reproductiveStoredFormulaHolds_checked_packet_iff, `Drk.Logicality.NativeArithmetic.traceCertificatePacket_checked, `Drk.Logicality.NativeArithmetic.traceSupported_complete, `Drk.Logicality.NativeArithmetic.traceSupported_derivation]
    let body := #[]
    let g := buildGraph env #[root]
    let some info := env.checked.get.find? root | throwError "Missing root {root}"
    let bodyRefs := match info with
      | .thmInfo v => v.value.getUsedConstants
      | .defnInfo v => v.value.getUsedConstants
      | _ => #[]
    for n in body do
      unless bodyRefs.contains n do throwError "Missing direct body {root} -> {n}"
    for n in forbidden do
      unless (env.checked.get.find? n).isSome do throwError "Unknown forbidden name {n}"
      if g.names.contains n then throwError "Forbidden dependency {root} -> {n}"
    let prefixes : Array String := #["Drk.Logicality.NativeArithmetic.decode", "Drk.Logicality.NativeArithmetic.infer", "Drk.Logicality.NativeArithmetic.checkTrace", "Drk.Logicality.NativeArithmetic.checkNProof", "Drk.Logicality.NativeArithmetic.checkAProof"]
    for n in g.names do
      if prefixes.any (fun p => n.toString.startsWith p) then throwError "Forbidden legacy prefix {root} -> {n}"
    let mut paths : Array Json := #[]
    for target in required do
      let path := pathTo g root target
      unless !path.isEmpty do throwError "Missing required route {root} -> {target}"
      paths := paths.push (Json.mkObj [("target",toJson target.toString),("path",toJson (path.map Name.toString))])
    routes := routes.push (Json.mkObj [("root",toJson root.toString),("required",Json.arr paths),
      ("forbidden_absent",toJson (forbidden.map Name.toString)),("direct_body",toJson (body.map Name.toString)),
      ("dependency_count",toJson g.names.size),("passed",toJson true)])
  do
    let root := `Concise.SolutionMembership.proofMember_checked
    let required := #[`Concise.ConstructiveCodecs.checkTraceProofCode_eq]
    let forbidden := #[`Drk.Logicality.NativeArithmetic.inferAProof_sound_number, `Drk.Logicality.NativeArithmetic.inferNProof_sound_number, `Drk.Logicality.NativeArithmetic.inferTraceProof_sound_number, `Drk.Logicality.NativeArithmetic.checkTraceProofCode_sound_number, `Drk.Logicality.NativeArithmetic.reproductiveStoredFormulaHolds_checked_packet_iff, `Drk.Logicality.NativeArithmetic.traceCertificatePacket_checked, `Drk.Logicality.NativeArithmetic.reproductive_traceCertificatePacket_history, `Drk.Logicality.NativeArithmetic.traceCertificatePacket_history, `Drk.Logicality.NativeArithmetic.traceSupported_complete, `Concise.ConstructiveCertifiedSoundness.legacy_checked_sound]
    let body := #[`Concise.ConstructiveCodecs.checkTraceProofCode_eq]
    let g := buildGraph env #[root]
    let some info := env.checked.get.find? root | throwError "Missing root {root}"
    let bodyRefs := match info with
      | .thmInfo v => v.value.getUsedConstants
      | .defnInfo v => v.value.getUsedConstants
      | _ => #[]
    for n in body do
      unless bodyRefs.contains n do throwError "Missing direct body {root} -> {n}"
    for n in forbidden do
      unless (env.checked.get.find? n).isSome do throwError "Unknown forbidden name {n}"
      if g.names.contains n then throwError "Forbidden dependency {root} -> {n}"
    let mut paths : Array Json := #[]
    for target in required do
      let path := pathTo g root target
      unless !path.isEmpty do throwError "Missing required route {root} -> {target}"
      paths := paths.push (Json.mkObj [("target",toJson target.toString),("path",toJson (path.map Name.toString))])
    routes := routes.push (Json.mkObj [("root",toJson root.toString),("required",Json.arr paths),
      ("forbidden_absent",toJson (forbidden.map Name.toString)),("direct_body",toJson (body.map Name.toString)),
      ("dependency_count",toJson g.names.size),("passed",toJson true)])
  do
    let root := `Concise.SolutionMembership.proofMember_reproduces
    let required := #[`Concise.ConstructiveStoredFormula.reproductiveHolds_iff]
    let forbidden := #[`Drk.Logicality.NativeArithmetic.inferAProof_sound_number, `Drk.Logicality.NativeArithmetic.inferNProof_sound_number, `Drk.Logicality.NativeArithmetic.inferTraceProof_sound_number, `Drk.Logicality.NativeArithmetic.checkTraceProofCode_sound_number, `Drk.Logicality.NativeArithmetic.reproductiveStoredFormulaHolds_checked_packet_iff, `Drk.Logicality.NativeArithmetic.traceCertificatePacket_checked, `Drk.Logicality.NativeArithmetic.reproductive_traceCertificatePacket_history, `Drk.Logicality.NativeArithmetic.traceCertificatePacket_history, `Drk.Logicality.NativeArithmetic.traceSupported_complete, `Concise.ConstructiveCertifiedSoundness.legacy_checked_sound]
    let body := #[`Concise.ConstructiveStoredFormula.reproductiveHolds_iff]
    let g := buildGraph env #[root]
    let some info := env.checked.get.find? root | throwError "Missing root {root}"
    let bodyRefs := match info with
      | .thmInfo v => v.value.getUsedConstants
      | .defnInfo v => v.value.getUsedConstants
      | _ => #[]
    for n in body do
      unless bodyRefs.contains n do throwError "Missing direct body {root} -> {n}"
    for n in forbidden do
      unless (env.checked.get.find? n).isSome do throwError "Unknown forbidden name {n}"
      if g.names.contains n then throwError "Forbidden dependency {root} -> {n}"
    let mut paths : Array Json := #[]
    for target in required do
      let path := pathTo g root target
      unless !path.isEmpty do throwError "Missing required route {root} -> {target}"
      paths := paths.push (Json.mkObj [("target",toJson target.toString),("path",toJson (path.map Name.toString))])
    routes := routes.push (Json.mkObj [("root",toJson root.toString),("required",Json.arr paths),
      ("forbidden_absent",toJson (forbidden.map Name.toString)),("direct_body",toJson (body.map Name.toString)),
      ("dependency_count",toJson g.names.size),("passed",toJson true)])
  do
    let root := `Concise.SolutionMembership.proofMember_iff
    let required := #[`Concise.SolutionMembership.proofMember_constructive_iff, `Concise.ConstructiveCodecs.checkTraceProofCode_eq]
    let forbidden := #[`Drk.Logicality.NativeArithmetic.inferAProof_sound_number, `Drk.Logicality.NativeArithmetic.inferNProof_sound_number, `Drk.Logicality.NativeArithmetic.inferTraceProof_sound_number, `Drk.Logicality.NativeArithmetic.checkTraceProofCode_sound_number, `Drk.Logicality.NativeArithmetic.reproductiveStoredFormulaHolds_checked_packet_iff, `Drk.Logicality.NativeArithmetic.traceCertificatePacket_checked, `Drk.Logicality.NativeArithmetic.reproductive_traceCertificatePacket_history, `Drk.Logicality.NativeArithmetic.traceCertificatePacket_history, `Drk.Logicality.NativeArithmetic.traceSupported_complete, `Concise.ConstructiveCertifiedSoundness.legacy_checked_sound]
    let body := #[`Concise.SolutionMembership.proofMember_constructive_iff, `Concise.ConstructiveCodecs.checkTraceProofCode_eq]
    let g := buildGraph env #[root]
    let some info := env.checked.get.find? root | throwError "Missing root {root}"
    let bodyRefs := match info with
      | .thmInfo v => v.value.getUsedConstants
      | .defnInfo v => v.value.getUsedConstants
      | _ => #[]
    for n in body do
      unless bodyRefs.contains n do throwError "Missing direct body {root} -> {n}"
    for n in forbidden do
      unless (env.checked.get.find? n).isSome do throwError "Unknown forbidden name {n}"
      if g.names.contains n then throwError "Forbidden dependency {root} -> {n}"
    let mut paths : Array Json := #[]
    for target in required do
      let path := pathTo g root target
      unless !path.isEmpty do throwError "Missing required route {root} -> {target}"
      paths := paths.push (Json.mkObj [("target",toJson target.toString),("path",toJson (path.map Name.toString))])
    routes := routes.push (Json.mkObj [("root",toJson root.toString),("required",Json.arr paths),
      ("forbidden_absent",toJson (forbidden.map Name.toString)),("direct_body",toJson (body.map Name.toString)),
      ("dependency_count",toJson g.names.size),("passed",toJson true)])
  do
    let root := `Concise.SolutionMembership.proofMember_history
    let required := #[`Concise.SolutionMembership.proofMember_constructive_iff, `Concise.SolutionMembership.proofMember_reproduces, `Drk.Logicality.NativeArithmetic.orbit_formulaPacket, `Drk.Logicality.NativeArithmetic.reproductiveStoredFormulaHolds_orbit_iff, `Drk.Logicality.NativeArithmetic.traceCertificatePacket_admissible_iff]
    let forbidden := #[`Drk.Logicality.NativeArithmetic.inferAProof_sound_number, `Drk.Logicality.NativeArithmetic.inferNProof_sound_number, `Drk.Logicality.NativeArithmetic.inferTraceProof_sound_number, `Drk.Logicality.NativeArithmetic.checkTraceProofCode_sound_number, `Drk.Logicality.NativeArithmetic.reproductiveStoredFormulaHolds_checked_packet_iff, `Drk.Logicality.NativeArithmetic.traceCertificatePacket_checked, `Drk.Logicality.NativeArithmetic.reproductive_traceCertificatePacket_history, `Drk.Logicality.NativeArithmetic.traceCertificatePacket_history, `Drk.Logicality.NativeArithmetic.traceSupported_complete, `Concise.ConstructiveCertifiedSoundness.legacy_checked_sound]
    let body := #[]
    let g := buildGraph env #[root]
    let some info := env.checked.get.find? root | throwError "Missing root {root}"
    let bodyRefs := match info with
      | .thmInfo v => v.value.getUsedConstants
      | .defnInfo v => v.value.getUsedConstants
      | _ => #[]
    for n in body do
      unless bodyRefs.contains n do throwError "Missing direct body {root} -> {n}"
    for n in forbidden do
      unless (env.checked.get.find? n).isSome do throwError "Unknown forbidden name {n}"
      if g.names.contains n then throwError "Forbidden dependency {root} -> {n}"
    let mut paths : Array Json := #[]
    for target in required do
      let path := pathTo g root target
      unless !path.isEmpty do throwError "Missing required route {root} -> {target}"
      paths := paths.push (Json.mkObj [("target",toJson target.toString),("path",toJson (path.map Name.toString))])
    routes := routes.push (Json.mkObj [("root",toJson root.toString),("required",Json.arr paths),
      ("forbidden_absent",toJson (forbidden.map Name.toString)),("direct_body",toJson (body.map Name.toString)),
      ("dependency_count",toJson g.names.size),("passed",toJson true)])
  do
    let root := `Concise.SolutionMembership.proofMember_source_sections
    let required := #[`Concise.SolutionMembership.proofMember_history, `Concise.SolutionMembership.proofMember_constructive_iff]
    let forbidden := #[`Drk.Logicality.NativeArithmetic.inferAProof_sound_number, `Drk.Logicality.NativeArithmetic.inferNProof_sound_number, `Drk.Logicality.NativeArithmetic.inferTraceProof_sound_number, `Drk.Logicality.NativeArithmetic.checkTraceProofCode_sound_number, `Drk.Logicality.NativeArithmetic.reproductiveStoredFormulaHolds_checked_packet_iff, `Drk.Logicality.NativeArithmetic.traceCertificatePacket_checked, `Drk.Logicality.NativeArithmetic.reproductive_traceCertificatePacket_history, `Drk.Logicality.NativeArithmetic.traceCertificatePacket_history, `Drk.Logicality.NativeArithmetic.traceSupported_complete, `Concise.ConstructiveCertifiedSoundness.legacy_checked_sound]
    let body := #[]
    let g := buildGraph env #[root]
    let some info := env.checked.get.find? root | throwError "Missing root {root}"
    let bodyRefs := match info with
      | .thmInfo v => v.value.getUsedConstants
      | .defnInfo v => v.value.getUsedConstants
      | _ => #[]
    for n in body do
      unless bodyRefs.contains n do throwError "Missing direct body {root} -> {n}"
    for n in forbidden do
      unless (env.checked.get.find? n).isSome do throwError "Unknown forbidden name {n}"
      if g.names.contains n then throwError "Forbidden dependency {root} -> {n}"
    let mut paths : Array Json := #[]
    for target in required do
      let path := pathTo g root target
      unless !path.isEmpty do throwError "Missing required route {root} -> {target}"
      paths := paths.push (Json.mkObj [("target",toJson target.toString),("path",toJson (path.map Name.toString))])
    routes := routes.push (Json.mkObj [("root",toJson root.toString),("required",Json.arr paths),
      ("forbidden_absent",toJson (forbidden.map Name.toString)),("direct_body",toJson (body.map Name.toString)),
      ("dependency_count",toJson g.names.size),("passed",toJson true)])
  do
    let root := `Concise.SolutionMembership.proofMember_four_returns
    let required := #[`Concise.SolutionMembership.proofMember_constructive_iff, `Drk.Logicality.NativeArithmetic.traceCertificatePacket_four_returns]
    let forbidden := #[`Concise.SolutionMembership.proofMember_legacy_iff, `Concise.SolutionMembership.proofMember_checked, `Concise.SolutionMembership.proofMember_iff, `Concise.ConstructiveStoredFormula.storedHolds_iff, `Concise.ConstructiveStoredFormula.reproductiveHolds_iff, `Concise.ConstructiveCertifiedSoundness.legacy_checked_sound, `Concise.ConstructiveCodecs.checkTraceProofCode_eq, `Concise.ConstructiveTraceChecker.infer_eq, `Concise.ConstructiveTraceChecker.check_eq, `Drk.Logicality.NativeArithmetic.reproductiveStoredFormulaHolds_checked_packet_iff, `Drk.Logicality.NativeArithmetic.traceCertificatePacket_checked, `Drk.Logicality.NativeArithmetic.traceSupported_complete, `Drk.Logicality.NativeArithmetic.traceSupported_derivation]
    let body := #[]
    let g := buildGraph env #[root]
    let some info := env.checked.get.find? root | throwError "Missing root {root}"
    let bodyRefs := match info with
      | .thmInfo v => v.value.getUsedConstants
      | .defnInfo v => v.value.getUsedConstants
      | _ => #[]
    for n in body do
      unless bodyRefs.contains n do throwError "Missing direct body {root} -> {n}"
    for n in forbidden do
      unless (env.checked.get.find? n).isSome do throwError "Unknown forbidden name {n}"
      if g.names.contains n then throwError "Forbidden dependency {root} -> {n}"
    let prefixes : Array String := #["Drk.Logicality.NativeArithmetic.decode", "Drk.Logicality.NativeArithmetic.infer", "Drk.Logicality.NativeArithmetic.checkTrace", "Drk.Logicality.NativeArithmetic.checkNProof", "Drk.Logicality.NativeArithmetic.checkAProof"]
    for n in g.names do
      if prefixes.any (fun p => n.toString.startsWith p) then throwError "Forbidden legacy prefix {root} -> {n}"
    let mut paths : Array Json := #[]
    for target in required do
      let path := pathTo g root target
      unless !path.isEmpty do throwError "Missing required route {root} -> {target}"
      paths := paths.push (Json.mkObj [("target",toJson target.toString),("path",toJson (path.map Name.toString))])
    routes := routes.push (Json.mkObj [("root",toJson root.toString),("required",Json.arr paths),
      ("forbidden_absent",toJson (forbidden.map Name.toString)),("direct_body",toJson (body.map Name.toString)),
      ("dependency_count",toJson g.names.size),("passed",toJson true)])
  do
    let root := `Concise.SolutionMembership.checker_solution_iff
    let required := #[`Concise.SolutionMembership.supported_solution_iff, `Concise.ConstructiveCompleteness.traceSupported_complete, `Drk.Logicality.NativeArithmetic.number_traceCheckerInstance]
    let forbidden := #[`Drk.Logicality.NativeArithmetic.inferAProof_sound_number, `Drk.Logicality.NativeArithmetic.inferNProof_sound_number, `Drk.Logicality.NativeArithmetic.inferTraceProof_sound_number, `Drk.Logicality.NativeArithmetic.checkTraceProofCode_sound_number, `Drk.Logicality.NativeArithmetic.reproductiveStoredFormulaHolds_checked_packet_iff, `Drk.Logicality.NativeArithmetic.traceCertificatePacket_checked, `Drk.Logicality.NativeArithmetic.reproductive_traceCertificatePacket_history, `Drk.Logicality.NativeArithmetic.traceCertificatePacket_history, `Drk.Logicality.NativeArithmetic.traceSupported_complete, `Concise.ConstructiveCertifiedSoundness.legacy_checked_sound]
    let body := #[]
    let g := buildGraph env #[root]
    let some info := env.checked.get.find? root | throwError "Missing root {root}"
    let bodyRefs := match info with
      | .thmInfo v => v.value.getUsedConstants
      | .defnInfo v => v.value.getUsedConstants
      | _ => #[]
    for n in body do
      unless bodyRefs.contains n do throwError "Missing direct body {root} -> {n}"
    for n in forbidden do
      unless (env.checked.get.find? n).isSome do throwError "Unknown forbidden name {n}"
      if g.names.contains n then throwError "Forbidden dependency {root} -> {n}"
    let mut paths : Array Json := #[]
    for target in required do
      let path := pathTo g root target
      unless !path.isEmpty do throwError "Missing required route {root} -> {target}"
      paths := paths.push (Json.mkObj [("target",toJson target.toString),("path",toJson (path.map Name.toString))])
    routes := routes.push (Json.mkObj [("root",toJson root.toString),("required",Json.arr paths),
      ("forbidden_absent",toJson (forbidden.map Name.toString)),("direct_body",toJson (body.map Name.toString)),
      ("dependency_count",toJson g.names.size),("passed",toJson true)])
  IO.FS.writeFile "/private/tmp/CH2StructuralMembershipIntegration/routes.json" (Json.arr routes).pretty
  logInfo m!"All {names.size} owned axiom/memo comparisons and {routes.size} routes passed"
