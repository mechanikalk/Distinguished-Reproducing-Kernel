from pathlib import Path
I=Path(__file__).parent
s=Path('/private/tmp/CH2RadialMoment/Audit.lean').read_text();s=s[:s.index('open Lean Elab Command ConciseAuditMemo in')];s=s.replace('import RadialSourceDraft','import MembershipStructuralBridge')
s+='''open Lean Elab Command ConciseAuditMemo in
run_cmd do
  let env ← getEnv
  let mut names : Array Name := #[]
  for (name,_) in env.constants.toList do
    let some idx := env.getModuleIdxFor? name | continue
    if env.header.moduleNames[idx]! == `MembershipStructuralBridge then names := names.push name
  let roots := #[`Concise.MembershipStructuralBridgeDraft.storedHolds_constructive_packet,
    `Concise.MembershipStructuralBridgeDraft.reproductiveHolds_constructive_packet_iff,
    `Concise.MembershipStructuralBridgeDraft.proofMember_constructive_iff]
  unless roots.all names.contains do throwError "Missing source endpoint"
  let graph := buildGraph env names
  let memo := collectAll graph
  let explicitForbidden := #[
    `Concise.SolutionMembership.proofMember_legacy_iff,
    `Concise.SolutionMembership.proofMember_checked,
    `Concise.SolutionMembership.proofMember_iff,
    `Concise.ConstructiveStoredFormula.storedHolds_iff,
    `Concise.ConstructiveStoredFormula.reproductiveHolds_iff,
    `Drk.Logicality.NativeArithmetic.reproductiveStoredFormulaHolds_checked_packet_iff,
    `Drk.Logicality.NativeArithmetic.traceCertificatePacket_checked,
    `Concise.ConstructiveCertifiedSoundness.legacy_checked_sound,
    `Concise.ConstructiveCodecs.checkTraceProofCode_eq,
    `Concise.ConstructiveTraceChecker.infer_eq,
    `Concise.ConstructiveTraceChecker.check_eq]
  for n in graph.names do
    if explicitForbidden.contains n then throwError "Forbidden compatibility route {n}"
    if n.toString.startsWith "Drk.Logicality.NativeArithmetic." then
      let suffix := n.toString.drop "Drk.Logicality.NativeArithmetic.".length |>.toString
      if suffix.startsWith "decode" || suffix.startsWith "infer" || suffix.startsWith "checkTrace" ||
        suffix.startsWith "checkNProof" || suffix.startsWith "checkAProof" then
        throwError "Forbidden old numeric implementation/soundness route {n}"
  let mut rows : Array Json := #[]
  for n in names do
    let axs := (← collectAxioms n).qsort Name.lt
    unless axs == sorted memo n do throwError "Axiom mismatch {n}"
    for ax in axs do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do throwError "Unexpected axiom {n}:{ax}"
    rows := rows.push (Json.mkObj [("name",toJson n.toString),("axioms",toJson (axs.map Name.toString)),
      ("kind",toJson (direct env n).kind)])
  let numeric ← collectAxioms `Concise.ConstructiveCertifiedSoundness.encoded_sound
  unless numeric.isEmpty do throwError "Private numeric foundation is not the verified empty-axiom version"
  IO.FS.writeFile "/private/tmp/CH2MembershipStructuralBridge/owned-axioms.json" (Json.arr rows).pretty
  let specs : Array (Name × Array Name) := #[
    (`Concise.MembershipStructuralBridgeDraft.storedHolds_constructive_packet, #[
      `Concise.ConstructiveStoredFormula.storedHolds,
      `Drk.Logicality.NativeArithmetic.traceCertificatePacket,
      `Drk.Logicality.NativeArithmetic.formulaPacketView,
      `Drk.Logicality.NativeArithmetic.NativeFormula,
      `Drk.Logicality.NativeArithmetic.nativeFormula_prepare,
      `Concise.ConstructiveRoundtrip.decodeNFormula_encode,
      `Concise.ConstructiveCertifiedSoundness.encoded_sound,
      `Concise.ConstructiveCodecs.checkTraceProofCode]),
    (`Concise.MembershipStructuralBridgeDraft.reproductiveHolds_constructive_packet_iff, #[
      `Concise.MembershipStructuralBridgeDraft.storedHolds_constructive_packet,
      `Concise.ConstructiveStoredFormula.reproductiveHolds,
      `Drk.Logicality.NativeArithmetic.traceCertificatePacket_admissible_iff,
      `Drk.Logicality.Datum.Reproduces,
      `Drk.Logicality.Datum.Event]),
    (`Concise.MembershipStructuralBridgeDraft.proofMember_constructive_iff, #[
      `Concise.SolutionMembership.ProofMember,
      `Concise.MembershipStructuralBridgeDraft.reproductiveHolds_constructive_packet_iff,
      `Concise.ConstructiveCertifiedSoundness.encoded_sound,
      `Drk.Logicality.NativeArithmetic.nativeFormula_prepare,
      `Drk.Logicality.Datum.Reproduces,
      `Drk.Logicality.Datum.Event])]
  let mut rs : Array Json := #[]
  for (r,required) in specs do
    let g := buildGraph env #[r]
    let mut paths : Array Json := #[]
    for t in required do
      let p := pathTo g r t
      unless !p.isEmpty do throwError "Missing route {r}->{t}"
      paths := paths.push (Json.mkObj [("target",toJson t.toString),("path",toJson (p.map Name.toString))])
    rs := rs.push (Json.mkObj [("root",toJson r.toString),("required",Json.arr paths),("passed",toJson true)])
  IO.FS.writeFile "/private/tmp/CH2MembershipStructuralBridge/routes.json" (Json.arr rs).pretty
  logInfo m!"All {names.size} owned axioms/memo checks and {rs.size} routes passed; numeric encoded_sound []; old-check closure excluded"
#print axioms Concise.MembershipStructuralBridgeDraft.storedHolds_constructive_packet
#print axioms Concise.MembershipStructuralBridgeDraft.reproductiveHolds_constructive_packet_iff
#print axioms Concise.MembershipStructuralBridgeDraft.proofMember_constructive_iff
set_option pp.universes true
#check @Concise.MembershipStructuralBridgeDraft.storedHolds_constructive_packet
#check @Concise.MembershipStructuralBridgeDraft.reproductiveHolds_constructive_packet_iff
#check @Concise.MembershipStructuralBridgeDraft.proofMember_constructive_iff
'''
(I/'Audit.lean').write_text(s)
