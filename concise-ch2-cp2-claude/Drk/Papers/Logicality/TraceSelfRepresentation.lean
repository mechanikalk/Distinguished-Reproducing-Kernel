import Drk.Papers.Logicality.UniformTraceProof

/-! Instance representation of the unchanged TraceProof checker's OWN arithmetic
formula in that same checker. The finite-derivation theorem supplies actual
coded certificates, with full reproductive carriage from the previous modules.
No consistency, representability, truth atom or extra inference rule is assumed. -/

namespace Drk.Logicality.NativeArithmetic

open NativeEquations

set_option maxRecDepth 40000 in
set_option maxHeartbeats 4000000 in
theorem formulaRegisters_uniformTraceProofFormula :
    formulaRegisters uniformTraceProofFormula = {0, 1} := by decide

set_option maxRecDepth 40000 in
set_option maxHeartbeats 4000000 in
theorem traceSupported_uniformTraceProofFormula :
    traceSupported uniformTraceProofFormula = true := by decide

/-- Both raw input codes are bound in the exact self-checker graph. -/
def traceCheckerInstance (proofCode formulaCode : ℕ) : NFormula :=
  bindNumeral 0 proofCode (bindNumeral 1 formulaCode uniformTraceProofFormula)

theorem number_traceCheckerInstance (ρ : ℕ → ℕ) (proofCode formulaCode : ℕ) :
    numberFormula ρ (traceCheckerInstance proofCode formulaCode) ↔
      checkTraceProofCode proofCode formulaCode = true := by
  simp only [traceCheckerInstance, number_bindNumeral, number_uniformTraceProofFormula]
  simp

theorem traceCheckerInstance_closed (proofCode formulaCode : ℕ) :
    formulaRegisters (traceCheckerInstance proofCode formulaCode) = ∅ := by
  simp only [traceCheckerInstance, formulaRegisters_bindNumeral,
    formulaRegisters_uniformTraceProofFormula]
  decide

theorem traceSupported_traceCheckerInstance (proofCode formulaCode : ℕ) :
    traceSupported (traceCheckerInstance proofCode formulaCode) = true :=
  traceSupported_uniformTraceProofFormula

/-- The same executable checker verifies both the original derivation and the
finite certificate of its exact arithmetic checker instance. -/
-- Review role: MAIN | Logicality.NativeArithmetic.traceCheckerInstance_coded_iff
theorem traceCheckerInstance_coded_iff (proofCode formulaCode : ℕ) :
    (∃ qCode, checkTraceProofCode qCode
      (encodeNFormula (traceCheckerInstance proofCode formulaCode)) = true) ↔
      checkTraceProofCode proofCode formulaCode = true := by
  constructor
  · rintro ⟨q, hq⟩
    exact (number_traceCheckerInstance (fun _ => 0) proofCode formulaCode).1
      (checkTraceProofCode_sound_number q _ hq (fun _ => 0))
  · intro h
    obtain ⟨p, hp⟩ := traceSupported_complete (traceCheckerInstance proofCode formulaCode)
      (traceCheckerInstance_closed proofCode formulaCode)
      (traceSupported_traceCheckerInstance proofCode formulaCode) (fun _ => 0)
      ((number_traceCheckerInstance (fun _ => 0) proofCode formulaCode).2 h)
    exact ⟨encodeTraceProof p, (checkTraceProofCode_encode p _).2 hp⟩

theorem native_traceCheckerInstance {compact : Bool} (s : (datum compact).State)
    (ρ : ℕ → ℕ) (proofCode formulaCode : ℕ) :
    NativeFormula (prepareRegisters s ρ) (traceCheckerInstance proofCode formulaCode) ↔
      checkTraceProofCode proofCode formulaCode = true :=
  (nativeFormula_prepare s ρ _).trans (number_traceCheckerInstance ρ proofCode formulaCode)

theorem stored_traceCheckerInstance_iff {compact : Bool} (s : (datum compact).State)
    (ρ : ℕ → ℕ) (proofCode formulaCode : ℕ) :
    StoredFormulaHolds (formulaPacket s ρ (traceCheckerInstance proofCode formulaCode)) ↔
      checkTraceProofCode proofCode formulaCode = true :=
  (storedFormulaHolds_packet_iff s ρ _).trans (number_traceCheckerInstance ρ proofCode formulaCode)

/-- Actual self-checker representation has the original full reproductive event
for every originally admitted source, retaining the actual certificate code. -/
theorem traceSelfRepresentation_reproductiveWitness {compact : Bool}
    (s : (datum compact).State) (hs : (datum compact).Admissible s) (ρ : ℕ → ℕ)
    (proofCode formulaCode : ℕ) (h : checkTraceProofCode proofCode formulaCode = true) :
    ∃ qCode, checkTraceProofCode qCode
      (encodeNFormula (traceCheckerInstance proofCode formulaCode)) = true ∧
      sourceView (traceCertificatePacket s ρ qCode (traceCheckerInstance proofCode formulaCode)) = s ∧
      (traceCertificatePacket s ρ qCode (traceCheckerInstance proofCode formulaCode)).content (.inr 1) =
        naturalSection compact qCode ∧
      (executionDatum compact).Event
        (traceCertificatePacket s ρ qCode (traceCheckerInstance proofCode formulaCode))
        (traceCertificatePacket ((datum compact).successor s) ρ qCode
          (traceCheckerInstance proofCode formulaCode)) ∧
      StoredFormulaHolds
        (traceCertificatePacket s ρ qCode (traceCheckerInstance proofCode formulaCode)) := by
  obtain ⟨q, hq⟩ := (traceCheckerInstance_coded_iff proofCode formulaCode).2 h
  have hr := traceCertificatePacket_reproduction s hs ρ q _ hq
  exact ⟨q, hq, sourceView_traceCertificatePacket s ρ q _, rfl, hr.1, hr.2.1⟩

theorem traceSelfRepresentation_history {compact : Bool}
    (s : (datum compact).State) (hs : (datum compact).Admissible s) (ρ : ℕ → ℕ)
    (proofCode formulaCode n : ℕ) (h : checkTraceProofCode proofCode formulaCode = true) :
    ∃ qCode, checkTraceProofCode qCode
      (encodeNFormula (traceCheckerInstance proofCode formulaCode)) = true ∧
      (executionDatum compact).Event
        ((executionDatum compact).orbit n
          (traceCertificatePacket s ρ qCode (traceCheckerInstance proofCode formulaCode)))
        ((executionDatum compact).orbit (n + 1)
          (traceCertificatePacket s ρ qCode (traceCheckerInstance proofCode formulaCode))) ∧
      StoredFormulaHolds ((executionDatum compact).orbit n
        (traceCertificatePacket s ρ qCode (traceCheckerInstance proofCode formulaCode))) ∧
      (((executionDatum compact).orbit n
        (traceCertificatePacket s ρ qCode (traceCheckerInstance proofCode formulaCode))).content
          (.inr 1) = naturalSection compact qCode) := by
  obtain ⟨q, hq⟩ := (traceCheckerInstance_coded_iff proofCode formulaCode).2 h
  have hr := traceCertificatePacket_history s hs ρ q _ hq n
  exact ⟨q, hq, hr.1, hr.2.1, hr.2.2.2.1⟩

end Drk.Logicality.NativeArithmetic
