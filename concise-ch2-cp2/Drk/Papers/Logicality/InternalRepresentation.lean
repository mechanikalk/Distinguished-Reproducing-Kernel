import Drk.Papers.Logicality.GodelAuthorityWitness
import Drk.Papers.Logicality.TraceFormulaDerivations
import Drk.Papers.Logicality.TraceProofCoding

/-! Exact numeral instances of the existing seven-rule checker graph.
These formulas retain the actual binder names and the original checker codes.
Accepted base checks have actual finite, coded derivations in TraceProof.
This is representation of the original checker in an explicit extension, not
representation of the extension's own checker. The native interpretation and
stored sentence/certificate witness use the complete source state.
-/

namespace Drk.Logicality.NativeArithmetic

open NativeEquations

/-- Bind the actual proof and conclusion codes in the existing checker formula. -/
def checkerInstance (proofCode formulaCode : ℕ) : NFormula :=
  bindNumeral 0 proofCode (bindNumeral 1 formulaCode uniformNProofTraceFormula)

theorem number_checkerInstance (ρ : ℕ → ℕ) (proofCode formulaCode : ℕ) :
    numberFormula ρ (checkerInstance proofCode formulaCode) ↔
      checkNProof proofCode formulaCode = true := by
  simp only [checkerInstance, number_bindNumeral, number_uniformNProofTraceFormula]
  simp

theorem checkerInstance_closed (proofCode formulaCode : ℕ) :
    formulaRegisters (checkerInstance proofCode formulaCode) = ∅ := by
  simp only [checkerInstance, formulaRegisters_bindNumeral,
    formulaRegisters_uniformNProofTraceFormula]
  decide

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
theorem traceSupported_uniformNProofTraceFormula :
    traceSupported uniformNProofTraceFormula = true := by decide

theorem traceSupported_checkerInstance (proofCode formulaCode : ℕ) :
    traceSupported (checkerInstance proofCode formulaCode) = true :=
  traceSupported_uniformNProofTraceFormula

/-- Acceptance by the original checker is equivalent to existence of an actual
finite derivation of its exact closed graph instance in the explicit extension. -/
theorem checkerInstance_trace_iff (proofCode formulaCode : ℕ) :
    (∃ p : TraceProof, checkTraceProof p (checkerInstance proofCode formulaCode) = true) ↔
      checkNProof proofCode formulaCode = true := by
  constructor
  · rintro ⟨p, hp⟩
    exact (number_checkerInstance (fun _ => 0) proofCode formulaCode).1
      (checkTraceProof_sound_number p _ hp (fun _ => 0))
  · intro h
    obtain ⟨p, hp⟩ := traceSupported_complete (checkerInstance proofCode formulaCode)
      (checkerInstance_closed proofCode formulaCode)
      (traceSupported_checkerInstance proofCode formulaCode) (fun _ => 0)
      ((number_checkerInstance (fun _ => 0) proofCode formulaCode).2 h)
    exact ⟨p, (checkTraceProof_iff p _).2 hp⟩

/-- The witness is a natural-number certificate checked by the executable
extension. No representability premise or semantic certificate atom is supplied. -/
-- Review role: MAIN | Logicality.NativeArithmetic.checkerInstance_codedTrace_iff
theorem checkerInstance_codedTrace_iff (proofCode formulaCode : ℕ) :
    (∃ qCode, checkTraceProofCode qCode
      (encodeNFormula (checkerInstance proofCode formulaCode)) = true) ↔
      checkNProof proofCode formulaCode = true := by
  constructor
  · rintro ⟨q, hq⟩
    exact (number_checkerInstance (fun _ => 0) proofCode formulaCode).1
      (checkTraceProofCode_sound_number q _ hq (fun _ => 0))
  · intro h
    obtain ⟨p, hp⟩ := (checkerInstance_trace_iff proofCode formulaCode).2 h
    exact ⟨encodeTraceProof p, (checkTraceProofCode_encode p _).2
      ((checkTraceProof_iff p _).1 hp)⟩

theorem native_checkerInstance {compact : Bool} (s : (datum compact).State)
    (ρ : ℕ → ℕ) (proofCode formulaCode : ℕ) :
    NativeFormula (prepareRegisters s ρ) (checkerInstance proofCode formulaCode) ↔
      checkNProof proofCode formulaCode = true :=
  (nativeFormula_prepare s ρ _).trans (number_checkerInstance ρ proofCode formulaCode)

theorem stored_checkerInstance_iff {compact : Bool} (s : (datum compact).State)
    (ρ : ℕ → ℕ) (proofCode formulaCode : ℕ) :
    StoredFormulaHolds (formulaPacket s ρ (checkerInstance proofCode formulaCode)) ↔
      checkNProof proofCode formulaCode = true :=
  (storedFormulaHolds_packet_iff s ρ _).trans (number_checkerInstance ρ proofCode formulaCode)

/-- Actual checker acceptance supplies native truth; the event still uses the
original source admission premise and retains every source section. -/
theorem checkerInstance_reproduction {compact : Bool} (s : (datum compact).State)
    (hs : (datum compact).Admissible s) (ρ : ℕ → ℕ) (proofCode formulaCode : ℕ)
    (h : checkNProof proofCode formulaCode = true) :
    sourceView (formulaPacket s ρ (checkerInstance proofCode formulaCode)) = s ∧
    (executionDatum compact).Event
      (formulaPacket s ρ (checkerInstance proofCode formulaCode))
      (formulaPacket ((datum compact).successor s) ρ (checkerInstance proofCode formulaCode)) ∧
    StoredFormulaHolds (formulaPacket s ρ (checkerInstance proofCode formulaCode)) ∧
    StoredFormulaHolds
      (formulaPacket ((datum compact).successor s) ρ (checkerInstance proofCode formulaCode)) := by
  have hr := formulaPacket_reproduction s hs ρ (checkerInstance proofCode formulaCode)
    ((number_checkerInstance ρ proofCode formulaCode).2 h)
  exact ⟨sourceView_formulaPacket s ρ _, hr.1, hr.2.1, hr.2.2.1⟩

theorem checkerInstance_history {compact : Bool} (s : (datum compact).State)
    (hs : (datum compact).Admissible s) (ρ : ℕ → ℕ) (proofCode formulaCode n : ℕ)
    (h : checkNProof proofCode formulaCode = true) :
    (executionDatum compact).Event
      ((executionDatum compact).orbit n (formulaPacket s ρ (checkerInstance proofCode formulaCode)))
      ((executionDatum compact).orbit (n + 1)
        (formulaPacket s ρ (checkerInstance proofCode formulaCode))) ∧
    StoredFormulaHolds
      ((executionDatum compact).orbit n (formulaPacket s ρ (checkerInstance proofCode formulaCode))) := by
  have hr := formulaPacket_history s hs ρ (checkerInstance proofCode formulaCode)
    ((number_checkerInstance ρ proofCode formulaCode).2 h) n
  exact ⟨hr.1, hr.2.1⟩

/-- Store the formula, its actual certificate code, and every original valuation
entry, in addition to every original source section. -/
noncomputable def traceCertificatePacket {compact : Bool} (s : (datum compact).State)
    (ρ : ℕ → ℕ) (qCode : ℕ) (φ : NFormula) : (executionDatum compact).State :=
  formulaPacket s (fun | 0 => qCode | j + 1 => ρ j) φ

theorem sourceView_traceCertificatePacket {compact : Bool} (s : (datum compact).State)
    (ρ : ℕ → ℕ) (qCode : ℕ) (φ : NFormula) :
    sourceView (traceCertificatePacket s ρ qCode φ) = s := sourceView_formulaPacket s _ φ

theorem traceCertificatePacket_formula {compact : Bool} (s : (datum compact).State)
    (ρ : ℕ → ℕ) (qCode : ℕ) (φ : NFormula) :
    (traceCertificatePacket s ρ qCode φ).content (.inr 0) =
      naturalSection compact (encodeNFormula φ) := rfl

theorem traceCertificatePacket_certificate {compact : Bool} (s : (datum compact).State)
    (ρ : ℕ → ℕ) (qCode : ℕ) (φ : NFormula) :
    (traceCertificatePacket s ρ qCode φ).content (.inr 1) =
      naturalSection compact qCode := rfl

theorem traceCertificatePacket_valuation {compact : Bool} (s : (datum compact).State)
    (ρ : ℕ → ℕ) (qCode : ℕ) (φ : NFormula) (j : ℕ) :
    (traceCertificatePacket s ρ qCode φ).content (.inr (j + 2)) =
      naturalSection compact (ρ j) := rfl

theorem traceCertificatePacket_admissible_iff {compact : Bool} (s : (datum compact).State)
    (ρ : ℕ → ℕ) (qCode : ℕ) (φ : NFormula) :
    (executionDatum compact).Admissible (traceCertificatePacket s ρ qCode φ) ↔
      (datum compact).Admissible s := formulaPacket_admissible_iff s _ φ

theorem traceCertificatePacket_checked {compact : Bool} (s : (datum compact).State)
    (ρ : ℕ → ℕ) (qCode : ℕ) (φ : NFormula)
    (h : checkTraceProofCode qCode (encodeNFormula φ) = true) :
    StoredFormulaHolds (traceCertificatePacket s ρ qCode φ) :=
  (storedFormulaHolds_packet_iff s _ φ).2 (checkTraceProofCode_sound_number qCode φ h _)

theorem traceCertificatePacket_reproduction {compact : Bool} (s : (datum compact).State)
    (hs : (datum compact).Admissible s) (ρ : ℕ → ℕ) (qCode : ℕ) (φ : NFormula)
    (h : checkTraceProofCode qCode (encodeNFormula φ) = true) :
    (executionDatum compact).Event (traceCertificatePacket s ρ qCode φ)
      (traceCertificatePacket ((datum compact).successor s) ρ qCode φ) ∧
    StoredFormulaHolds (traceCertificatePacket s ρ qCode φ) ∧
    StoredFormulaHolds (traceCertificatePacket ((datum compact).successor s) ρ qCode φ) :=
  ⟨(formulaPacket_event_iff _ _ _ φ).2 ((datum compact).successor_event hs),
    traceCertificatePacket_checked s ρ qCode φ h,
    traceCertificatePacket_checked _ ρ qCode φ h⟩

theorem traceCertificatePacket_history {compact : Bool} (s : (datum compact).State)
    (hs : (datum compact).Admissible s) (ρ : ℕ → ℕ) (qCode : ℕ) (φ : NFormula)
    (h : checkTraceProofCode qCode (encodeNFormula φ) = true) (n : ℕ) :
    (executionDatum compact).Event
      ((executionDatum compact).orbit n (traceCertificatePacket s ρ qCode φ))
      ((executionDatum compact).orbit (n + 1) (traceCertificatePacket s ρ qCode φ)) ∧
    StoredFormulaHolds ((executionDatum compact).orbit n (traceCertificatePacket s ρ qCode φ)) ∧
    (((executionDatum compact).orbit n (traceCertificatePacket s ρ qCode φ)).content (.inr 0) =
      naturalSection compact (encodeNFormula φ)) ∧
    (((executionDatum compact).orbit n (traceCertificatePacket s ρ qCode φ)).content (.inr 1) =
      naturalSection compact qCode) ∧
    (∀ j, ((executionDatum compact).orbit n (traceCertificatePacket s ρ qCode φ)).content
      (.inr (j + 2)) = naturalSection compact (ρ j)) := by
  have hr := formulaPacket_history s hs (fun | 0 => qCode | j + 1 => ρ j) φ
    (checkTraceProofCode_sound_number qCode φ h _) n
  refine ⟨hr.1, hr.2.1, hr.2.2, ?_, ?_⟩
  · rw [traceCertificatePacket, orbit_formulaPacket]
    rfl
  · rw [traceCertificatePacket, orbit_formulaPacket]
    exact fun _ => rfl

theorem traceCertificatePacket_four_returns {compact : Bool} (s : (datum compact).State)
    (hs : (datum compact).Admissible s) (ρ : ℕ → ℕ) (qCode : ℕ) (φ : NFormula) :
    (executionDatum compact).orbit 4 (traceCertificatePacket s ρ qCode φ) =
      traceCertificatePacket s ρ qCode φ := formulaPacket_four_returns s hs _ φ

/-- For every admitted source, actual base-checker acceptance produces a coded
trace derivation and a full reproductive packet carrying that exact certificate.
The original valuation entries and source sections are all retained. -/
theorem checkNProof_traceCertificateWitness {compact : Bool} (s : (datum compact).State)
    (hs : (datum compact).Admissible s) (ρ : ℕ → ℕ) (proofCode formulaCode : ℕ)
    (h : checkNProof proofCode formulaCode = true) :
    ∃ qCode, checkTraceProofCode qCode
      (encodeNFormula (checkerInstance proofCode formulaCode)) = true ∧
      sourceView (traceCertificatePacket s ρ qCode (checkerInstance proofCode formulaCode)) = s ∧
      (traceCertificatePacket s ρ qCode (checkerInstance proofCode formulaCode)).content (.inr 1) =
        naturalSection compact qCode ∧
      (executionDatum compact).Event
        (traceCertificatePacket s ρ qCode (checkerInstance proofCode formulaCode))
        (traceCertificatePacket ((datum compact).successor s) ρ qCode
          (checkerInstance proofCode formulaCode)) ∧
      StoredFormulaHolds (traceCertificatePacket s ρ qCode (checkerInstance proofCode formulaCode)) := by
  obtain ⟨q, hq⟩ := (checkerInstance_codedTrace_iff proofCode formulaCode).2 h
  have hr := traceCertificatePacket_reproduction s hs ρ q _ hq
  exact ⟨q, hq, sourceView_traceCertificatePacket s ρ q _, rfl, hr.1, hr.2.1⟩

end Drk.Logicality.NativeArithmetic
