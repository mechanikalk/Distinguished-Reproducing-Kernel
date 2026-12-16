import Drk.Papers.Logicality.ReproductiveSatisfaction
import Drk.Papers.Logicality.TraceSelfRepresentation
import Concise.ConstructiveCodeChecker
import Concise.ConstructiveStoredFormula
import Concise.ConstructiveWitness
import Concise.ConstructiveCertifiedSoundness
import Concise.ConstructiveCompleteness

/-!
Proof-carrying propositions in the existing CH²/CP² solution.

The same full construction carries the source, formula, certificate and every
valuation entry. Membership requires an accepted certificate and an actual
reproductive event; it is not defined as arbitrary semantic truth. Completeness
is proved only for the existing closed, recognized trace fragment. These are
Lean metatheorems about that checker, not an assertion that it proves every
arithmetic truth or that Lean's logical foundations have been eliminated.

Actual acceptance and stored-syntax decoding now use the constructive numeric
implementations. Exact equivalence preserves every original code, formula,
packet and reproduction condition. Numeric soundness uses the direct structural proof and formula encoding
inverse. Compatibility and the full geometric reproduction semantics retain
their separately audited foundations. The source-admission bridge and supported
fragment witness now use the structural checker directly; compatibility results
retain their original legacy-checker statement types.
-/

noncomputable section

namespace Concise.SolutionMembership

open Drk.Logicality Drk.Logicality.NativeEquations Drk.Logicality.NativeArithmetic

/-- The actual certificate is checked and its complete packet reproduces. -/
def ProofMember {compact : Bool} (s : (datum compact).State) (ρ : ℕ → ℕ)
    (q : ℕ) (φ : NFormula) : Prop :=
  ConstructiveCodecs.checkTraceProofCode q (encodeNFormula φ) = true ∧
    ConstructiveStoredFormula.reproductiveHolds (traceCertificatePacket s ρ q φ)

/-- Construct the actual stored numeral/formula witness at the packet's exact
shifted valuation. Accepted codes need no fragment or closedness restriction. -/
theorem storedHolds_constructive_packet {compact : Bool}
    (s : (datum compact).State) (ρ : ℕ → ℕ) (q : ℕ) (φ : NFormula)
    (hq : ConstructiveCodecs.checkTraceProofCode q (encodeNFormula φ) = true) :
    ConstructiveStoredFormula.storedHolds (traceCertificatePacket s ρ q φ) := by
  refine ⟨encodeNFormula φ, φ, rfl, ConstructiveRoundtrip.decodeNFormula_encode φ, ?_⟩
  change NativeFormula (prepareRegisters s (fun | 0 => q | j + 1 => ρ j)) φ
  exact (nativeFormula_prepare s _ φ).2
    (ConstructiveCertifiedSoundness.encoded_sound q φ hq _)

/-- Actual reproduction remains equivalent to source admission after the
constructive certificate supplies only the stored formula's native truth. -/
theorem reproductiveHolds_constructive_packet_iff {compact : Bool}
    (s : (datum compact).State) (ρ : ℕ → ℕ) (q : ℕ) (φ : NFormula)
    (hq : ConstructiveCodecs.checkTraceProofCode q (encodeNFormula φ) = true) :
    ConstructiveStoredFormula.reproductiveHolds (traceCertificatePacket s ρ q φ) ↔
      (datum compact).Admissible s := by
  constructor
  · intro h
    exact (traceCertificatePacket_admissible_iff s ρ q φ).1
      (((executionDatum compact).admissible_iff_reproduces _).mpr h.1)
  · intro hs
    exact ⟨((executionDatum compact).admissible_iff_reproduces _).mp
      ((traceCertificatePacket_admissible_iff s ρ q φ).2 hs),
      storedHolds_constructive_packet s ρ q φ hq⟩

/-- The exact current ProofMember, with the same actual source, valuation,
raw proof code and full formula, using its own constructive checker on the RHS. -/
theorem proofMember_constructive_iff {compact : Bool}
    (s : (datum compact).State) (ρ : ℕ → ℕ) (q : ℕ) (φ : NFormula) :
    ProofMember s ρ q φ ↔
      (datum compact).Admissible s ∧
        ConstructiveCodecs.checkTraceProofCode q (encodeNFormula φ) = true := by
  constructor
  · intro h
    exact ⟨(reproductiveHolds_constructive_packet_iff s ρ q φ h.1).1 h.2, h.1⟩
  · rintro ⟨hs, hq⟩
    exact ⟨hq, (reproductiveHolds_constructive_packet_iff s ρ q φ hq).2 hs⟩


/-- Exact original membership, with every source, valuation and code retained. -/
theorem proofMember_legacy_iff {compact : Bool} (s : (datum compact).State) (ρ : ℕ → ℕ)
    (q : ℕ) (φ : NFormula) :
    ProofMember s ρ q φ ↔ checkTraceProofCode q (encodeNFormula φ) = true ∧
      ReproductiveStoredFormulaHolds (traceCertificatePacket s ρ q φ) := by
  simp only [ProofMember, ConstructiveCodecs.checkTraceProofCode_eq,
    ConstructiveStoredFormula.reproductiveHolds_iff]

/-- Compatibility with the inherited soundness and arithmetic interfaces. -/
theorem proofMember_checked {compact : Bool} {s : (datum compact).State} {ρ : ℕ → ℕ}
    {q : ℕ} {φ : NFormula} (h : ProofMember s ρ q φ) :
    checkTraceProofCode q (encodeNFormula φ) = true :=
  (ConstructiveCodecs.checkTraceProofCode_eq q (encodeNFormula φ)) ▸ h.1

/-- The exact inherited reproductive predicate, for existing history APIs. -/
theorem proofMember_reproduces {compact : Bool} {s : (datum compact).State} {ρ : ℕ → ℕ}
    {q : ℕ} {φ : NFormula} (h : ProofMember s ρ q φ) :
    ReproductiveStoredFormulaHolds (traceCertificatePacket s ρ q φ) :=
  (ConstructiveStoredFormula.reproductiveHolds_iff _).1 h.2

/-- Certificate acceptance supplies truth; source admission remains exact. -/
theorem proofMember_iff {compact : Bool} (s : (datum compact).State) (ρ : ℕ → ℕ)
    (q : ℕ) (φ : NFormula) :
    ProofMember s ρ q φ ↔
      (datum compact).Admissible s ∧ checkTraceProofCode q (encodeNFormula φ) = true := by
  rw [proofMember_constructive_iff, ConstructiveCodecs.checkTraceProofCode_eq]

/-- This implication needs no fragment restriction: every accepted certificate
is sound at every numerical valuation. -/
theorem proofMember_sound {compact : Bool} {s : (datum compact).State} {ρ : ℕ → ℕ}
    {q : ℕ} {φ : NFormula} (h : ProofMember s ρ q φ) (σ : ℕ → ℕ) :
    numberFormula σ φ := ConstructiveCertifiedSoundness.encoded_sound q φ h.1 σ

/-- For any original full source, the recognized closed fragment has exactly
the proof-carrying members described by original admission and arithmetic truth.
No source sections or valuations are discarded to obtain this equivalence. -/
theorem supported_source_iff {compact : Bool} (s : (datum compact).State)
    (ρ : ℕ → ℕ) (φ : NFormula) (hc : formulaRegisters φ = ∅)
    (hf : traceSupported φ = true) :
    (∃ q, ProofMember s ρ q φ) ↔ (datum compact).Admissible s ∧ numberFormula ρ φ := by
  constructor
  · rintro ⟨q, hq⟩
    exact ⟨((proofMember_constructive_iff s ρ q φ).1 hq).1, proofMember_sound hq ρ⟩
  · rintro ⟨hs, ht⟩
    obtain ⟨p, hp⟩ := ConstructiveCompleteness.traceSupported_complete φ hc hf ρ ht
    exact ⟨ConstructiveEncoders.encodeTraceProof p,
      (proofMember_constructive_iff s ρ _ φ).2
        ⟨hs, (ConstructiveWitness.accepted_encoded_structural p φ).2 hp⟩⟩

/-- The existing construction supplies an admitted source for each sign.
Thus true closed supported propositions have proof-carrying solution members
without an externally supplied source or an additional existence axiom. -/
theorem supported_solution_iff (compact : Bool) (ρ : ℕ → ℕ) (φ : NFormula)
    (hc : formulaRegisters φ = ∅) (hf : traceSupported φ = true) :
    (∃ (s : (datum compact).State) (q : ℕ), ProofMember s ρ q φ) ↔
      numberFormula ρ φ := by
  constructor
  · rintro ⟨s, q, hq⟩
    exact proofMember_sound hq ρ
  · intro ht
    obtain ⟨s, hs⟩ := (datum compact).nonempty
    obtain ⟨q, hq⟩ := (supported_source_iff s ρ φ hc hf).2 ⟨hs, ht⟩
    exact ⟨s, q, hq⟩

/-- Membership carries the complete source, actual codes and every valuation
entry through every event of the same full reproductive history. -/
theorem proofMember_history {compact : Bool} {s : (datum compact).State}
    {ρ : ℕ → ℕ} {q : ℕ} {φ : NFormula} (h : ProofMember s ρ q φ) (n : ℕ) :
    sourceView ((executionDatum compact).orbit n (traceCertificatePacket s ρ q φ)) =
      (datum compact).orbit n s ∧
    (executionDatum compact).Event
      ((executionDatum compact).orbit n (traceCertificatePacket s ρ q φ))
      ((executionDatum compact).orbit (n + 1) (traceCertificatePacket s ρ q φ)) ∧
    ReproductiveStoredFormulaHolds
      ((executionDatum compact).orbit n (traceCertificatePacket s ρ q φ)) ∧
    (((executionDatum compact).orbit n (traceCertificatePacket s ρ q φ)).content (.inr 0) =
      naturalSection compact (encodeNFormula φ)) ∧
    (((executionDatum compact).orbit n (traceCertificatePacket s ρ q φ)).content (.inr 1) =
      naturalSection compact q) ∧
    (∀ j, ((executionDatum compact).orbit n (traceCertificatePacket s ρ q φ)).content
      (.inr (j + 2)) = naturalSection compact (ρ j)) :=
by
  have hs := ((proofMember_constructive_iff s ρ q φ).1 h).1
  have hp := (traceCertificatePacket_admissible_iff s ρ q φ).2 hs
  refine ⟨?_, (executionDatum compact).orbit_event hp n,
    (reproductiveStoredFormulaHolds_orbit_iff _ n).2 (proofMember_reproduces h), ?_, ?_, ?_⟩
  · rw [traceCertificatePacket, orbit_formulaPacket, sourceView_formulaPacket]
  · rw [traceCertificatePacket, orbit_formulaPacket]
    rfl
  · rw [traceCertificatePacket, orbit_formulaPacket]
    rfl
  · rw [traceCertificatePacket, orbit_formulaPacket]
    exact fun _ => rfl

/-- In particular every original indexed section is preserved as source
content, transported by exactly the original source history. -/
theorem proofMember_source_sections {compact : Bool} {s : (datum compact).State}
    {ρ : ℕ → ℕ} {q : ℕ} {φ : NFormula} (h : ProofMember s ρ q φ) (n j : ℕ) :
    ((executionDatum compact).orbit n (traceCertificatePacket s ρ q φ)).content (.inl j) =
      ((datum compact).orbit n s).content j :=
  congrArg (fun t : (datum compact).State => t.content j) (proofMember_history h n).1

/-- The same full packet returns after the established four-event cycle. -/
theorem proofMember_four_returns {compact : Bool} {s : (datum compact).State}
    {ρ : ℕ → ℕ} {q : ℕ} {φ : NFormula} (h : ProofMember s ρ q φ) :
    (executionDatum compact).orbit 4 (traceCertificatePacket s ρ q φ) =
      traceCertificatePacket s ρ q φ :=
  traceCertificatePacket_four_returns s ((proofMember_constructive_iff s ρ q φ).1 h).1 ρ q φ

/-- A successful certificate check itself has a proof-carrying member in the
same solution and the same checker, retaining the exact input code pair. -/
theorem checker_solution_iff (compact : Bool) (ρ : ℕ → ℕ) (proofCode formulaCode : ℕ) :
    (∃ (s : (datum compact).State) (q : ℕ),
      ProofMember s ρ q (traceCheckerInstance proofCode formulaCode)) ↔
      checkTraceProofCode proofCode formulaCode = true :=
  (supported_solution_iff compact ρ _ (traceCheckerInstance_closed proofCode formulaCode)
    (traceSupported_traceCheckerInstance proofCode formulaCode)).trans
      (number_traceCheckerInstance ρ proofCode formulaCode)

end Concise.SolutionMembership
