import Drk.Papers.Logicality.TraceSelfRepresentation
import Drk.Papers.Logicality.ReproductiveSatisfaction

/-! The diagonal sentence for the unchanged TraceProof checker itself. The proof
uses its exact arithmetic graph and proved soundness, not constructor rejection
or the unprovability theorem for the different NProof checker. Stored status is
read from actual syntax; complete reproductive events retain the source premise.
This is semantic diagonalization and incompleteness, not an internally derived
fixed-point identity, Godel II, or an identification of internal authority. -/

namespace Drk.Logicality.NativeArithmetic

open NativeEquations

def unprovableTraceFormula : NFormula := .neg (.existsReg 0 uniformTraceProofFormula)

def godelTraceFormula : NFormula := diagonalFixedPoint unprovableTraceFormula

theorem number_unprovableTraceFormula (ρ : ℕ → ℕ) :
    numberFormula ρ unprovableTraceFormula ↔ ¬ ∃ p, checkTraceProofCode p (ρ 1) = true := by
  simp only [unprovableTraceFormula, numberFormula, number_uniformTraceProofFormula]
  simp

theorem number_godelTraceFormula_iff (ρ : ℕ → ℕ) :
    numberFormula ρ godelTraceFormula ↔
      ¬ ∃ p, checkTraceProofCode p (encodeNFormula godelTraceFormula) = true := by
  unfold godelTraceFormula
  rw [number_diagonalFixedPoint, number_unprovableTraceFormula]
  simp only [Function.update_self]

/-- Unprovability is derived for this exact checker from soundness and the exact
self-referential equivalence; the old checker's result is not reused. -/
-- Review role: MAIN | Logicality.NativeArithmetic.godelTraceFormula_unprovable
theorem godelTraceFormula_unprovable :
    ¬ ∃ p, checkTraceProofCode p (encodeNFormula godelTraceFormula) = true := by
  rintro ⟨p, hp⟩
  have htrue := checkTraceProofCode_sound_number p godelTraceFormula hp (fun _ => 0)
  exact ((number_godelTraceFormula_iff (fun _ => 0)).1 htrue) ⟨p, hp⟩

theorem godelTraceFormula_true (ρ : ℕ → ℕ) : numberFormula ρ godelTraceFormula :=
  (number_godelTraceFormula_iff ρ).2 godelTraceFormula_unprovable

theorem godelTraceFormula_neg_unprovable :
    ¬ ∃ p, checkTraceProofCode p (encodeNFormula (.neg godelTraceFormula)) = true := by
  rintro ⟨p, hp⟩
  exact checkTraceProofCode_sound_number p (.neg godelTraceFormula) hp (fun _ => 0)
    (godelTraceFormula_true (fun _ => 0))

theorem godelTraceFormula_no_inference (p : TraceProof) :
    inferTraceProof p ≠ some godelTraceFormula := by
  intro hp
  exact godelTraceFormula_unprovable ⟨encodeTraceProof p, (checkTraceProofCode_encode p _).2 hp⟩

theorem formulaRegisters_unprovableTraceFormula :
    formulaRegisters unprovableTraceFormula = {1} := by
  simp [unprovableTraceFormula, formulaRegisters, formulaRegisters_uniformTraceProofFormula]

theorem godelTraceFormula_closed : formulaRegisters godelTraceFormula = ∅ := by
  apply diagonalFixedPoint_closed
  rw [formulaRegisters_unprovableTraceFormula]

theorem native_godelTraceFormula {compact : Bool} (s : (datum compact).State) (ρ : ℕ → ℕ) :
    NativeFormula (prepareRegisters s ρ) godelTraceFormula :=
  (nativeFormula_prepare s ρ _).2 (godelTraceFormula_true ρ)

/-- Unprovability is a mathematical readout of the actual stored sentence code,
never an attached status bit or an admission criterion. -/
def StoredTraceFormulaUnprovable {compact : Bool}
    (t : (executionDatum compact).State) : Prop :=
  ∃ code, t.content (.inr 0) = naturalSection compact code ∧
    ¬ ∃ p, checkTraceProofCode p code = true

theorem storedTraceFormulaUnprovable_packet_iff {compact : Bool} (s : (datum compact).State)
    (ρ : ℕ → ℕ) (φ : NFormula) :
    StoredTraceFormulaUnprovable (formulaPacket s ρ φ) ↔
      ¬ ∃ p, checkTraceProofCode p (encodeNFormula φ) = true := by
  constructor
  · rintro ⟨code, hcode, h⟩
    have he : encodeNFormula φ = code := naturalSection_injective compact hcode
    simpa only [he] using h
  · intro h
    exact ⟨encodeNFormula φ, rfl, h⟩

def StoredTraceGodelWitness {compact : Bool} (t : (executionDatum compact).State) : Prop :=
  t.content (.inr 0) = naturalSection compact (encodeNFormula godelTraceFormula) ∧
    StoredFormulaHolds t ∧ StoredTraceFormulaUnprovable t

theorem storedTraceGodelWitness_packet {compact : Bool} (s : (datum compact).State)
    (ρ : ℕ → ℕ) : StoredTraceGodelWitness (formulaPacket s ρ godelTraceFormula) :=
  ⟨rfl, (storedFormulaHolds_packet_iff s ρ _).2 (godelTraceFormula_true ρ),
    (storedTraceFormulaUnprovable_packet_iff s ρ _).2 godelTraceFormula_unprovable⟩

theorem traceGodelWitness_reproduction {compact : Bool} (s : (datum compact).State)
    (hs : (datum compact).Admissible s) (ρ : ℕ → ℕ) :
    (executionDatum compact).Event (formulaPacket s ρ godelTraceFormula)
      (formulaPacket ((datum compact).successor s) ρ godelTraceFormula) ∧
    StoredTraceGodelWitness (formulaPacket s ρ godelTraceFormula) ∧
    StoredTraceGodelWitness (formulaPacket ((datum compact).successor s) ρ godelTraceFormula) :=
  ⟨(formulaPacket_event_iff _ _ ρ _).2 ((datum compact).successor_event hs),
    storedTraceGodelWitness_packet s ρ, storedTraceGodelWitness_packet _ ρ⟩

theorem traceGodelWitness_history {compact : Bool} (s : (datum compact).State)
    (hs : (datum compact).Admissible s) (ρ : ℕ → ℕ) (n : ℕ) :
    (executionDatum compact).Event
      ((executionDatum compact).orbit n (formulaPacket s ρ godelTraceFormula))
      ((executionDatum compact).orbit (n + 1) (formulaPacket s ρ godelTraceFormula)) ∧
    StoredTraceGodelWitness ((executionDatum compact).orbit n (formulaPacket s ρ godelTraceFormula)) ∧
    (∀ j, ((executionDatum compact).orbit n (formulaPacket s ρ godelTraceFormula)).content (.inr (j + 1)) =
      naturalSection compact (ρ j)) := by
  refine ⟨(executionDatum compact).orbit_event ((formulaPacket_admissible_iff s ρ _).2 hs) n, ?_, ?_⟩
  · rw [orbit_formulaPacket]
    exact storedTraceGodelWitness_packet _ ρ
  · rw [orbit_formulaPacket]
    exact fun _ => rfl

theorem traceGodelWitness_four_returns {compact : Bool} (s : (datum compact).State)
    (hs : (datum compact).Admissible s) (ρ : ℕ → ℕ) :
    (executionDatum compact).orbit 4 (formulaPacket s ρ godelTraceFormula) =
      formulaPacket s ρ godelTraceFormula := formulaPacket_four_returns s hs ρ _

theorem traceGodelWitness_no_promotion {compact : Bool} (s : (datum compact).State)
    (hs : ¬ (datum compact).Admissible s) (ρ : ℕ → ℕ) (n : ℕ) :
    StoredTraceGodelWitness ((executionDatum compact).orbit n (formulaPacket s ρ godelTraceFormula)) ∧
    ¬ (executionDatum compact).Admissible
      ((executionDatum compact).orbit n (formulaPacket s ρ godelTraceFormula)) := by
  constructor
  · rw [orbit_formulaPacket]
    exact storedTraceGodelWitness_packet _ ρ
  · exact fun h => hs ((formulaPacket_orbit_admissible_iff s ρ _ n).1 h)

/-- Event-certified satisfaction of this proved true stored sentence has exactly
the original source admission criterion. It does not internalize that criterion
as an arithmetic formula or infer it from the truth of the sentence. -/
theorem reproductive_traceGodelWitness_iff {compact : Bool} (s : (datum compact).State)
    (ρ : ℕ → ℕ) :
    (ReproductiveStoredFormulaHolds (formulaPacket s ρ godelTraceFormula) ∧
      StoredTraceGodelWitness (formulaPacket s ρ godelTraceFormula)) ↔
      (datum compact).Admissible s := by
  rw [reproductiveStoredFormulaHolds_packet_iff]
  exact ⟨fun h => h.1.1,
    fun hs => ⟨⟨hs, godelTraceFormula_true ρ⟩, storedTraceGodelWitness_packet s ρ⟩⟩

end Drk.Logicality.NativeArithmetic
