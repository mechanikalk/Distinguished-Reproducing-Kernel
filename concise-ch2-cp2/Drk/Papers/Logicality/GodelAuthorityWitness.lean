import Drk.Papers.Logicality.GodelIncompleteness

/-! The proved status of the actual stored sentence across complete reproductive
events. Unprovability is a readout of the stored code, never a status bit or an
admission premise. No-promotion and basis preservation are properties of this
existing evaluator, including on unadmitted candidates; they are not a claim
that an unspecified internal theory proves its own authority. -/

namespace Drk.Logicality.NativeArithmetic

open NativeEquations Drk.FPL.GlobalReturnSuccessor

noncomputable section

def StoredFormulaUnprovable {compact : Bool} (t : (executionDatum compact).State) : Prop :=
  ∃ code, t.content (.inr 0) = naturalSection compact code ∧
    ¬ ∃ p, checkNProof p code = true

theorem storedFormulaUnprovable_packet_iff {compact : Bool} (s : (datum compact).State)
    (ρ : ℕ → ℕ) (φ : NFormula) :
    StoredFormulaUnprovable (formulaPacket s ρ φ) ↔
      ¬ ∃ p, checkNProof p (encodeNFormula φ) = true := by
  constructor
  · rintro ⟨code, hcode, h⟩
    have he : encodeNFormula φ = code := naturalSection_injective compact hcode
    simpa only [he] using h
  · intro h
    exact ⟨encodeNFormula φ, rfl, h⟩

theorem storedFormulaUnprovable_successor_iff {compact : Bool}
    (t : (executionDatum compact).State) (ht : (executionDatum compact).Admissible t) :
    StoredFormulaUnprovable ((executionDatum compact).successor t) ↔ StoredFormulaUnprovable t := by
  unfold StoredFormulaUnprovable
  apply exists_congr
  intro code
  rw [formulaCode_successor_iff t ht code]

theorem storedFormulaUnprovable_event_iff {compact : Bool}
    (s t : (executionDatum compact).State) (h : (executionDatum compact).Event s t) :
    StoredFormulaUnprovable t ↔ StoredFormulaUnprovable s := by
  have hs := ((executionDatum compact).event_endpoints h).1
  have ht := (executionDatum compact).event_output_unique h ((executionDatum compact).successor_event hs)
  rw [ht]
  exact storedFormulaUnprovable_successor_iff s hs

/-- All three components are read from the same complete state and actual code. -/
def StoredGodelWitness {compact : Bool} (t : (executionDatum compact).State) : Prop :=
  t.content (.inr 0) = naturalSection compact (encodeNFormula godelNFormula) ∧
    StoredFormulaHolds t ∧ StoredFormulaUnprovable t

theorem storedGodelWitness_packet {compact : Bool} (s : (datum compact).State)
    (ρ : ℕ → ℕ) : StoredGodelWitness (formulaPacket s ρ godelNFormula) :=
  ⟨rfl, (storedFormulaHolds_packet_iff s ρ _).2 (godelNFormula_true ρ),
    (storedFormulaUnprovable_packet_iff s ρ _).2 godelNFormula_unprovable⟩

theorem storedGodelWitness_event_iff {compact : Bool}
    (s t : (executionDatum compact).State) (h : (executionDatum compact).Event s t) :
    StoredGodelWitness t ↔ StoredGodelWitness s := by
  have hs := ((executionDatum compact).event_endpoints h).1
  have ht := (executionDatum compact).event_output_unique h ((executionDatum compact).successor_event hs)
  unfold StoredGodelWitness
  rw [storedFormulaHolds_event_iff s t h, storedFormulaUnprovable_event_iff s t h,
    ht, formulaCode_successor_iff s hs]

/-- The whole witness includes the formula code, every valuation section, its
native interpreted truth, and nonexistence of a certificate for the stored code. -/
theorem godelWitness_reproduction {compact : Bool} (s : (datum compact).State)
    (hs : (datum compact).Admissible s) (ρ : ℕ → ℕ) :
    (executionDatum compact).Event (formulaPacket s ρ godelNFormula)
      (formulaPacket ((datum compact).successor s) ρ godelNFormula) ∧
    StoredGodelWitness (formulaPacket s ρ godelNFormula) ∧
    StoredGodelWitness (formulaPacket ((datum compact).successor s) ρ godelNFormula) :=
  ⟨(formulaPacket_event_iff _ _ ρ _).2 ((datum compact).successor_event hs),
    storedGodelWitness_packet s ρ, storedGodelWitness_packet _ ρ⟩

theorem godelWitness_history {compact : Bool} (s : (datum compact).State)
    (hs : (datum compact).Admissible s) (ρ : ℕ → ℕ) (n : ℕ) :
    (executionDatum compact).Event
      ((executionDatum compact).orbit n (formulaPacket s ρ godelNFormula))
      ((executionDatum compact).orbit (n + 1) (formulaPacket s ρ godelNFormula)) ∧
    StoredGodelWitness ((executionDatum compact).orbit n (formulaPacket s ρ godelNFormula)) ∧
    (∀ j, ((executionDatum compact).orbit n (formulaPacket s ρ godelNFormula)).content (.inr (j + 1)) =
      naturalSection compact (ρ j)) := by
  refine ⟨(executionDatum compact).orbit_event ((formulaPacket_admissible_iff s ρ _).2 hs) n, ?_, ?_⟩
  · rw [orbit_formulaPacket]
    exact storedGodelWitness_packet _ ρ
  · rw [orbit_formulaPacket]
    exact fun j => formulaPacket_valuation _ ρ _ j

theorem godelWitness_four_returns {compact : Bool} (s : (datum compact).State)
    (hs : (datum compact).Admissible s) (ρ : ℕ → ℕ) :
    (executionDatum compact).orbit 4 (formulaPacket s ρ godelNFormula) =
      formulaPacket s ρ godelNFormula := formulaPacket_four_returns s hs ρ _

/-- True and unprovable stored syntax does not promote an unadmitted source. -/
theorem godelWitness_no_promotion {compact : Bool} (s : (datum compact).State)
    (hs : ¬ (datum compact).Admissible s) (ρ : ℕ → ℕ) (n : ℕ) :
    StoredGodelWitness ((executionDatum compact).orbit n (formulaPacket s ρ godelNFormula)) ∧
    ¬ (executionDatum compact).Admissible
      ((executionDatum compact).orbit n (formulaPacket s ρ godelNFormula)) := by
  constructor
  · rw [orbit_formulaPacket]
    exact storedGodelWitness_packet _ ρ
  · exact fun h => hs ((formulaPacket_orbit_admissible_iff s ρ _ n).1 h)

/-- A genuine accepted derivation also cannot change the original admission
criterion merely by being stored or interpreted in the complete carrier. -/
theorem checkedFormula_no_promotion {compact : Bool} (s : (datum compact).State)
    (hs : ¬ (datum compact).Admissible s) (ρ : ℕ → ℕ) (φ : NFormula)
    (p : ℕ) (hp : checkNProof p (encodeNFormula φ) = true) (n : ℕ) :
    StoredFormulaHolds ((executionDatum compact).orbit n (formulaPacket s ρ φ)) ∧
    ¬ (executionDatum compact).Admissible
      ((executionDatum compact).orbit n (formulaPacket s ρ φ)) := by
  constructor
  · rw [orbit_formulaPacket, storedFormulaHolds_packet_iff]
    exact checkNProof_sound_number p φ hp ρ
  · exact fun h => hs ((formulaPacket_orbit_admissible_iff s ρ φ n).1 h)

/-- This concerns the actual evaluator's returned basis, not arbitrary edits to
a state or a claimed transformation of the theory's meaning. -/
theorem godelWitness_distinct_basis_excluded {compact : Bool} (s : (datum compact).State)
    (ρ : ℕ → ℕ) (t : (executionDatum compact).State) (K : Datum.Basis)
    (hK : K ≠ (executionDatum compact).basis) :
    ¬ (executionDatum compact).Output (formulaPacket s ρ godelNFormula) (K, t) :=
  (executionDatum compact).distinct_basis_excludes_output _ t K hK

end
end Drk.Logicality.NativeArithmetic
