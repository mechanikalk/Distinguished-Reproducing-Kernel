import Drk.Papers.Logicality.UniformQuantifiedProofTrace

/-! Semantic incompleteness of the explicitly defined quantified calculus.
The sentence is closed, true, and has no accepted NProof; its negation also has
no accepted NProof. The argument uses the exact checker graph, diagonalization,
and proved soundness. It does not inspect the sentence's constructor tag, assume
consistency, or identify this calculus with the paper's intended internal theory.
Internal derivability of representation lemmas is a separate question. -/

namespace Drk.Logicality.NativeArithmetic

open NativeEquations

/-- The only free input is the proposed sentence code in register 1. -/
def unprovableNFormula : NFormula := .neg (.existsReg 0 uniformNProofTraceFormula)

def godelNFormula : NFormula := diagonalFixedPoint unprovableNFormula

theorem number_unprovableNFormula (ρ : ℕ → ℕ) :
    numberFormula ρ unprovableNFormula ↔ ¬ ∃ p, checkNProof p (ρ 1) = true := by
  simp only [unprovableNFormula, numberFormula, number_uniformNProofTraceFormula]
  simp

/-- Both register updates in the general diagonal theorem are retained until
the actual checker-graph equivalence discharges their effects. -/
theorem number_godelNFormula_iff (ρ : ℕ → ℕ) :
    numberFormula ρ godelNFormula ↔
      ¬ ∃ p, checkNProof p (encodeNFormula godelNFormula) = true := by
  unfold godelNFormula
  rw [number_diagonalFixedPoint, number_unprovableNFormula]
  simp only [Function.update_self]

/-- No coding tags or constructor exclusions occur in this proof. -/
-- Review role: MAIN | Logicality.NativeArithmetic.godelNFormula_unprovable
theorem godelNFormula_unprovable :
    ¬ ∃ p, checkNProof p (encodeNFormula godelNFormula) = true := by
  rintro ⟨p, hp⟩
  have htrue := checkNProof_sound_number p godelNFormula hp (fun _ => 0)
  exact ((number_godelNFormula_iff (fun _ => 0)).1 htrue) ⟨p, hp⟩

theorem godelNFormula_true (ρ : ℕ → ℕ) : numberFormula ρ godelNFormula :=
  (number_godelNFormula_iff ρ).2 godelNFormula_unprovable

theorem godelNFormula_neg_unprovable :
    ¬ ∃ p, checkNProof p (encodeNFormula (.neg godelNFormula)) = true := by
  rintro ⟨p, hp⟩
  exact checkNProof_sound_number p (.neg godelNFormula) hp (fun _ => 0)
    (godelNFormula_true (fun _ => 0))

theorem godelNFormula_no_inference (p : NProof) : inferNProof p ≠ some godelNFormula := by
  intro hp
  exact godelNFormula_unprovable ⟨encodeNProof p, (checkNProof_encode p _).2 hp⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
theorem formulaRegisters_uniformNProofTraceFormula :
    formulaRegisters uniformNProofTraceFormula = {0, 1} := by
  decide

theorem formulaRegisters_unprovableNFormula : formulaRegisters unprovableNFormula = {1} := by
  simp [unprovableNFormula, formulaRegisters, formulaRegisters_uniformNProofTraceFormula]

theorem godelNFormula_closed : formulaRegisters godelNFormula = ∅ := by
  apply diagonalFixedPoint_closed
  rw [formulaRegisters_unprovableNFormula]

theorem native_godelNFormula {compact : Bool} (s : (datum compact).State) (ρ : ℕ → ℕ) :
    NativeFormula (prepareRegisters s ρ) godelNFormula :=
  (nativeFormula_prepare s ρ _).2 (godelNFormula_true ρ)

/-- For every admitted source state, the native true sentence has the existing
whole reproductive event. Admission is the original source condition. -/
theorem native_godelNFormula_reproduction {compact : Bool} (s : (datum compact).State)
    (hs : (datum compact).Admissible s) (ρ : ℕ → ℕ) :
    (executionDatum compact).Event (prepareRegisters s ρ)
      (prepareRegisters ((datum compact).successor s) ρ) ∧
    NativeFormula (prepareRegisters s ρ) godelNFormula ∧
    NativeFormula (prepareRegisters ((datum compact).successor s) ρ) godelNFormula :=
  preparedFormula_reproduction s hs ρ _ (godelNFormula_true ρ)

end Drk.Logicality.NativeArithmetic
