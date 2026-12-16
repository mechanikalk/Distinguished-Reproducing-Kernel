import ArithmeticTruth
import ArithmeticTests

/-! Exact strength of both historical interfaces in terms of an executable,
    monotone search for numerical witnesses, with no trace or proof codes. -/
set_option autoImplicit false
set_option maxHeartbeats 16000000
set_option maxRecDepth 20000
set_option genInjectivity false
namespace Concise.ConstructiveScope.ArithmeticSearch
open Drk.Logicality.NativeArithmetic Drk.Logicality.NativeEquations
open ConstructiveTreeChecker ConstructiveTraceChecker ConstructiveSoundness

/-- Markov restricted to these arithmetic calculations. -/
def WitnessMarkov : Prop :=
  ∀ (p : Plan) (ρ : Nat → Nat), (¬¬ ∃ B, p.test ρ B = true) → ∃ B, p.test ρ B = true

theorem stable_iff_witness : Stable ↔ WitnessMarkov := by
  constructor
  · intro s p ρ nn
    apply (p.search_iff ρ).mpr
    apply p.positive s
    apply s _ _ p.supported
    exact fun no => nn (fun h => no (p.sound ρ ((p.search_iff ρ).mp h)))
  intro m ρ φ hs nn
  obtain ⟨p,rfl⟩ := plan_exists hs
  apply p.sound
  apply (p.search_iff ρ).mp
  apply m
  exact fun no => nn (fun h => p.weak ρ h (fun yes => no ((p.search_iff ρ).mpr yes)))

theorem derivation_iff_witness : Derivation ↔ WitnessMarkov :=
  derivation_iff_stable.trans stable_iff_witness

theorem complete_iff_witness : Complete ↔ WitnessMarkov :=
  complete_iff_derivation.trans derivation_iff_witness

theorem complete_implies_polynomial : Complete → PolynomialMarkov :=
  fun c => polynomial_markov (complete_iff_derivation.mp c)

/-- Unrestricted Boolean Markov suffices. The reverse is only asserted for
    the fragment specified in WitnessMarkov. -/
theorem sufficient (mp : ∀ f : Nat → Bool, (¬¬ ∃ n, f n = true) → ∃ n, f n = true) :
    Complete ∧ Derivation :=
  let d := derivation_iff_witness.mpr (fun p ρ => mp (p.test ρ))
  ⟨complete_iff_derivation.mpr d,d⟩

#print axioms WitnessMarkov
#print axioms stable_iff_witness
#print axioms derivation_iff_witness
#print axioms complete_iff_witness
#print axioms complete_implies_polynomial
#print axioms sufficient
