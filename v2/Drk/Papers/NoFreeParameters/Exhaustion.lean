import Mathlib.Data.Complex.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.Tactic.NormNum

/-!
C7 restored as an explicit selection hypothesis at the author's request.

`C7` identifies the entire admitted response with the absorber subspace.
The dimension theorem separately assumes that this absorber is a COMPLEX
line and that the admitted response has the complex-hyperbolic count n - 1.
These are visible inputs, not consequences of the real vertical center.

This module does not derive C7 from DRK or C1–C6, construct a DRK branch,
or prove that all realizations lie in the complex-hyperbolic candidate class.
-/

namespace Drk.FPL.Exhaustion

variable {E : Type*} [AddCommGroup E] [Module ℂ E]

/-- Typed response data. Identification with a concrete closure response is separate. -/
structure ResponseData (E : Type*) [AddCommGroup E] [Module ℂ E] where
  admitted : Submodule ℂ E
  absorber : Submodule ℂ E
  absorber_le : absorber ≤ admitted

namespace ResponseData

/-- C7: no admitted response lies outside the absorber. -/
def C7 (R : ResponseData E) : Prop := R.admitted = R.absorber

/-- A nonzero scalar rotation cannot move a larger response into a smaller
complex channel. For that actual map, channel containment is already C7.
This tests applicability of the conditional defect lemma; it is not a DRK
realization or a counterexample to necessity from the full datum. -/
theorem scalar_containment_iff_c7 (R : ResponseData E) {c : ℂ} (hc : c ≠ 0) :
    (∀ x ∈ R.admitted, c • x ∈ R.absorber) ↔ R.C7 := by
  constructor
  · intro h
    apply le_antisymm
    · intro x hx
      have hi := R.absorber.smul_mem c⁻¹ (h x hx)
      simpa [smul_smul, hc] using hi
    · exact R.absorber_le
  · intro h x hx
    change R.admitted = R.absorber at h
    rw [h] at hx
    exact R.absorber.smul_mem c hx

/-- The complex-line input is explicit; C5's real vertical line is not substituted for it. -/
theorem response_dimension_one (R : ResponseData E) (hC7 : R.C7)
    (hcomplexLine : Module.finrank ℂ R.absorber = 1) :
    Module.finrank ℂ R.admitted = 1 := by
  change R.admitted = R.absorber at hC7
  rw [hC7]
  exact hcomplexLine

/-- Conditional dimension selection within the stated complex-response model. -/
theorem dimension_two (R : ResponseData E) {n : ℕ} (hC7 : R.C7)
    (hcomplexLine : Module.finrank ℂ R.absorber = 1)
    (hresponseCount : Module.finrank ℂ R.admitted = n - 1) : n = 2 := by
  have h := R.response_dimension_one hC7 hcomplexLine
  omega

theorem dimension_one_excluded (R : ResponseData E)
    (hcomplexLine : Module.finrank ℂ R.absorber = 1)
    (hresponseCount : Module.finrank ℂ R.admitted = 0) : ¬ R.C7 := by
  intro hC7
  have h := R.response_dimension_one hC7 hcomplexLine
  omega

theorem higher_dimensions_excluded (R : ResponseData E) {n : ℕ}
    (hn : 3 ≤ n) (hcomplexLine : Module.finrank ℂ R.absorber = 1)
    (hresponseCount : Module.finrank ℂ R.admitted = n - 1) : ¬ R.C7 := by
  intro hC7
  have h := R.dimension_two hC7 hcomplexLine hresponseCount
  omega

end ResponseData

/-- A nonempty response-only model; this is not a DRK whole-state realization. -/
def complexLineModel : ResponseData ℂ where
  admitted := ⊤
  absorber := ⊤
  absorber_le := le_rfl

theorem complexLineModel_satisfies :
    complexLineModel.C7 ∧
      Module.finrank ℂ complexLineModel.absorber = 1 ∧
      Module.finrank ℂ complexLineModel.admitted = 2 - 1 := by
  constructor
  · rfl
  · constructor
    · change Module.finrank ℂ (⊤ : Submodule ℂ ℂ) = 1
      exact (finrank_top ℂ ℂ).trans (CommSemiring.finrank_self ℂ)
    · change Module.finrank ℂ (⊤ : Submodule ℂ ℂ) = 1
      exact (finrank_top ℂ ℂ).trans (CommSemiring.finrank_self ℂ)

end Drk.FPL.Exhaustion
