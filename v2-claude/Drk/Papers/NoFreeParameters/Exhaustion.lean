import Mathlib.Data.Complex.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.LinearAlgebra.LinearIndependent.Lemmas
import Mathlib.Tactic.NormNum

/-!
The response interface on which the paper's C7 is stated.

`C7` identifies the entire admitted response with the absorber subspace. The
dimension theorem separately assumes that this absorber is a COMPLEX line and
that the admitted response has the complex-hyperbolic count `n − 1`. These
are visible inputs, not consequences of anything proved here.

`scalar_containment_iff_c7` records why "the return maps the response into
the absorber" cannot serve as an independent premise: for the transports in
use it is C7 itself.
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

/-- An inverse polynomial for the same evaluation transports absorber
containment back to every admitted response. No metric or rank input occurs.
The containment hypothesis carries all the content (see `scalar_containment_iff_c7`). -/
theorem c7_of_return_identity (R : ResponseData E) (T : E → E) (c : ℂ)
    (hinverse : ∀ v, c • T v - T (T v) = v)
    (hchannel : ∀ v ∈ R.admitted, T v ∈ R.absorber) : R.C7 := by
  apply le_antisymm
  · intro v hv
    have hTv := hchannel v hv
    have hTTv := hchannel (T v) (R.absorber_le hTv)
    rw [← hinverse v]
    exact R.absorber.sub_mem (R.absorber.smul_mem _ hTv) hTTv
  · exact R.absorber_le

/-- For a nonzero scalar transport, channel containment is already C7. -/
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

/-- The complex-line input is explicit; a real vertical line is not substituted for it. -/
theorem response_dimension_one (R : ResponseData E) (hC7 : R.C7)
    (hcomplexLine : Module.finrank ℂ R.absorber = 1) :
    Module.finrank ℂ R.admitted = 1 := by
  change R.admitted = R.absorber at hC7
  rw [hC7]
  exact hcomplexLine

/-- The paper's "Dimension Two": C7, complex line, count `n − 1` give `n = 2`. -/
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
