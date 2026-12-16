-- Review setup: SUPPORT | unnamed instances and section setup; roles: docs/lean-review-roles.md
import Mathlib.Data.Complex.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.LinearAlgebra.LinearIndependent.Lemmas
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

section Identification

variable {𝕜 V : Type*} [Field 𝕜] [AddCommGroup V] [Module 𝕜 V]

/-- A subspace has at most one independent channel over the stated field.
Applying this to the ENTIRE evaluated response is stronger than C6's claim
about the primitive absorber. With a nonzero primitive line included, it is
equivalent to exhaustion, as `singleChannel_iff_eq` proves below. It must not
be supplied as a derived C6 bridge. -/
-- Review role: DIAGNOSTIC | Exhaustion.SingleChannel
def SingleChannel (B : Submodule 𝕜 V) : Prop :=
  ∀ u ∈ B, ∀ v ∈ B, ¬ LinearIndependent 𝕜 ![u, v]

/-- A response image strictly larger than a nonzero primitive subspace has
an independent pair: one vector in that primitive subspace and one outside.
Only one such witness is required; other directions need not cause a defect. -/
-- Review role: DIAGNOSTIC | Exhaustion.independent_pair_of_absorber_mismatch
theorem independent_pair_of_absorber_mismatch (L B : Submodule 𝕜 V)
    (hLB : L ≤ B) (hne : ∃ u ∈ L, u ≠ 0) (hmismatch : B ≠ L) :
    ∃ u ∈ L, ∃ v ∈ B, v ∉ L ∧ LinearIndependent 𝕜 ![u, v] := by
  obtain ⟨u, hu, hu0⟩ := hne
  have hout : ¬ B ≤ L := fun h => hmismatch (le_antisymm h hLB)
  change ¬ ∀ v ∈ B, v ∈ L at hout
  push Not at hout
  obtain ⟨v, hv, hvL⟩ := hout
  refine ⟨u, hu, v, hv, hvL, (LinearIndependent.pair_iff' hu0).mpr ?_⟩
  intro c hc
  exact hvL (hc ▸ L.smul_mem c hu)

/-- Identification by contradiction with one-channel evaluation. Nonzero
primitive absorption and its inclusion are separate from the single-channel
property, which applies to the actual image B. The lemma is field-generic,
so a real primitive line is not silently treated as a complex line. -/
-- Review role: ALTERNATIVE | Exhaustion.absorber_eq_of_single_channel
theorem absorber_eq_of_single_channel (L B : Submodule 𝕜 V)
    (hLB : L ≤ B) (hne : ∃ u ∈ L, u ≠ 0) (hsingle : SingleChannel B) : B = L := by
  by_contra hmismatch
  obtain ⟨u, hu, v, hv, _, hindependent⟩ :=
    independent_pair_of_absorber_mismatch L B hLB hne hmismatch
  exact hsingle u (hLB hu) v hv hindependent

/-- If the included primitive subspace is nonzero and single-channel,
requiring the whole response to be single-channel is EXACTLY requiring
exhaustion by that primitive subspace. This audits the strength of the
conditional identification premise; it does not derive it from DRK. -/
-- Review role: DIAGNOSTIC | Exhaustion.singleChannel_iff_eq
theorem singleChannel_iff_eq (L B : Submodule 𝕜 V)
    (hLB : L ≤ B) (hne : ∃ u ∈ L, u ≠ 0) (hline : SingleChannel L) :
    SingleChannel B ↔ B = L := by
  constructor
  · exact absorber_eq_of_single_channel L B hLB hne
  · intro h
    rw [h]
    exact hline

end Identification

variable {E : Type*} [AddCommGroup E] [Module ℂ E]

/-- Typed response data. Identification with a concrete closure response is separate. -/
-- Review role: MAIN | Exhaustion.ResponseData
structure ResponseData (E : Type*) [AddCommGroup E] [Module ℂ E] where
  admitted : Submodule ℂ E
  absorber : Submodule ℂ E
  absorber_le : absorber ≤ admitted

namespace ResponseData

/-- C7: no admitted response lies outside the absorber. -/
-- Review role: MAIN | Exhaustion.C7
def C7 (R : ResponseData E) : Prop := R.admitted = R.absorber

/-- The algebraic core of the established C7 return proof. An inverse
polynomial for the SAME evaluation transports absorber containment back to
every admitted response. No metric, rank, or single-channel input occurs. -/
-- Review role: MAIN | Exhaustion.c7_of_return_identity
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

/-- Construct the returned response from evaluation, rather than supplying an
independent absorber. Forward preservation of the admitted boundary response
puts the evaluated image back inside it. Equality with that image is NOT part
of the definition. Identifying this image with a paper's primitive absorber
remains a separate geometric question. -/
-- Review role: BRIDGE | Exhaustion.evaluated
def evaluated (A : Submodule ℂ E) (T : E →ₗ[ℂ] E)
    (hstable : ∀ x ∈ A, T x ∈ A) : ResponseData E where
  admitted := A
  absorber := A.map T
  absorber_le := by
    rintro _ ⟨x, hx, rfl⟩
    exact hstable x hx

/-- Containment in the evaluated absorber follows from its construction. -/
-- Review role: SUPPORT | Exhaustion.evaluated_mem
theorem evaluated_mem (A : Submodule ℂ E) (T : E →ₗ[ℂ] E)
    (hstable : ∀ x ∈ A, T x ∈ A) {x : E} (hx : x ∈ A) :
    T x ∈ (evaluated A T hstable).absorber :=
  Submodule.mem_map_of_mem hx

/-- A nonzero scalar rotation cannot move a larger response into a smaller
complex channel. For that actual map, channel containment is already C7.
This tests applicability of the conditional defect lemma; it is not a DRK
realization or a counterexample to necessity from the full datum. -/
-- Review role: DIAGNOSTIC | Exhaustion.scalar_containment_iff_c7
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
-- Review role: MAIN | Exhaustion.response_dimension_one
theorem response_dimension_one (R : ResponseData E) (hC7 : R.C7)
    (hcomplexLine : Module.finrank ℂ R.absorber = 1) :
    Module.finrank ℂ R.admitted = 1 := by
  change R.admitted = R.absorber at hC7
  rw [hC7]
  exact hcomplexLine

/-- Conditional dimension selection within the stated complex-response model. -/
-- Review role: MAIN | Exhaustion.dimension_two
theorem dimension_two (R : ResponseData E) {n : ℕ} (hC7 : R.C7)
    (hcomplexLine : Module.finrank ℂ R.absorber = 1)
    (hresponseCount : Module.finrank ℂ R.admitted = n - 1) : n = 2 := by
  have h := R.response_dimension_one hC7 hcomplexLine
  omega

-- Review role: SUPPORT | Exhaustion.dimension_one_excluded
theorem dimension_one_excluded (R : ResponseData E)
    (hcomplexLine : Module.finrank ℂ R.absorber = 1)
    (hresponseCount : Module.finrank ℂ R.admitted = 0) : ¬ R.C7 := by
  intro hC7
  have h := R.response_dimension_one hC7 hcomplexLine
  omega

-- Review role: SUPPORT | Exhaustion.higher_dimensions_excluded
theorem higher_dimensions_excluded (R : ResponseData E) {n : ℕ}
    (hn : 3 ≤ n) (hcomplexLine : Module.finrank ℂ R.absorber = 1)
    (hresponseCount : Module.finrank ℂ R.admitted = n - 1) : ¬ R.C7 := by
  intro hC7
  have h := R.dimension_two hC7 hcomplexLine hresponseCount
  omega

end ResponseData

/-- A nonempty response-only model; this is not a DRK whole-state realization. -/
-- Review role: DIAGNOSTIC | Exhaustion.complexLineModel
def complexLineModel : ResponseData ℂ where
  admitted := ⊤
  absorber := ⊤
  absorber_le := le_rfl

-- Review role: DIAGNOSTIC | Exhaustion.complexLineModel_satisfies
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
