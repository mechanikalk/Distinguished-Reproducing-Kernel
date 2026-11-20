import HilbertPolya.DiagonalDirichletBridge
import Mathlib.Analysis.Complex.Polynomial.Basic

/-!
Reflection-invariant scalar readouts descend uniquely to the Casimir
coordinate. This is an exact function-level statement: no analyticity,
Taylor expansion, product over zeros or positive energy is inferred.
-/

noncomputable section
namespace HilbertPolya.CompletedCasimirDescent

open HilbertPolya.ResponseJet
open HilbertPolya.DiagonalDirichletBridge

/-- The two points of a Casimir fiber are related by reflection. -/
theorem casimir_eq_iff (z w : ℂ) :
    casimir z = casimir w ↔ z = w ∨ z = 1 - w := by
  constructor
  · intro h
    have hp : (z - w) * (z + w - 1) = 0 := by
      dsimp [casimir] at h
      linear_combination h / 4
    rcases mul_eq_zero.mp hp with he | he
    · exact Or.inl (sub_eq_zero.mp he)
    · right
      linear_combination he
  · rintro (h | h)
    · rw [h]
    · rw [h]
      dsimp [casimir]
      ring

/-- Every complex number has a preimage under the Casimir polynomial. -/
theorem casimir_surjective : Function.Surjective casimir := by
  intro μ
  obtain ⟨r, hr⟩ := IsAlgClosed.exists_pow_nat_eq (μ + 1) (by norm_num : 0 < 2)
  refine ⟨(1 + r) / 2, ?_⟩
  dsimp [casimir]
  linear_combination hr

private def casimirSection (μ : ℂ) : ℂ :=
  Classical.choose (casimir_surjective μ)

private theorem casimirSection_spec (μ : ℂ) : casimir (casimirSection μ) = μ :=
  Classical.choose_spec (casimir_surjective μ)

/-- Reflection invariance is exactly constancy on the fibers. -/
theorem fiber_constancy_of_reflection (Xi : ℂ → ℂ)
    (href : ∀ z, Xi (1 - z) = Xi z) (z w : ℂ)
    (h : casimir z = casimir w) : Xi z = Xi w := by
  rcases (casimir_eq_iff z w).mp h with he | he
  · rw [he]
  · rw [he, href]

/-- A representative-based formula; fiber constancy makes it independent
of the choice when the readout is reflection invariant. -/
def casimirReadout (Xi : ℂ → ℂ) (μ : ℂ) : ℂ := Xi (casimirSection μ)

theorem casimirReadout_factorization (Xi : ℂ → ℂ)
    (href : ∀ z, Xi (1 - z) = Xi z) (z : ℂ) :
    casimirReadout Xi (casimir z) = Xi z := by
  exact fiber_constancy_of_reflection Xi href _ z (casimirSection_spec (casimir z))

theorem casimirReadout_unique (Xi F : ℂ → ℂ)
    (hF : ∀ z, F (casimir z) = Xi z) : F = casimirReadout Xi := by
  funext μ
  have h := hF (casimirSection μ)
  simpa only [casimirSection_spec, casimirReadout] using h

/-- Reflection alone is sufficient and necessary for unique function-level
factorization. It supplies no recurrence or spectral positivity condition. -/
theorem reflection_iff_unique_casimir_factorization (Xi : ℂ → ℂ) :
    (∀ z, Xi (1 - z) = Xi z) ↔ ∃! F : ℂ → ℂ, ∀ z, F (casimir z) = Xi z := by
  constructor
  · intro h
    refine ⟨casimirReadout Xi, casimirReadout_factorization Xi h, ?_⟩
    intro F hF
    exact casimirReadout_unique Xi F hF
  · rintro ⟨F, hF, _⟩ z
    rw [← hF (1 - z), ← hF z]
    congr 1
    dsimp [casimir]
    ring

theorem completedReadout_casimir_factorization {Xi : ℂ → ℂ}
    (hXi : CompletedReadout Xi) (z : ℂ) :
    casimirReadout Xi (casimir z) = Xi z :=
  casimirReadout_factorization Xi hXi.functional z

theorem completedReadout_casimir_conjugate {Xi : ℂ → ℂ}
    (hXi : CompletedReadout Xi) (μ : ℂ) :
    casimirReadout Xi (star μ) = star (casimirReadout Xi μ) := by
  obtain ⟨z, rfl⟩ := casimir_surjective μ
  have hc : casimir (star z) = star (casimir z) := by
    simp [casimir]
  rw [← hc, completedReadout_casimir_factorization hXi,
    completedReadout_casimir_factorization hXi, hXi.conjugate]

/-- Normalization must come from the supplied readout; descent preserves it. -/
theorem completedReadout_casimir_zero {Xi : ℂ → ℂ}
    (hXi : CompletedReadout Xi) : casimirReadout Xi 0 = Xi 0 := by
  simpa only [casimir, mul_zero, zero_mul] using
    completedReadout_casimir_factorization hXi 0

/-- Completion symmetries and normalization alone impose no critical-line
condition: this concrete readout has its zero at `z = 2`. -/
theorem completedReadout_normalized_offline_example :
    ∃ Xi : ℂ → ℂ, CompletedReadout Xi ∧ Xi 0 = 1 ∧ Xi 2 = 0 ∧
      (2 : ℂ).re ≠ 1 / 2 := by
  refine ⟨fun z => 1 - casimir z / 8, ?_, ?_, ?_, ?_⟩
  · constructor
    · intro z
      dsimp [casimir]
      ring
    · intro z
      simp [casimir]
  · norm_num [casimir]
  · norm_num [casimir]
  · norm_num

end HilbertPolya.CompletedCasimirDescent
