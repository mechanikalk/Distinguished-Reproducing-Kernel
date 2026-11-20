-- Review setup: SUPPORT | unnamed instances and section setup; roles: docs/lean-review-roles.md
import Drk.Papers.NoFreeParameters.QuaternionicDualJetPositiveControl

/-! These are local finite evaluation controls, not a compact bundle or a
point-sampling measure realization. Quaternionic values are retained. -/

noncomputable section
open Drk.FPL Quaternion
open QuaternionicDualJetPositiveControl
open scoped RealInnerProductSpace BigOperators

-- The computed operator contraction acts on a genuinely noncommuting value.
example : evaluation (1 : ℍ)
    ((evaluation (⟨0, 1, 0, 0⟩ : ℍ)).adjoint (⟨0, 0, 1, 0⟩ : ℍ)) =
      (⟨0, 0, 0, 1⟩ : ℍ) := by
  rw [evaluation_contraction]
  ext <;> norm_num [coefficient]

-- Opposite phase signs occur with the same zero off-diagonal real metric.
example : coefficient (1 : ℍ) (⟨0, 1, 0, 0⟩ : ℍ) = (⟨0, 1, 0, 0⟩ : ℍ) ∧
    QuaternionicHardyMixedJet.mixedForm (1 : ℍ) (⟨0, 1, 0, 0⟩ : ℍ) =
      (⟨0, -1, 0, 0⟩ : ℍ) := by
  constructor <;> ext <;> norm_num [coefficient, QuaternionicHardyMixedJet.mixedForm]

example (u w : ℍ) : evaluation u ((evaluation u).adjoint w) =
    (3 * normSq u) • w := by
  rw [evaluation_contraction, coefficient_diagonal, Quaternion.coe_mul_eq_smul]

-- The two-label Gram is strictly positive for these quaternionic coefficients.
example :
    ‖insertion (1 : ℍ) (1 : ℍ) +
      insertion (⟨0, 1, 0, 0⟩ : ℍ) (⟨0, 1, 0, 0⟩ : ℍ)‖ ^ 2 = 4 := by
  have h := finite_gram_identity
    (![1, ⟨0, 1, 0, 0⟩] : Fin 2 → ℍ)
    (![1, ⟨0, 1, 0, 0⟩] : Fin 2 → ℍ)
  norm_num [Fin.sum_univ_two, coefficient, Quaternion.inner_def] at h
  exact h.symm

example : coefficient (⟨0, 1, 0, 0⟩ : ℍ) (⟨0, 0, 1, 0⟩ : ℍ) =
      (⟨0, 0, 0, -1⟩ : ℍ) := by
  ext <;> norm_num [coefficient]

-- There is no restriction to real coefficients or a chosen complex slice.
example (u w : Fin 3 → ℍ) :
    0 ≤ ∑ i, ∑ j, inner ℝ (w i) (coefficient (u i) (u j) * w j) :=
  finite_gram_nonnegative u w

example (v : ℍ) : coefficient 0 v = 0 ∧ coefficient v 0 = 0 := by
  simp [coefficient]

#print axioms Drk.FPL.QuaternionicDualJetPositiveControl.evaluation_adjoint
#print axioms Drk.FPL.QuaternionicDualJetPositiveControl.evaluation_contraction
#print axioms Drk.FPL.QuaternionicDualJetPositiveControl.coefficient_diagonal
#print axioms Drk.FPL.QuaternionicDualJetPositiveControl.coefficient_dual
#print axioms Drk.FPL.QuaternionicDualJetPositiveControl.real_coefficient
#print axioms Drk.FPL.QuaternionicDualJetPositiveControl.same_real_metric
#print axioms Drk.FPL.QuaternionicDualJetPositiveControl.finite_gram_identity
#print axioms Drk.FPL.QuaternionicDualJetPositiveControl.finite_gram_nonnegative
