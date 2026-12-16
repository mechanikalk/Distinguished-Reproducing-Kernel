import Drk.Papers.NoFreeParameters.CompactEvaluationTraceBalance

noncomputable section
open Drk.FPL.CompactEvaluationTraceBalance MeasureTheory
open scoped BigOperators

-- Complex entries use their actual squared norm, not a real-part contraction.
example : columnEnergy (!![1, Complex.I, 0; 0, 1, 1] : Matrix (Fin 2) (Fin 3) ℂ) 1 = 2 := by
  norm_num [columnEnergy, Fin.sum_univ_two]

-- The rectangular matrix has the same total row and column energy.
example : (∑ i, rowEnergy
    (!![1, Complex.I, 0; 0, 1, 1] : Matrix (Fin 2) (Fin 3) ℂ) i) = 4 := by
  norm_num [rowEnergy, Fin.sum_univ_succ]

variable {X : Type*} [MeasurableSpace X]

-- No finrank or scalar-line premise is required for the actual adjoint endpoint.
example (μ : Measure X) (E : X → Matrix (Fin 6) (Fin 20) ℂ) (D : X → ℝ)
    (hint : ∀ j, Integrable (fun x => RCLike.re
      (((E x).conjTranspose * E x) j j)) μ)
    (hreturn : ∀ j, ∫ x, RCLike.re (((E x).conjTranspose * E x) j j) ∂μ = 1)
    (hdiagonal : ∀ x, E x * (E x).conjTranspose = (D x : ℂ) • 1)
    (hD : ∫ x, D x ∂μ = 5) : False := by
  have h := dimension_eq_of_adjoint_return μ E D hint hreturn hdiagonal
  rw [hD] at h
  norm_num at h

-- Same carrier, same diagonal, and same measure leave no mixed-rank escape.
example (μ : Measure X) (E : X → Matrix (Fin 6) (Fin 20) ℝ) (D : X → ℝ)
    (hint : ∀ j, Integrable (fun x => columnEnergy (E x) j) μ)
    (hreturn : ∀ j, ∫ x, columnEnergy (E x) j ∂μ = 1)
    (hdiagonal : ∀ x i, rowEnergy (E x) i = D x)
    (hD : ∫ x, D x ∂μ = 5) : False :=
  no_mixed_six_return μ E D hint hreturn hdiagonal hD

-- Keeping the radial density but allowing a common bound gives three halves.
example (μ : Measure X) (E : X → Matrix (Fin 6) (Fin 20) ℂ) (D : X → ℝ) (c : ℝ)
    (hint : ∀ j, Integrable (fun x => columnEnergy (E x) j) μ)
    (hbound : ∀ j, ∫ x, columnEnergy (E x) j ∂μ = c)
    (hdiagonal : ∀ x i, rowEnergy (E x) i = D x)
    (hD : ∫ x, D x ∂μ = 5) : c = 3 / 2 :=
  mixed_frame_bound μ E D c hint hbound hdiagonal hD

-- Realifying BOTH carrier and fiber preserves exactly the same discrepancy.
example (μ : Measure X) (E : X → Matrix (Fin 12) (Fin 40) ℝ) (D : X → ℝ) (c : ℝ)
    (hint : ∀ j, Integrable (fun x => columnEnergy (E x) j) μ)
    (hbound : ∀ j, ∫ x, columnEnergy (E x) j ∂μ = c)
    (hdiagonal : ∀ x i, rowEnergy (E x) i = D x)
    (hD : ∫ x, D x ∂μ = 5) : c = 3 / 2 := by
  have h := frame_bound_balance μ E D c hint hbound hdiagonal
  rw [hD] at h
  norm_num at h ⊢
  linarith

-- The pure rank-four normalization is consistent with exact reproduction.
example (μ : Measure X) (E : X → Matrix (Fin 4) (Fin 20) ℂ) (D : X → ℝ) (c : ℝ)
    (hint : ∀ j, Integrable (fun x => columnEnergy (E x) j) μ)
    (hbound : ∀ j, ∫ x, columnEnergy (E x) j ∂μ = c)
    (hdiagonal : ∀ x i, rowEnergy (E x) i = D x)
    (hD : ∫ x, D x ∂μ = 5) : c = 1 := by
  have h := frame_bound_balance μ E D c hint hbound hdiagonal
  rw [hD] at h
  norm_num at h ⊢
  linarith

-- Exact reproduction would require a different integral, rather than
-- refuting the existence of all possible mixed-sector normalizations.
example (μ : Measure X) (E : X → Matrix (Fin 6) (Fin 20) ℂ) (D : X → ℝ)
    (hint : ∀ j, Integrable (fun x => columnEnergy (E x) j) μ)
    (hreturn : ∀ j, ∫ x, columnEnergy (E x) j ∂μ = 1)
    (hdiagonal : ∀ x i, rowEnergy (E x) i = D x) :
    (∫ x, D x ∂μ) = 10 / 3 :=
  mixed_required_diagonal_mass μ E D hint hreturn hdiagonal

#print axioms columnEnergy_eq_gram
#print axioms rowEnergy_eq_kernel
#print axioms energy_sum_eq
#print axioms dimension_eq_integrated_diagonal
#print axioms dimension_eq_of_adjoint_return
#print axioms value_dimension_four
#print axioms no_mixed_six_return
#print axioms frame_bound_balance
#print axioms mixed_frame_bound
#print axioms mixed_required_diagonal_mass
