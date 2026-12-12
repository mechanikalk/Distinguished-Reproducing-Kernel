import Drk.Papers.NoFreeParameters.EvaluationNullspaceTransport

noncomputable section
set_option backward.isDefEq.respectTransparency false
open Drk.FPL.EvaluationNullspaceTransport Drk.FPL.ReproductiveAdjointCovariance
open scoped InnerProductSpace

-- Real evaluations differing by the actual scale 2 have the same radical,
-- but their unnormalized Gram operators differ by 4. The ratio is derived.
example (v : ℝ) :
    gram (ContinuousLinearMap.id ℝ ℝ) v =
      (1 / 4 : ℝ) • gram ((2 : ℝ) • ContinuousLinearMap.id ℝ ℝ) v := by
  exact energy_transport_of_nullspace
    (ContinuousLinearMap.id ℝ ℝ) ((2 : ℝ) • ContinuousLinearMap.id ℝ ℝ)
    (LinearIsometryEquiv.refl ℝ ℝ) 1 4 (by norm_num) (by norm_num)
    (by simp)
    (by
      rw [map_smul]
      apply ContinuousLinearMap.ext
      intro w
      norm_num
      ring)
    (by intro w; simp) v

-- A single orientation-reversing REAL isometry can preserve all these
-- scalar evaluation fibers. The lemma does not smuggle in complex linearity.
example (v : ℂ) :
    Complex.conjLIE (gram (ContinuousLinearMap.id ℝ ℂ) v) =
      gram (ContinuousLinearMap.id ℝ ℂ) (Complex.conjLIE v) ∧
    Complex.conjLIE (Complex.I * 1) ≠ Complex.I * Complex.conjLIE 1 := by
  constructor
  · have h := energy_transport_of_nullspace
      (ContinuousLinearMap.id ℝ ℂ) (ContinuousLinearMap.id ℝ ℂ)
      Complex.conjLIE 1 1 one_ne_zero one_ne_zero
      (by simp) (by simp) (by intro w; simp) v
    simpa using h
  · intro h
    have hi := congrArg Complex.im h
    norm_num at hi

-- Zero evaluations cannot meet the nonzero value-side Gram condition.
-- Thus a zero local response does not silently activate normalization.
example (d : ℝ) (hd : d ≠ 0) :
    ¬ (0 : ℝ →L[ℝ] ℝ).comp (0 : ℝ →L[ℝ] ℝ).adjoint =
      d • ContinuousLinearMap.id ℝ ℝ := by
  intro h
  have he := congrArg (fun A : ℝ →L[ℝ] ℝ => A 1) h
  exact hd (by simpa using he.symm)

section RKHS
variable {H X : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] [RKHS ℂ H X ℂ]
local instance : InnerProductSpace ℝ H := InnerProductSpace.rclikeToReal ℂ H

-- Equal calculated kernel diagonals turn fiber transport into exact energy
-- covariance, without a prescribed scalar action on each evaluation value.
example (U : H ≃ₗᵢ[ℝ] H) (x y : X)
    (hx : RKHS.kerFun H x 1 ≠ 0) (hy : RKHS.kerFun H y 1 ≠ 0)
    (hdiag : ‖RKHS.kerFun H x 1‖ = ‖RKHS.kerFun H y 1‖)
    (hnull : ∀ f : H, f x = 0 ↔ (U f) y = 0) (f : H) :
    U (Drk.FPL.KernelEvaluationCommutant.energy x f) =
      Drk.FPL.KernelEvaluationCommutant.energy y (U f) := by
  have h := rkhs_energy_of_fibers U x y hx hy hnull f
  rw [hdiag, div_self (pow_ne_zero 2 (norm_ne_zero_iff.mpr hy)), one_smul] at h
  exact h
end RKHS

#print axioms normalizedEnergy_eq_of_nullspace
#print axioms energy_transport_of_nullspace
#print axioms realEvaluation_adjoint
#print axioms realEvaluation_coisometry
#print axioms realEvaluation_gram
#print axioms rkhs_energy_of_fibers
