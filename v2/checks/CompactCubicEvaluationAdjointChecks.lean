import Drk.Papers.NoFreeParameters.CompactCubicEvaluationAdjoint
import Drk.Papers.NoFreeParameters.ReproductiveAdjointCovariance

noncomputable section
set_option backward.isDefEq.respectTransparency false
open Drk.FPL.CompactCubicEvaluationAdjoint Drk.FPL.CompactCubicSections
open Drk.FPL.CompactCubicEvaluationCommutant Drk.FPL.CompactCubicKernelLift
open Drk.FPL.CompactCubicQuotientMetric Drk.FPL.KernelJetCarrier
open scoped InnerProductSpace

-- The feature adjoint reproduces the exact existing evaluation on every
-- coefficient combination in the derived full ten-dimensional carrier.
example (z : Vec) (c : Fin 10 → ℂ) :
    evaluation z (feature c) = synthesis c z := feature_reproducing z c

-- The scalar quadratic is the original evaluation norm, retaining arbitrary
-- complex values rather than selecting just their real component.
example (z : Vec) (f : sectionSpace) :
    inner ℂ (carrierFeature f) (featureEnergy z (carrierFeature f)) =
      (Complex.normSq ((f : Vec → ℂ) z) : ℂ) := by
  rw [featureEnergy_inner, evaluation_section, Complex.normSq_eq_norm_sq]

-- The local Gram is not generally an orthogonal projection. Its coherent
-- eigenvalue is the calculated literal kernel diagonal, here 125/64.
example : featureEnergy ![(1 / 2 : ℂ), 0] (kernelFeature ![(1 / 2 : ℂ), 0]) =
    (125 / 64 : ℂ) • kernelFeature ![(1 / 2 : ℂ), 0] := by
  rw [featureEnergy_apply]
  change inner ℂ (feature (kernelCoefficients ![(1 / 2 : ℂ), 0]))
    (feature (kernelCoefficients ![(1 / 2 : ℂ), 0])) • _ = _
  rw [feature_kernel_gram]
  norm_num [kernel, overlap, Fin.sum_univ_two, map_ofNat]

-- An actual nonzero coordinate section is in the origin evaluation radical.
-- This does not erase it from the full carrier.
example : energy 0 (coordinateEquiv (Pi.single 1 1)) = 0 ∧
    coordinateEquiv (Pi.single 1 1) ≠ 0 := by
  constructor
  · rw [energy_zero_iff]
    change synthesis (Pi.single 1 1) 0 = 0
    classical
    rw [synthesis_apply, Finset.sum_eq_single (1 : Fin 10)]
    · norm_num [monomial, firstDegree, secondDegree]
    · intro j _ hj
      simp [Pi.single_eq_of_ne hj]
    · simp
  · intro h
    have hz := congrArg coordinateEquiv.symm h
    have he : (Pi.single 1 1 : Fin 10 → ℂ) = 0 := by
      simpa only [LinearEquiv.symm_apply_apply, map_zero] using hz
    have hi := congrFun he (1 : Fin 10)
    norm_num at hi

-- The origin's actual constant kernel section is not in that radical.
example : energy 0 (kernelVector 0) ≠ 0 := by
  rw [ne_eq, energy_zero_iff]
  norm_num [kernelVector, kernelSection, kernel, overlap]

local instance : InnerProductSpace ℝ (EuclideanSpace ℂ (Fin 10)) :=
  InnerProductSpace.rclikeToReal ℂ _

-- The real-Hilbert adjoint API receives exactly the same energy family.
-- Its target is the real plane C with the original norm, not a scalar axis.
example (z : Vec) :
    Drk.FPL.ReproductiveAdjointCovariance.gram ((evaluation z).restrictScalars ℝ) =
      (featureEnergy z).restrictScalars ℝ := (featureEnergy_real_gram z).symm

#print axioms carrier_kernel
#print axioms evaluation_section
#print axioms featureEnergy_apply
#print axioms featureEnergy_eq_adjoint
#print axioms featureEnergy_self_adjoint
#print axioms featureEnergy_inner
#print axioms featureEnergy_nonnegative
#print axioms featureEnergy_ker
#print axioms energy_zero_iff
#print axioms evaluation_real_adjoint
#print axioms featureEnergy_real_gram
