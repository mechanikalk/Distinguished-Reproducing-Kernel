import Drk.Papers.NoFreeParameters.ArithmeticGammaFactorization

noncomputable section
open Drk.FPL.ArithmeticGammaFactorization

#print axioms archimedean_factorization
#print axioms reflectionRatio_mul
#print axioms reflection_factorization
#print axioms criticalLine_neg
#print axioms reflectionRatio_reversal
#print axioms gammaR_critical_ne_zero
#print axioms odd_critical_ne_zero
#print axioms gaussian_critical_ne_zero
#print axioms critical_reflectionRatio_reversal
#print axioms gammaPhase_ne_zero
#print axioms gammaPhase_reversal
#print axioms gammaPhase_recurrence
#print axioms gamma_ratio_duplication_product
#print axioms gamma_ratio_duplication
#print axioms gammaPhase_duplication
#print axioms degree_three_duplication
#print axioms degree_three_rescaled
#print axioms gammaR_ratio
#print axioms riemann_reflection_formula
#print axioms odd_reflection_formula
#print axioms gaussian_reflection_formula
#print axioms gaussian_reflection_gamma_product
#print axioms degree_three_eq_corrected_gaussian

-- The geometric comparison contains the whole even/odd product, with no
-- assumption that a Hilbert-space sector extracts either scalar factor.
example (t : ℝ) :
    gammaPhase (3 / 2) (2 * t) = degreeThreeCorrection t *
      (reflectionRatio Complex.Gammaℝ (criticalLine t) *
        reflectionRatio oddConductorFourFactor (criticalLine t)) := by
  rw [degree_three_eq_corrected_gaussian, reflection_factorization]

-- The actual odd completion factor supplies the hypotheses for reversal.
example (t : ℝ) :
    reflectionRatio oddConductorFourFactor (criticalLine t) *
      reflectionRatio oddConductorFourFactor (criticalLine (-t)) = 1 :=
  critical_reflectionRatio_reversal oddConductorFourFactor t odd_critical_ne_zero
