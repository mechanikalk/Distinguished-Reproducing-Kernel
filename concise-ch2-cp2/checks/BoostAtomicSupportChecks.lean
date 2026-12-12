import Drk.Papers.NoFreeParameters.BoostAtomicSupport

open MeasureTheory
open Drk.FPL.BoostAtomicSupport

-- The natural Mellin representation uses Lebesgue measure and is atomless.
example (f : ℝ → ℂ) (eigenvalue : ℝ)
    (heigen : ∀ᵐ (x : ℝ) ∂volume, (x : ℂ) * f x = (eigenvalue : ℂ) * f x) :
    f =ᵐ[volume] 0 :=
  ae_zero_of_frequency_eigenvalue volume f eigenvalue heigen

-- A prescribed countable set of frequencies cannot carry a nonzero vector
-- without changing the measure or the representation.
example (f : ℝ → ℂ) (frequencies : ℕ → ℝ)
    (hsupport : ∀ᵐ (x : ℝ) ∂volume, x ∉ Set.range frequencies → f x = 0) :
    f =ᵐ[volume] 0 :=
  ae_zero_of_countable_support volume f _ (Set.countable_range frequencies) hsupport

-- A single nonzero-time recurrence already annihilates this multiplier sector.
example (f : ℝ → ℂ)
    (hperiod : ∀ᵐ (x : ℝ) ∂volume,
      Complex.exp ((x : ℂ) * Complex.I) * f x = f x) :
    f =ᵐ[volume] 0 := by
  apply ae_zero_of_boost_period volume f 1 one_ne_zero
  simpa using hperiod

#print axioms ae_zero_of_countable_support
#print axioms noAtoms_of_absolutelyContinuous
#print axioms ae_zero_of_countable_multiplier_fixed_set
#print axioms ae_zero_of_frequency_eigenvalue
#print axioms exp_frequency_eq_one_iff
#print axioms countable_exp_frequency_fixed_set
#print axioms ae_zero_of_boost_period
#print axioms ae_zero_of_boost_period_of_absolutelyContinuous
