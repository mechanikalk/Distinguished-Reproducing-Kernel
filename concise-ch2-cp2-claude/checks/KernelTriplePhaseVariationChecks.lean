import Drk.Papers.NoFreeParameters.KernelTriplePhaseVariation
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Inv

noncomputable section
open Drk.FPL.KernelTriplePhase Drk.FPL.KernelTriplePhaseVariation

-- An ordinary even readout has a zero derivative, as the positive endpoint
-- should allow. The theorem does not reject nonconstant quadratic response.
example : HasDerivAt (fun t : ℝ => t ^ 2) 0 0 := by
  simpa using (hasDerivAt_id (0 : ℝ)).pow 2

example (ω : ℝ) (h : HasDerivAt (fun t : ℝ => t ^ 2) ω 0) : ω = 0 := by
  exact derivative_zero_of_even _ ω (by intro t; ring) h

-- A nonzero odd first variation cannot also satisfy the evenness forced by
-- the square. This tests derivative uniqueness at the single base point.
example (h : ∀ t : ℝ, (-t) = t) : False := by
  have hz := derivative_zero_of_even (fun t : ℝ => t) 1 h (hasDerivAt_id 0)
  norm_num at hz

private def affineKernel (z w : ℂ) : ℂ := 1 + z * star w
private def readout (t : ℝ) : ℝ := -t / (2 * (1 + t ^ 2))

private theorem triple_readout (t : ℝ) :
    (normalizedTriple affineKernel 0 1 (Complex.I * (t : ℂ))).im = readout t := by
  have hd : affineKernel (Complex.I * (t : ℂ)) (Complex.I * (t : ℂ)) =
      ((1 + t ^ 2 : ℝ) : ℂ) := by
    simp only [affineKernel, star_mul, Complex.star_def, Complex.conj_I,
      Complex.conj_ofReal, Complex.ofReal_add, Complex.ofReal_one, Complex.ofReal_pow]
    ring_nf
    simp
  unfold normalizedTriple triple
  rw [hd]
  have hn : affineKernel 0 1 * affineKernel 1 (Complex.I * (t : ℂ)) *
      affineKernel (Complex.I * (t : ℂ)) 0 = 1 - Complex.I * (t : ℂ) := by
    simp [affineKernel, sub_eq_add_neg]
  rw [hn]
  have hb : affineKernel 0 0 * affineKernel 1 1 * ((1 + t ^ 2 : ℝ) : ℂ) =
      ((2 * (1 + t ^ 2) : ℝ) : ℂ) := by
    norm_num [affineKernel, Complex.ofReal_mul, Complex.ofReal_add, Complex.ofReal_pow]
  rw [hb, Complex.div_ofReal_im]
  simp [readout]

private theorem readout_derivative : HasDerivAt readout (-1 / 2) 0 := by
  have h := ((hasDerivAt_id (0 : ℝ)).neg).div
    ((hasDerivAt_const (0 : ℝ) (2 : ℝ)).mul
      ((hasDerivAt_const (0 : ℝ) (1 : ℝ)).add ((hasDerivAt_id (0 : ℝ)).pow 2)))
    (by norm_num)
  change HasDerivAt readout _ _ at h
  norm_num at h
  simpa only [neg_div] using h

-- A fully calculated two-dimensional Gram kernel supplies a nonzero phase
-- derivative. No compact cubic kernel or geometric field-selection premise
-- is used in this test of the abstract endpoint.
example : HasDerivAt
    (fun t : ℝ => (normalizedTriple affineKernel 0 1 (Complex.I * (t : ℂ))).im)
    (-1 / 2) 0 := by
  have heq : (fun t : ℝ => (normalizedTriple affineKernel 0 1 (Complex.I * (t : ℂ))).im) =
      readout := funext triple_readout
  rw [heq]
  exact readout_derivative

-- A hypothesized square that reverses the calculated phase curve cannot
-- have either weighted scalar transport category for this SAME kernel.
example (f : ℂ → ℂ) (a : ℂ → ℂ) (ha : ∀ z, a z ≠ 0)
    (htransport : (∀ x y, affineKernel (f x) (f y) = a x * star (a y) * affineKernel x y) ∨
      (∀ x y, affineKernel (f x) (f y) = a x * star (a y) * star (affineKernel x y)))
    (h0 : f (f 0) = 0) (h1 : f (f 1) = 1)
    (hcurve : ∀ t : ℝ, f (f (Complex.I * (t : ℂ))) = Complex.I * ((-t : ℝ) : ℂ)) : False := by
  exact no_nonzero_identified_variation affineKernel f a ha htransport 0 1
    (fun t : ℝ => Complex.I * (t : ℂ)) h0 h1 hcurve readout triple_readout
    (-1 / 2) readout_derivative (by norm_num)

-- Constant kernels admit reversed curves with zero phase derivative. This
-- keeps the genuinely necessary nonzero-response premise visible.
example (x y : ℝ) : HasDerivAt
    (fun t : ℝ => (normalizedTriple (fun _ _ : ℝ => (1 : ℂ)) x y t).im) 0 0 := by
  simpa [normalizedTriple, triple] using hasDerivAt_const (0 : ℝ) (0 : ℝ)

#print axioms derivative_zero_of_even
#print axioms normalized_curve_even
#print axioms imaginary_derivative_zero
#print axioms no_nonzero_variation
#print axioms no_nonzero_identified_variation
