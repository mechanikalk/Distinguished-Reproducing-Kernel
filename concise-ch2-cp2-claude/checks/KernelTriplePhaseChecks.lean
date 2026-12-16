import Drk.Papers.NoFreeParameters.KernelTriplePhase

noncomputable section
open Drk.FPL.KernelTriplePhase

private def affineKernel (z w : ℂ) : ℂ := 1 + z * star w
private def reversing (z : ℂ) : ℂ := Complex.I * star z

-- A literal two-dimensional Gram kernel already has a nonreal triple.
-- This check requires neither the degree-three kernel nor a compact chart.
example :
    triple affineKernel 0 1 Complex.I = 1 - Complex.I ∧
      normalizedTriple affineKernel 0 1 Complex.I = (1 - Complex.I) / 4 ∧
      (normalizedTriple affineKernel 0 1 Complex.I).im = -1 / 4 := by
  norm_num [triple, normalizedTriple, affineKernel, Complex.div_re, Complex.div_im]
  exact sub_eq_add_neg _ _ |>.symm

private theorem affineHermitian (z w : ℂ) : affineKernel w z = star (affineKernel z w) := by
  simp only [affineKernel, star_add, star_one, star_mul, star_star]

private theorem reversing_conjugates (z w : ℂ) :
    affineKernel (reversing z) (reversing w) = star (affineKernel z w) := by
  simp only [affineKernel, reversing, star_mul, star_star, star_add, star_one]
  simp only [Complex.star_def, Complex.conj_I]
  ring_nf
  simp

-- The same nonreal triple DOES admit a conjugating inverter. Removing that
-- distinction from the obstruction would be mathematically incorrect.
example :
    (∀ z w, affineKernel (reversing z) (reversing w) = star (affineKernel z w)) ∧
      reversing 0 = 0 ∧ reversing 1 = Complex.I ∧ reversing Complex.I = 1 := by
  exact ⟨reversing_conjugates, by simp [reversing], by simp [reversing],
    by simp [reversing]⟩

-- No nonvanishing endpoint weights turn that inverter into an ordinary
-- complex-line transport of the same kernel, by its three-point phase.
example (a : ℂ → ℂ) (ha : ∀ z, a z ≠ 0)
    (h : ∀ z w, affineKernel (reversing z) (reversing w) =
      a z * star (a w) * affineKernel z w) : False := by
  apply no_weighted_reversal affineKernel reversing a affineHermitian h
    0 1 Complex.I (ha _) (ha _) (ha _)
  · simp [reversing]
  · simp [reversing]
  · simp [reversing]
  · norm_num [normalizedTriple, triple, affineKernel, Complex.div_im]

-- Applying the conjugating transport twice recovers the original triple.
-- This tests the scalar-category square, rather than assuming it is linear.
example (x y z : ℂ) :
    normalizedTriple affineKernel (reversing (reversing x))
      (reversing (reversing y)) (reversing (reversing z)) =
      normalizedTriple affineKernel x y z := by
  apply normalized_square_of_semilinear affineKernel reversing (fun _ => 1)
    (fun _ => one_ne_zero) (Or.inr ?_) x y z
  intro u v
  simpa only [star_one, one_mul] using reversing_conjugates u v

-- A semilinear transport whose SQUARE reverses this triple is impossible.
-- The square condition is stronger than the valid single inverter above.
example (f : ℂ → ℂ) (a : ℂ → ℂ) (ha : ∀ z, a z ≠ 0)
    (h : (∀ x y, affineKernel (f x) (f y) = a x * star (a y) * affineKernel x y) ∨
      (∀ x y, affineKernel (f x) (f y) = a x * star (a y) * star (affineKernel x y)))
    (h0 : f (f 0) = 0) (h1 : f (f 1) = Complex.I) (hi : f (f Complex.I) = 1) : False := by
  apply no_semilinear_reversing_square affineKernel f a affineHermitian ha h
    0 1 Complex.I h0 h1 hi
  norm_num [normalizedTriple, triple, affineKernel, Complex.div_im]

-- The same obstruction works when the square's effect is supplied directly
-- as scalar conjugation, without identifying any permutation of the labels.
example (f : ℂ → ℂ) (a : ℂ → ℂ) (ha : ∀ z, a z ≠ 0)
    (h : (∀ x y, affineKernel (f x) (f y) = a x * star (a y) * affineKernel x y) ∨
      (∀ x y, affineKernel (f x) (f y) = a x * star (a y) * star (affineKernel x y)))
    (hsquare : ∀ x y, affineKernel (f (f x)) (f (f y)) = star (affineKernel x y)) : False := by
  apply no_semilinear_conjugating_square affineKernel f a (fun _ => 1) ha h
    (by simpa only [star_one, one_mul] using hsquare)
    0 1 Complex.I one_ne_zero one_ne_zero one_ne_zero
  norm_num [normalizedTriple, triple, affineKernel, Complex.div_im]

-- Vanishing weights are valid in the unnormalized product formula.
example (f : Bool → Bool) (x y z : Bool) :
    triple (fun _ _ : Bool => (0 : ℂ)) (f x) (f y) (f z) =
      (0 * star (0 : ℂ)) * (0 * star (0 : ℂ)) * (0 * star (0 : ℂ)) *
        triple (fun _ _ : Bool => (0 : ℂ)) x y z := by
  exact triple_weighted_transport (fun _ _ => 0) f (fun _ => 0) (by simp) x y z

-- No diagonal nonvanishing assumption is hidden in normalized transport:
-- all-zero kernels satisfy it too, by total division.
example (f : Bool → Bool) (x y z : Bool) :
    normalizedTriple (fun _ _ : Bool => (0 : ℂ)) (f x) (f y) (f z) =
      normalizedTriple (fun _ _ : Bool => (0 : ℂ)) x y z := by
  exact normalized_weighted_transport (fun _ _ => 0) f (fun _ => 1) (by simp)
    x y z one_ne_zero one_ne_zero one_ne_zero

#print axioms triple_weighted_transport
#print axioms triple_conjugating_transport
#print axioms normalized_weighted_transport
#print axioms normalized_conjugating_transport
#print axioms triple_reverse
#print axioms normalized_reverse
#print axioms no_weighted_reversal
#print axioms normalized_square_of_semilinear
#print axioms no_semilinear_conjugating_square
#print axioms no_semilinear_reversing_square
