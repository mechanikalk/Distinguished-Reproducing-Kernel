import Drk.Papers.NoFreeParameters.OctonionicInverterSquare

noncomputable section
open Drk.FPL OctonionicBoundaryObstruction OctonionicCompactPhaseAudit
open OctonionicInverterSquare KernelJetCarrier

-- The square root acts nontrivially on the actual phase slice. Its square
-- negates the first imaginary coordinate and its fourth power returns it.
example :
    inverterRoot (slice (![Complex.I, 0] : Fin 2 → ℂ)) =
      slice (![0, -Complex.I] : Fin 2 → ℂ) ∧
    inverterRoot (inverterRoot (slice (![Complex.I, 0] : Fin 2 → ℂ))) =
      slice (![-Complex.I, 0] : Fin 2 → ℂ) ∧
    inverterRoot (inverterRoot (inverterRoot (inverterRoot
      (slice (![Complex.I, 0] : Fin 2 → ℂ))))) =
        slice (![Complex.I, 0] : Fin 2 → ℂ) := by
  refine ⟨?_, ?_, root_fourth _⟩
  · apply Prod.ext
    · simp [inverterRoot, slice]
    · funext i
      fin_cases i <;> simp [inverterRoot, rootVertical, slice]
  · rw [root_square, inverter_slice]
    congr 1
    funext i
    fin_cases i <;> simp

-- The full product automorphism fixes the real source axis while moving
-- its imaginary partner. Its existence is not a claim of complex linearity.
example :
    inverterRoot (slice (![1, 0] : Fin 2 → ℂ)) = slice (![1, 0] : Fin 2 → ℂ) ∧
    inverterRoot (slice (![Complex.I, 0] : Fin 2 → ℂ)) ≠
      slice (![Complex.I, 0] : Fin 2 → ℂ) := by
  constructor
  · have hs : slice (![1, 0] : Fin 2 → ℂ) = (1, 0) := by
      apply Prod.ext
      · simp [slice]
      · funext i
        fin_cases i <;> simp [slice]
    rw [hs]
    exact root_fixes_real 1
  · intro h
    have h0 := congrArg (fun x : Horizontal => x.2 0) h
    change (0 : ℝ) = 1 at h0
    norm_num at h0

-- In the compact chart, the same two probes become orthogonal after the
-- square root: their returned scalar kernel is exactly one, whereas the
-- original scalar kernel has a nonzero imaginary part.
example :
    kernel true 3 (![0, -Complex.I / 2] : Fin 2 → ℂ) ![1 / 2, 0] = 1 ∧
    (kernel true 3 (![Complex.I / 2, 0] : Fin 2 → ℂ) ![1 / 2, 0]).im = 47 / 64 := by
  constructor
  · simp [kernel, overlap, Fin.sum_univ_two]
  · norm_num [kernel, overlap, Fin.sum_univ_two, Complex.star_def, map_ofNat,
      Complex.mul_re, Complex.mul_im, Complex.inv_re, Complex.inv_im,
      Complex.normSq_apply, pow_succ]

-- Conjugating transport itself is consistent in general: squaring it is
-- complex-linear. A nontrivial constant phase does not change that parity.
example (x y : ℂ) :
    (fun x y : ℂ => x * star y) (star (star x)) (star (star y)) =
      (Complex.I * star Complex.I) * star (Complex.I * star Complex.I) *
        (x * star y) := by
  apply conjugating_transport_square (fun x y : ℂ => x * star y)
    (fun _ => Complex.I) star
  intro u v
  simp [star_mul, mul_comm]

-- This endpoint needs no pointwise choice of an inverter parity, no
-- coverage of the slice, and no nonzero-weight premise.
example (K : Horizontal → Horizontal → ℂ) (a : Horizontal → ℂ)
    (hrestrict : ∀ z w : Fin 2 → ℂ, K (slice z) (slice w) = kernel true 3 z w)
    (hroot :
      (∀ x y, K (inverterRoot x) (inverterRoot y) = a x * star (a y) * K x y) ∨
      (∀ x y, K (inverterRoot x) (inverterRoot y) = a x * star (a y) * star (K x y))) :
    False := no_semilinear_compact_extension K a hrestrict hroot

#print axioms root_gram
#print axioms root_cross
#print axioms root_product
#print axioms root_bracket
#print axioms root_fixes_real
#print axioms root_square
#print axioms root_fourth
#print axioms linear_transport_square
#print axioms conjugating_transport_square
#print axioms no_weighted_inverter_extension
#print axioms no_semilinear_compact_extension
