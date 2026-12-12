import Drk.Papers.NoFreeParameters.KernelTripleTransportReconstruction
import Drk.Papers.NoFreeParameters.KernelJetCarrier

noncomputable section
open Drk.FPL.KernelTriplePhase Drk.FPL.KernelTripleTransportReconstruction

private def affineKernel (z w : ℂ) : ℂ := 1 + z * star w

private theorem affine_diag (z : ℂ) : affineKernel z z ≠ 0 := by
  intro h
  have hr := congrArg Complex.re h
  simp [affineKernel, Complex.mul_re] at hr
  nlinarith [sq_nonneg z.re, sq_nonneg z.im]

-- The actual compact cubic chart has precisely the normalized row and column
-- used by the reconstruction; this is not a replacement model for its kernel.
example (z : Fin 2 → ℂ) :
    Drk.FPL.KernelJetCarrier.kernel true 3 z 0 = 1 ∧
      Drk.FPL.KernelJetCarrier.kernel true 3 0 z = 1 := by
  simp [Drk.FPL.KernelJetCarrier.kernel]

-- A fixed-base ordinary anchored observable reconstructs the complete law
-- of a genuinely nonreal Gram kernel on a real underlying base.
example (f : ℂ → ℂ) (hf : f 0 = 0)
    (h : ∀ z w, normalizedTriple affineKernel (f z) (f w) 0 =
      normalizedTriple affineKernel z w 0) (z w : ℂ) :
    affineKernel (f z) (f w) = affineKernel z w := by
  exact exact_of_anchored_triples affineKernel 0
    (by intro z; simp [affineKernel]) (by intro z; simp [affineKernel])
    affine_diag f hf h z w

-- Conjugation preserves the conjugated anchored observable, and the converse
-- recovers its conjugating scalar transport without confusing it with linearity.
example (z w : ℂ) : affineKernel (star z) (star w) = star (affineKernel z w) := by
  apply conjugating_of_anchored_triples affineKernel 0
    (by intro a; simp [affineKernel]) (by intro a; simp [affineKernel])
    affine_diag star (by simp)
  intro a b
  simpa only [star_zero] using normalized_conjugating_transport
    affineKernel star (fun _ => 1)
    (by intro x y; simp [affineKernel, mul_comm]) a b 0
    one_ne_zero one_ne_zero one_ne_zero

-- The same conjugating example is not ordinarily invariant: the complex
-- triple, rather than only its modulus, detects the category.
example : normalizedTriple affineKernel 1 Complex.I 0 ≠
    normalizedTriple affineKernel (star 1) (star Complex.I) 0 := by
  intro h
  have hi := congrArg Complex.im h
  norm_num [normalizedTriple, triple, affineKernel, Complex.div_im] at hi

-- Squaring either category now gives the full scalar law, without any
-- separately supplied weight function or finite-dimensional Hilbert lift.
example (f : ℂ → ℂ) (hf : f 0 = 0)
    (h : (∀ z w, normalizedTriple affineKernel (f z) (f w) 0 =
      normalizedTriple affineKernel z w 0) ∨
      (∀ z w, normalizedTriple affineKernel (f z) (f w) 0 =
        star (normalizedTriple affineKernel z w 0))) (z w : ℂ) :
    affineKernel (f (f z)) (f (f w)) = affineKernel z w := by
  exact square_exact_of_anchored_triples affineKernel 0
    (by intro a; simp [affineKernel]) (by intro a; simp [affineKernel])
    affine_diag f hf h z w

private def swapLast (i : Fin 3) : Fin 3 :=
  if i.val = 0 then 0 else if i.val = 1 then 2 else 1
private def singularKernel (i j : Fin 3) : ℂ :=
  if i = 0 ∨ j = 0 then 1 else if i = j then 0 else if i = 1 then Complex.I else -Complex.I

-- Nonzero diagonals are genuinely needed in the minimal algebraic interface:
-- total division erases all non-anchor comparisons of this singular table.
-- This table is deliberately not claimed to be a positive kernel.
example :
    (∀ i, singularKernel i 0 = 1 ∧ singularKernel 0 i = 1) ∧
      (∀ i j, normalizedTriple singularKernel (swapLast i) (swapLast j) 0 =
        normalizedTriple singularKernel i j 0) ∧
      singularKernel (swapLast 1) (swapLast 2) ≠ singularKernel 1 2 := by
  refine ⟨?_, ?_, ?_⟩
  · intro i
    simp [singularKernel]
  · intro i j
    fin_cases i <;> fin_cases j <;>
      norm_num [normalizedTriple, triple, singularKernel, swapLast, Fin.ext_iff]
  · intro h
    have hi := congrArg Complex.im h
    norm_num [singularKernel, swapLast, Fin.ext_iff] at hi

private def lineWeight (i : Fin 3) : ℂ := (i.val + 1 : ℕ)
private def rankOneKernel (i j : Fin 3) : ℂ := lineWeight i * star (lineWeight j)

-- The normalized base column fixes a real gauge freedom: without it, a
-- positive rank-one Gram kernel has all triples equal to one while a
-- base-fixing permutation changes its diagonal and bare scalar values.
example :
    (∀ i j, normalizedTriple rankOneKernel (swapLast i) (swapLast j) 0 =
      normalizedTriple rankOneKernel i j 0) ∧
      rankOneKernel (swapLast 1) (swapLast 1) ≠ rankOneKernel 1 1 := by
  constructor
  · intro i j
    fin_cases i <;> fin_cases j <;>
      norm_num [normalizedTriple, triple, rankOneKernel, lineWeight, swapLast]
  · norm_num [rankOneKernel, lineWeight, swapLast]

#print axioms diagonal_of_anchored_triples
#print axioms exact_of_anchored_triples
#print axioms exact_iff_anchored_triples
#print axioms conjugate_diagonal_of_anchored_triples
#print axioms conjugating_of_anchored_triples
#print axioms conjugating_iff_anchored_triples
#print axioms square_exact_of_anchored_triples
