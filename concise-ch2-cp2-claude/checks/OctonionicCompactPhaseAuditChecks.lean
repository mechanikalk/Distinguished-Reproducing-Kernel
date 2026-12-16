import Drk.Papers.NoFreeParameters.OctonionicCompactPhaseAudit

noncomputable section
open Drk.FPL OctonionicBoundaryObstruction OctonionicCompactPhaseAudit KernelJetCarrier

-- The quarter moves the actual bracket of the real source anchor and the
-- second complex-coordinate direction into the corresponding Fano axis.
example :
    beta (quarter (slice (![1, 0] : Fin 2 → ℂ)))
      (quarter (slice (![0, 1] : Fin 2 → ℂ))) = ![0, 0, 0, 1, 0, 0, 0] := by
  funext i
  fin_cases i <;>
    dsimp [beta, octMul, octConj, quarter, quarterVertical, slice, cross] <;> norm_num

-- The named quarter is not an involution on this slice: its square negates
-- the transverse real direction, and its fourth power restores it.
example :
    quarter (quarter (slice (![0, 1] : Fin 2 → ℂ))) ≠ slice (![0, 1] : Fin 2 → ℂ) ∧
      quarter (quarter (quarter (quarter (slice (![0, 1] : Fin 2 → ℂ))))) =
        slice (![0, 1] : Fin 2 → ℂ) := by
  refine ⟨?_, quarter_fourth _⟩
  intro h
  have hi := congrArg (fun x : Horizontal => x.2 1) h
  change (-1 : ℝ) = 1 at hi
  norm_num at hi

-- The slice is a faithful embedding but does not cover all octonionic
-- directions. The no-extension result needs no such coverage assumption.
example : ¬ Function.Surjective slice := by
  intro hs
  obtain ⟨z, hz⟩ := hs (0, Pi.single (2 : Fin 7) 1)
  have hi := congrArg (fun x : Horizontal => x.2 2) hz
  change (0 : ℝ) = 1 at hi
  norm_num at hi

-- The induced action is explicitly conjugate-linear in the source complex
-- coordinates, while remaining a real-linear octonion automorphism.
example (z : Fin 2 → ℂ) :
    inverter (slice (Complex.I • z)) = slice ((-Complex.I) • (fun i => star (z i))) := by
  rw [inverter_slice]
  congr 1
  funext i
  simp [Pi.smul_apply, smul_eq_mul]

-- Both defect probes are inside the genuine unit ball; the discrepancy is
-- not an artifact of extrapolation or evaluation at a kernel singularity.
example :
    (∑ j, Complex.normSq ((![Complex.I / 2, 0] : Fin 2 → ℂ) j)) < 1 ∧
      (∑ j, Complex.normSq ((![1 / 2, 0] : Fin 2 → ℂ) j)) < 1 ∧
      kernel true 3 (![Complex.I / 2, 0] : Fin 2 → ℂ) ![1 / 2, 0] -
        kernel true 3 (![-Complex.I / 2, 0] : Fin 2 → ℂ) ![1 / 2, 0] =
          (47 / 32 : ℂ) * Complex.I := by
  refine ⟨?_, ?_, compact_kernel_defect⟩ <;>
    norm_num [Fin.sum_univ_two, Complex.normSq_apply]

-- The full-carrier kernel cannot evade the contradiction by assigning
-- arbitrary values outside the slice: its two required properties conflict
-- already within this preserved slice. No positivity or linearity is needed.
example (K : Horizontal → Horizontal → ℂ)
    (hrestrict : ∀ z w : Fin 2 → ℂ, K (slice z) (slice w) = kernel true 3 z w)
    (hinv : ∀ x y : Horizontal, K (inverter x) (inverter y) = K x y) : False :=
  no_invariant_compact_extension K hrestrict hinv

#print axioms vertical_gram
#print axioms vertical_cross
#print axioms product_automorphisms
#print axioms bracket_covariance
#print axioms fixed_real_axis
#print axioms quarter_fourth
#print axioms inverter_square
#print axioms inverts_quarter
#print axioms slice_injective
#print axioms quarter_slice
#print axioms inverter_slice
#print axioms compact_kernel_conjugated
#print axioms compact_kernel_defect
#print axioms not_bare_compact_symmetry
#print axioms no_invariant_compact_extension
