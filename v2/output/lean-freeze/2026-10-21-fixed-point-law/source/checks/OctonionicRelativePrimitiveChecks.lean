import Drk.Papers.NoFreeParameters.OctonionicRelativePrimitive

open Drk.FPL.OctonionicBoundaryObstruction
open Drk.FPL.OctonionicRelativePrimitive

-- The actual parenthesized comparison is differentiated on the full R + R^7
-- carrier. The derivative coefficient is not separately assumed.
example (z : Vertical) (hz : gram z z = 1) (a : ℝ) (x : Horizontal) :
    HasDerivAt
      (fun t => octMul (Real.cos (a + t), Real.sin (a + t) • z)
        (octMul (Real.cos (-a), Real.sin (-a) • z) x))
      (octMul (0, z) x) 0 :=
  relative_hasDerivAt z hz a x

-- The initial relative operator is the identity for every unit axis.
example (z : Vertical) (hz : gram z z = 1) (a : ℝ) (x : Horizontal) :
    relative z a 0 x = x := relative_zero z hz a x

-- A quarter phase evaluates to LEFT multiplication. This is only an
-- identity of the specified real operators, not a kernel-return assertion.
example (z : Vertical) (x : Horizontal) :
    phaseAction z (Real.pi / 2) x = leftGenerator z x := by
  simp [phaseAction_eq]

-- The unit requirement has content: the zero-axis generator squares to zero.
example (x : Horizontal) : leftGenerator 0 (leftGenerator 0 x) = 0 := by
  simp [leftGenerator_sq, gram]

-- LEFT and RIGHT multiplication are different responses with different
-- contractions. In particular, silently reusing the right 8z formula fails.
example (z : Vertical) :
    leftContraction z + Drk.FPL.OctonionicScalarJetTransport.primitiveContraction z =
      (4 : ℝ) • z := by
  rw [leftContraction_eq, Drk.FPL.OctonionicScalarJetTransport.primitiveContraction_eq]
  module

example (a : ℝ) :
    relativePrimitive (![1, 0, 0, 0, 0, 0, 0] : Vertical) a =
      ![-4, 0, 0, 0, 0, 0, 0] := by
  rw [relativePrimitive_eq _ (by norm_num [gram, Fin.sum_univ_succ])]
  ext j
  fin_cases j <;> norm_num

example (z : Vertical) (hz : gram z z = 1) (a : ℝ) :
    relativePrimitive z a ≠ 0 := relativePrimitive_ne_zero z hz a

-- The same genuine Fano automorphism transports the selected phase direction,
-- the input, and the output. This does not say each left phase is itself a
-- boundary bracket automorphism.
example (b : Bool) (z : Vertical) (hz : gram z z = 1)
    (a t : ℝ) (x : Horizontal) :
    relative (verticalSymmetry b z) a t (horizontalSymmetry b x) =
      horizontalSymmetry b (relative z a t x) := relative_covariant b z hz a t x

example (z : Vertical) (hz : gram z z = 1) (a : ℝ) :
    ∃ b : Bool, horizontalSymmetry b (1, 0) = (1, 0) ∧
      relativePrimitive (verticalSymmetry b z) a ∉
        Submodule.span ℝ {relativePrimitive z a} := relativePrimitive_line_moves z hz a

-- A readout may use additional moving-state data; this theorem concerns the
-- common base phase-zero radial point on the fixed reference geometry alone.
-- At nonzero base angle the underlying phase point can depend on the axis.
example :
    ¬ ∃ L : Horizontal → Submodule ℝ Vertical,
      ∀ z : Vertical, gram z z = 1 →
        L (phaseAction z 0 (1, 0)) = Submodule.span ℝ {relativePrimitive z 0} :=
  no_initial_point_line_readout

-- Negative control: even the quarter phase with a unit axis fails exact
-- return of the existing ordered full-valued kernel on strictly interior
-- labels. The composition and derivative identities do not supply that rule.
open Drk.FPL.OctonionicCubicEndpoint in
example :
    normSq (marker 2 (1 / 2)) < 1 ∧ normSq (marker 3 (1 / 2)) < 1 ∧
      kernel
        (phaseAction ![1, 0, 0, 0, 0, 0, 0] (Real.pi / 2) (marker 2 (1 / 2)))
        (phaseAction ![1, 0, 0, 0, 0, 0, 0] (Real.pi / 2) (marker 3 (1 / 2))) ≠
      kernel (marker 2 (1 / 2)) (marker 3 (1 / 2)) := by
  refine ⟨by norm_num [marker_normSq], by norm_num [marker_normSq], ?_⟩
  intro h
  simp only [phaseAction_eq, Real.cos_pi_div_two, Real.sin_pi_div_two,
    zero_smul, one_smul, zero_add] at h
  have he := congrArg (fun x : Horizontal => x.2 4) (ordered_pair_eq_of_kernel_eq h)
  dsimp [leftGenerator, octMul, octConj, axis, marker,
    Drk.FPL.OctonionicCubicEndpoint.one, gram, cross] at he
  norm_num [Fin.sum_univ_succ] at he

#print axioms leftGenerator_sq
#print axioms phaseAction_add
#print axioms relative_eq
#print axioms relative_hasDerivAt
#print axioms leftContraction_eq
#print axioms relativePrimitive_eq
#print axioms relativePrimitive_ne_zero
#print axioms relative_covariant
#print axioms relativePrimitive_covariant
#print axioms relativePrimitive_line_moves
#print axioms no_initial_point_line_readout
