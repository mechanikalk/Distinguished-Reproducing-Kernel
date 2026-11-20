import Drk.Papers.NoFreeParameters.ReturnConstructionConnections
import Drk.Papers.NoFreeParameters.DeterminantEulerReturn

/-!
Connect the same represented generated return to the calculated balanced
single-commutator family. The frequency and quadratic come from the existing
scalar conclusions. Once the represented generator is identified with this
balanced generator at that frequency, the quadratic itself selects dimension
two. No determinant-output, admitted-curve, or fixed-volume premise is needed.

The representation and its generator identification remain explicit. This
module does not assert that an arbitrary datum supplies that identification.
-/

noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace Drk.FPL.IntrinsicReturnConnections

open Matrix
open scoped Matrix.Norms.Elementwise

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

local instance : NormedSpace ℝ ℂ := NormedSpace.restrictScalars ℝ ℂ ℂ
local instance : IsScalarTower ℝ ℂ ℂ where
  smul_assoc r c v := by
    change ((r : ℂ) * c) * v = (r : ℂ) * (c * v)
    exact mul_assoc (r : ℂ) c v
local instance : NormedSpace ℝ H := NormedSpace.restrictScalars ℝ ℂ H
local instance : IsScalarTower ℝ ℂ H where
  smul_assoc r c v := by
    change ((r : ℂ) * c) • v = (r : ℂ) • (c • v)
    exact mul_smul (r : ℂ) c v
local instance : NormedRing (H →L[ℂ] H) := ContinuousLinearMap.toNormedRing
local instance : NormedAlgebra ℝ (H →L[ℂ] H) := NormedAlgebra.complexToReal

/-- The existing represented exponential is the same common Euler return,
at the already derived frequency, when the generator identity holds. -/
-- Review role: BRIDGE | IntrinsicReturnConnections.representedFlow_eq_euler
theorem representedFlow_eq_euler
    {Q : H →L[ℂ] H} {seed : H} {a b : ℝ}
    (h : ConjunctiveReturn.ScalarConclusions Q seed a b) {m : ℕ}
    (ρ : Algebra.adjoin ℝ {Q} →ₐ[ℝ] Matrix (Fin (m+2)) (Fin (m+2)) ℂ)
    (hgenerator : ρ ⟨Q, Algebra.subset_adjoin (by simp)⟩ =
      C7Euler.returnFrequency h • DeterminantEulerReturn.generator m) (t : ℝ) :
    ReturnConstructionConnections.representedFlow Q ρ t =
      DeterminantEulerReturn.euler m (C7Euler.returnFrequency h * t) := by
  rw [ReturnConstructionConnections.representedFlow_formula h ρ, hgenerator, smul_smul]
  have hw := ne_of_gt (C7Euler.returnFrequency_pos h)
  have hs : Real.sin (t * C7Euler.returnFrequency h) *
      (C7Euler.returnFrequency h)⁻¹ * C7Euler.returnFrequency h =
      Real.sin (t * C7Euler.returnFrequency h) := by
    rw [mul_assoc, inv_mul_cancel₀ hw, mul_one]
  rw [hs, mul_comm t (C7Euler.returnFrequency h)]
  ext i j
  simp [DeterminantEulerReturn.euler, DeterminantEulerReturn.twoTerm, Complex.real_smul]

/-- Transport and cancel the already positive frequency in the existing
quadratic. No new quadratic or nonzero-frequency hypothesis is supplied. -/
-- Review role: BRIDGE | IntrinsicReturnConnections.balanced_square_of_representation
theorem balanced_square_of_representation
    {Q : H →L[ℂ] H} {seed : H} {a b : ℝ}
    (h : ConjunctiveReturn.ScalarConclusions Q seed a b) {m : ℕ}
    (ρ : Algebra.adjoin ℝ {Q} →ₐ[ℝ] Matrix (Fin (m+2)) (Fin (m+2)) ℂ)
    (hgenerator : ρ ⟨Q, Algebra.subset_adjoin (by simp)⟩ =
      C7Euler.returnFrequency h • DeterminantEulerReturn.generator m) :
    DeterminantEulerReturn.generator m * DeterminantEulerReturn.generator m = -1 := by
  have hquad := ReturnConstructionConnections.represented_quadratic_of_scalar_conclusions h ρ
  rw [hgenerator] at hquad
  have hw := pow_ne_zero 2 (ne_of_gt (C7Euler.returnFrequency_pos h))
  apply (smul_right_inj hw).mp
  calc
    (C7Euler.returnFrequency h ^ 2) •
        (DeterminantEulerReturn.generator m * DeterminantEulerReturn.generator m) =
        (C7Euler.returnFrequency h • DeterminantEulerReturn.generator m) *
          (C7Euler.returnFrequency h • DeterminantEulerReturn.generator m) := by
      simp [smul_smul, pow_two]
    _ = (-(C7Euler.returnFrequency h ^ 2) : ℝ) • 1 := by
      exact hquad.trans (by ext i j; simp [Complex.real_smul])
    _ = (C7Euler.returnFrequency h ^ 2) • (-1 : Matrix (Fin (m+2)) (Fin (m+2)) ℂ) := by
      simp

/-- The balanced single-commutator construction has a computed zero trace.
Its transported quadratic therefore selects dimension two without asking
for a determinant formula, fixed volume, or admitted parameter curve. -/
-- Review role: ALTERNATIVE | IntrinsicReturnConnections.dimension_two_of_balanced_representation
theorem dimension_two_of_balanced_representation
    {Q : H →L[ℂ] H} {seed : H} {a b : ℝ}
    (h : ConjunctiveReturn.ScalarConclusions Q seed a b) {m : ℕ}
    (ρ : Algebra.adjoin ℝ {Q} →ₐ[ℝ] Matrix (Fin (m+2)) (Fin (m+2)) ℂ)
    (hgenerator : ρ ⟨Q, Algebra.subset_adjoin (by simp)⟩ =
      C7Euler.returnFrequency h • DeterminantEulerReturn.generator m) : m + 2 = 2 := by
  apply CommutatorSelection.dimension_two
    (DeterminantEulerReturn.firstVector m) (DeterminantEulerReturn.secondVector m)
    (-1 : ℂ) (by norm_num)
  · rw [DeterminantEulerReturn.generator_single_commutator,
      DeterminantEulerReturn.generator_trace]
  · rw [DeterminantEulerReturn.generator_single_commutator]
    simpa using balanced_square_of_representation h ρ hgenerator

/-- Exact determinant return is now downstream of the same representation
and generator identity, rather than an additional premise. -/
-- Review role: BRIDGE | IntrinsicReturnConnections.representedFlow_determinant_one
theorem representedFlow_determinant_one
    {Q : H →L[ℂ] H} {seed : H} {a b : ℝ}
    (h : ConjunctiveReturn.ScalarConclusions Q seed a b) {m : ℕ}
    (ρ : Algebra.adjoin ℝ {Q} →ₐ[ℝ] Matrix (Fin (m+2)) (Fin (m+2)) ℂ)
    (hgenerator : ρ ⟨Q, Algebra.subset_adjoin (by simp)⟩ =
      C7Euler.returnFrequency h • DeterminantEulerReturn.generator m) (t : ℝ) :
    (ReturnConstructionConnections.representedFlow Q ρ t).det = 1 := by
  have hm : m = 0 := by
    have hd := dimension_two_of_balanced_representation h ρ hgenerator
    omega
  rw [representedFlow_eq_euler h ρ hgenerator, DeterminantEulerReturn.euler_determinant, hm]
  simp

end Drk.FPL.IntrinsicReturnConnections
