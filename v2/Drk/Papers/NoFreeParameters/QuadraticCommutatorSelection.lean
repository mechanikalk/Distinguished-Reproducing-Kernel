import Drk.Papers.NoFreeParameters.ReturnConstructionConnections
import Drk.Papers.NoFreeParameters.CarrierIntertwiningConnections
import Mathlib.LinearAlgebra.Trace
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv

/-!
The full nonzero quadratic of a single tangent commutator gives the dimension
bound without a trace-balance or determinant-return hypothesis. The argument
first proves a general matrix fact: A + trace(A) I cannot have a nonzero scalar
square while A is singular. Such a singular A would produce an idempotent of
trace -1/2, contradicting the proved trace/rank formula for projections.

This does not identify the actual DRK generator with a single commutator.
That same-generator connection remains explicit. Dimension one is not excluded.
-/

noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace Drk.FPL.QuadraticCommutatorSelection

open Matrix
open scoped Matrix.Norms.Elementwise

variable {n : Type*} [Fintype n] [DecidableEq n]

private theorem idempotent_trace_ne_neg_half (P : Matrix n n ℂ)
    (hP : P * P = P) : P.trace ≠ -(1 / 2 : ℂ) := by
  have hf : IsIdempotentElem P.toLin' := by
    change P.toLin' * P.toLin' = P.toLin'
    rw [Module.End.mul_eq_comp, ← Matrix.toLin'_mul, hP]
  have hp := LinearMap.IsIdempotentElem.isProj_range P.toLin' hf
  have ht := hp.trace
  rw [Matrix.trace_toLin'_eq] at ht
  intro hneg
  have hre := congrArg Complex.re (ht.symm.trans hneg)
  norm_num at hre
  have hnonneg : (0 : ℝ) ≤ Module.finrank ℂ (LinearMap.range P.toLin') := Nat.cast_nonneg _
  linarith

/-- A scalar nonzero square of A + trace(A) I already forces A nonsingular.
No skewness, trace balance, determinant preservation or rank bound is assumed. -/
-- Review role: BRIDGE | QuadraticCommutatorSelection.det_ne_zero_of_shifted_quadratic
theorem det_ne_zero_of_shifted_quadratic (A : Matrix n n ℂ) (c : ℂ) (hc : c ≠ 0)
    (hquad : (A + A.trace • 1) * (A + A.trace • 1) = c • 1) : A.det ≠ 0 := by
  intro hdet
  obtain ⟨v, hv, hAv⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet
  let t := A.trace
  have hQv : (A + t • 1).mulVec v = t • v := by
    simp [Matrix.add_mulVec, Matrix.smul_mulVec, hAv]
  have hcv : (t * t) • v = c • v := by
    calc
      _ = (A + t • 1).mulVec ((A + t • 1).mulVec v) := by
        rw [hQv, Matrix.mulVec_smul, hQv, smul_smul]
      _ = c • v := by
        rw [Matrix.mulVec_mulVec, hquad, Matrix.smul_mulVec, Matrix.one_mulVec]
  have hct : c = t * t := (smul_left_injective ℂ hv hcv).symm
  have ht : t ≠ 0 := by
    intro hz
    exact hc (by simp [hct, hz])
  have hexpand : (A + t • 1) * (A + t • 1) =
      A * A + (2 * t) • A + (t * t) • 1 := by
    simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, mul_one, one_mul,
      smul_add, smul_smul, two_mul, add_smul, add_assoc]
  have hx : A * A + (2 * t) • A + (t * t) • 1 = (t * t) • 1 := by
    rw [← hexpand]
    simpa only [hct] using hquad
  have hz : A * A + (2 * t) • A = 0 :=
    add_right_cancel (hx.trans (zero_add _).symm)
  have hA : A * A = (-(2 * t)) • A := by
    simpa only [neg_smul] using eq_neg_of_add_eq_zero_left hz
  let k : ℂ := (-(2 * t))⁻¹
  have hk : k * k * (-(2 * t)) = k := by
    dsimp [k]
    field_simp
  let P : Matrix n n ℂ := k • A
  have hP : P * P = P := by
    dsimp [P]
    rw [smul_mul_assoc, mul_smul_comm, smul_smul, hA, smul_smul, hk]
  have hPtrace : P.trace = -(1 / 2 : ℂ) := by
    simp only [P, Matrix.trace_smul, smul_eq_mul]
    change (-(2 * t))⁻¹ * t = -(1 / 2 : ℂ)
    field_simp
  exact idempotent_trace_ne_neg_half P hP hPtrace

/-- The nonsingular pair block fills the complete carrier, while the existing
commutator calculation puts its image in the span of its two defining vectors. -/
-- Review role: ALTERNATIVE | QuadraticCommutatorSelection.dimension_le_two
theorem dimension_le_two (u v : n → ℂ) (c : ℂ) (hc : c ≠ 0)
    (hquad : CommutatorSelection.tangentGenerator u v *
      CommutatorSelection.tangentGenerator u v = c • 1) : Fintype.card n ≤ 2 := by
  have hd := det_ne_zero_of_shifted_quadratic (CommutatorSelection.pairBlock u v) c hc hquad
  have hspan : Submodule.span ℂ (Set.range ![u, v]) = ⊤ := by
    apply top_unique
    intro x _
    have hx : (CommutatorSelection.pairBlock u v).mulVec
        ((CommutatorSelection.pairBlock u v)⁻¹.mulVec x) = x := by
      rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hd),
        Matrix.one_mulVec]
    rw [← hx]
    exact CommutatorSelection.pairBlock_image_mem u v _
  have hdim := finrank_range_le_card (R := ℂ) ![u, v]
  change Module.finrank ℂ (Submodule.span ℂ (Set.range ![u, v])) ≤ 2 at hdim
  rw [hspan] at hdim
  simpa using hdim

/-- A nonzero carried anchor excludes the empty tangent carrier, without
assuming that the carrier already has two coordinates. -/
-- Review role: SUPPORT | QuadraticCommutatorSelection.dimension_pos_of_nonzero_anchor
theorem dimension_pos_of_nonzero_anchor {m : ℕ} (u : Fin m → ℂ) (hu : u ≠ 0) :
    0 < m := by
  by_contra hm
  have hm0 : m = 0 := by omega
  subst m
  apply hu
  funext i
  exact Fin.elim0 i

/-- A unit carried anchor supplies the same positive-dimension conclusion. -/
-- Review role: SUPPORT | QuadraticCommutatorSelection.dimension_pos_of_unit_anchor
theorem dimension_pos_of_unit_anchor {m : ℕ} (u : Fin m → ℂ)
    (hu : ∑ i, Complex.normSq (u i) = 1) : 0 < m := by
  apply dimension_pos_of_nonzero_anchor u
  intro hz
  simp [hz] at hu

/-- Starting in arbitrary positive dimension, trace balance of the SAME
intrinsic generator excludes dimension one. The quadratic supplies the upper
bound; kernel return alone is not asserted to supply trace balance. -/
-- Review role: ALTERNATIVE | QuadraticCommutatorSelection.dimension_eq_two_of_trace_zero
theorem dimension_eq_two_of_trace_zero {m : ℕ} (hm : 0 < m)
    (u v : Fin m → ℂ) (c : ℂ) (hc : c ≠ 0)
    (hquad : CommutatorSelection.tangentGenerator u v *
      CommutatorSelection.tangentGenerator u v = c • 1)
    (htrace : (CommutatorSelection.tangentGenerator u v).trace = 0) : m = 2 := by
  cases m with
  | zero => omega
  | succ k =>
      exact ReturnConstructionConnections.dimension_two_of_positive_commutator
        u v c hc htrace hquad

/-- Independence of the SAME defining pair is an alternative lower bound.
It is explicit evidence, not a consequence of the scalar quadratic alone. -/
-- Review role: ALTERNATIVE | QuadraticCommutatorSelection.dimension_eq_two_of_independent_pair
theorem dimension_eq_two_of_independent_pair {m : ℕ}
    (u v : Fin m → ℂ) (hpair : LinearIndependent ℂ ![u, v])
    (c : ℂ) (hc : c ≠ 0)
    (hquad : CommutatorSelection.tangentGenerator u v *
      CommutatorSelection.tangentGenerator u v = c • 1) : m = 2 := by
  have hle : m ≤ 2 := by simpa using dimension_le_two u v c hc hquad
  have hge : 2 ≤ m := by simpa using hpair.fintype_card_le_finrank
  omega

/-- In complex dimension at least two, the full quadratic of one calculated
tangent commutator selects dimension two, without a separate trace premise. -/
-- Review role: ALTERNATIVE | QuadraticCommutatorSelection.dimension_two
theorem dimension_two {m : ℕ} (u v : Fin (m + 2) → ℂ) (c : ℂ) (hc : c ≠ 0)
    (hquad : CommutatorSelection.tangentGenerator u v *
      CommutatorSelection.tangentGenerator u v = c • 1) : m + 2 = 2 := by
  have h := dimension_le_two u v c hc hquad
  simp only [Fintype.card_fin] at h
  omega

section RepresentedReturn

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

local instance : NormedSpace ℝ H := NormedSpace.restrictScalars ℝ ℂ H
local instance : IsScalarTower ℝ ℂ H where
  smul_assoc r c v := by
    change ((r : ℂ) * c) • v = (r : ℂ) • (c • v)
    exact mul_smul (r : ℂ) c v
local instance : NormedRing (H →L[ℂ] H) := ContinuousLinearMap.toNormedRing
local instance : NormedAlgebra ℝ (H →L[ℂ] H) := NormedAlgebra.complexToReal

/-- Supply the full quadratic from the existing scalar conclusions through
the same representation. Only the actual single-commutator identity remains;
the pair is arbitrary and no balanced-diagonal choice is made. -/
-- Review role: ALTERNATIVE | QuadraticCommutatorSelection.dimension_two_of_represented_return
theorem dimension_two_of_represented_return
    {Q : H →L[ℂ] H} {seed : H} {a b : ℝ}
    (h : ConjunctiveReturn.ScalarConclusions Q seed a b) {m : ℕ}
    (ρ : Algebra.adjoin ℝ {Q} →ₐ[ℝ] Matrix (Fin (m+2)) (Fin (m+2)) ℂ)
    (u v : Fin (m+2) → ℂ)
    (hcomm : ρ ⟨Q, Algebra.subset_adjoin (by simp)⟩ =
      CommutatorSelection.tangentGenerator u v) : m + 2 = 2 := by
  have hquad := ReturnConstructionConnections.represented_quadratic_of_scalar_conclusions h ρ
  rw [hcomm] at hquad
  have hc : ((-(C7Euler.returnFrequency h ^ 2) : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast neg_ne_zero.mpr (pow_ne_zero 2 (ne_of_gt (C7Euler.returnFrequency_pos h)))
  exact dimension_two u v _ hc hquad

/-- Transfer the existing quadratic to the same actual invariant carrier.
An injective real-linear carrier map and the single-commutator intertwining
identity replace the algebra representation. Trace balance, determinant
output, covariance and a balanced pair are not additional inputs. -/
-- Review role: ALTERNATIVE | QuadraticCommutatorSelection.dimension_two_of_intertwined_return
theorem dimension_two_of_intertwined_return
    {Q : H →L[ℂ] H} {seed : H} {a b : ℝ}
    (h : ConjunctiveReturn.ScalarConclusions Q seed a b) {m : ℕ}
    (u v : Fin (m+2) → ℂ)
    (j : (Fin (m+2) → ℂ) →ₗ[ℝ] H) (hj : Function.Injective j)
    (hintertwine : ∀ x, Q (j x) =
      j ((CommutatorSelection.tangentGenerator u v).mulVec x)) : m + 2 = 2 := by
  have hquad := CarrierIntertwiningConnections.quadratic_of_scalar_conclusions h _ j hj hintertwine
  have hc : ((-(C7Euler.returnFrequency h ^ 2) : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast neg_ne_zero.mpr (pow_ne_zero 2 (ne_of_gt (C7Euler.returnFrequency_pos h)))
  exact dimension_two u v _ hc hquad

end RepresentedReturn
end Drk.FPL.QuadraticCommutatorSelection
