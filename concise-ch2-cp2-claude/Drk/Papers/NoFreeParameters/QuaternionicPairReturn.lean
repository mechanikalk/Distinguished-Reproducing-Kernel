import Drk.Papers.NoFreeParameters.QuaternionicScalarCentralizer
import Mathlib.Tactic.NoncommRing
import Mathlib.LinearAlgebra.Dimension.Constructions

/-!
The single-pair tangent calculation over the associative quaternion algebra.
For the actual noncompact displacement matrices the two diagonal bracket
blocks are A = u v* - v u* and a = sum(u* v - v* u). Their induced action on
H^m is Q(x) = A x - x a. The right scalar block cannot be replaced by the
complex trace correction: it is retained and its pure-imaginary character
is proved directly.

If this same full tangent action has real scalar square, a calculated right
commutator identity forces a = 0. The zero-A case follows from the same pair's
diagonal entries. If the scalar square is nonzero, the conjugated image lies
in the left quaternionic span of star(u), star(v), proving m <= 2.

This is the quaternionic analogue of the calculated single-commutator carrier
bound. It does not identify this generator with a complete reproductive action
or derive its quadratic from actual maintained-kernel return. H^m is the full
tangent carrier here; the boundary-horizontal carrier of quaternionic
hyperbolic m-space is H^(m-1), and no restriction or primitive boundary-response
identification is asserted. The H^2 real-coordinate pair in the checks has
square -I, so this is a bound, not an exclusion of all quaternionic candidates.
-/
noncomputable section
namespace Drk.FPL.QuaternionicPairReturn

open Quaternion QuaternionicGeneratorContraction
local notation "ℍ" => Quaternion ℝ

variable {ι : Type*}

-- Review role: SUPPORT | QuaternionicPairReturn.rightScalar
def rightScalar (a : ℍ) (x : ι → ℍ) : ι → ℍ := fun i => x i * a

-- Review role: SUPPORT | QuaternionicPairReturn.tangentAction
def tangentAction (A : (ι → ℍ) →ₗ[ℝ] (ι → ℍ)) (a : ℍ) (x : ι → ℍ) : ι → ℍ :=
  A x - rightScalar a x

/-- Associativity and right-H-linearity calculate the full square defect. -/
private theorem square_right_defect
    (A : (ι → ℍ) →ₗ[ℝ] (ι → ℍ))
    (hA : ∀ x h, A (rightScalar h x) = rightScalar h (A x))
    (a h : ℍ) (x : ι → ℍ) (i : ι) :
    tangentAction A a (tangentAction A a (rightScalar h x)) i -
      tangentAction A a (tangentAction A a x) i * h =
      -(2 * (A x i * (h * a - a * h))) +
        x i * (h * (a * a) - (a * a) * h) := by
  simp only [tangentAction, map_sub, hA]
  dsimp [rightScalar]
  simp only [sub_mul, mul_sub, mul_assoc]
  noncomm_ring

/-- The scalar square makes the same A annihilate every right commutator. -/
private theorem mul_commutator_eq_zero_of_quadratic
    (A : (ι → ℍ) →ₗ[ℝ] (ι → ℍ))
    (hA : ∀ x h, A (rightScalar h x) = rightScalar h (A x))
    (a : ℍ) (ha : a.re = 0) (c : ℝ)
    (hquad : ∀ x, tangentAction A a (tangentAction A a x) = c • x)
    (x : ι → ℍ) (i : ι) (h : ℍ) :
    A x i * (h * a - a * h) = 0 := by
  have hsq : a * a = ((-normSq a : ℝ) : ℍ) := by
    simpa only [pow_two, Quaternion.coe_neg] using (Quaternion.sq_eq_neg_normSq.mpr ha)
  have hc : h * (a * a) - (a * a) * h = 0 := by
    rw [hsq]
    exact sub_eq_zero.mpr (Quaternion.coe_commute (-normSq a) h).symm.eq
  have hd := square_right_defect A hA a h x i
  rw [hquad (rightScalar h x), hquad x, hc, mul_zero, add_zero] at hd
  have hz : (2 : ℍ) * (A x i * (h * a - a * h)) = 0 := by
    have hl : (c • rightScalar h x) i - (c • x) i * h = 0 := by
      simp only [Pi.smul_apply, rightScalar]
      simp only [← Quaternion.coe_mul_eq_smul, mul_assoc, sub_self]
    rw [hl] at hd
    exact neg_eq_zero.mp hd.symm
  exact (mul_eq_zero.mp hz).resolve_left (by
    intro htwo
    have hr := congrArg (fun q : ℍ => q.re) htwo
    change (2 : ℝ) = 0 at hr
    norm_num at hr)

/-- No independent nonzero primitive covector enters this conclusion. -/
-- Review role: MAIN | QuaternionicPairReturn.correction_eq_zero_of_quadratic
theorem correction_eq_zero_of_quadratic
    (A : (ι → ℍ) →ₗ[ℝ] (ι → ℍ))
    (hA : ∀ x h, A (rightScalar h x) = rightScalar h (A x))
    (hA0 : A ≠ 0) (a : ℍ) (ha : a.re = 0) (c : ℝ)
    (hquad : ∀ x, tangentAction A a (tangentAction A a x) = c • x) : a = 0 := by
  have hex : ∃ x i, A x i ≠ 0 := by
    by_contra! h
    apply hA0
    apply LinearMap.ext
    intro x
    funext i
    exact h x i
  obtain ⟨x, i, hxi⟩ := hex
  have hcomm (h : ℍ) : h * a = a * h := by
    have hz := mul_commutator_eq_zero_of_quadratic A hA a ha c hquad x i h
    exact sub_eq_zero.mp ((mul_eq_zero.mp hz).resolve_left hxi)
  have hi := (QuaternionicScalarCentralizer.commute_i_iff a).mp
    (show Commute a iUnit from (hcomm iUnit).symm)
  have hj := congrArg (fun q : ℍ => q.imK) (hcomm jUnit)
  simp [jUnit] at hj
  have hai : a.imI = 0 := by linarith
  apply Quaternion.ext <;> simp [ha, hai, hi.1, hi.2]


section Pair
variable [Fintype ι]
open scoped BigOperators

/-- Upper block of the bracket of two noncompact quaternionic displacement matrices. -/
-- Review role: SUPPORT | QuaternionicPairReturn.pairBlock
def pairBlock (u v : ι → ℍ) (i j : ι) : ℍ := u i * star (v j) - v i * star (u j)

/-- Lower scalar block, retained as a quaternion rather than replaced by a complex trace. -/
-- Review role: SUPPORT | QuaternionicPairReturn.pairCorrection
def pairCorrection (u v : ι → ℍ) : ℍ := ∑ i, (star (u i) * v i - star (v i) * u i)

/-- Left matrix action on the full quaternionic tangent carrier. -/
-- Review role: SUPPORT | QuaternionicPairReturn.pairOperator
def pairOperator (u v : ι → ℍ) : (ι → ℍ) →ₗ[ℝ] (ι → ℍ) :=
  LinearMap.pi fun i => ∑ j, (left (pairBlock u v i j)).comp (LinearMap.proj j)

-- Review role: SUPPORT | QuaternionicPairReturn.pairOperator_apply
lemma pairOperator_apply (u v x : ι → ℍ) (i : ι) :
    pairOperator u v x i = ∑ j, pairBlock u v i j * x j := by
  simp [pairOperator, left]

private lemma pairOperator_rightLinear (u v x : ι → ℍ) (h : ℍ) :
    pairOperator u v (rightScalar h x) = rightScalar h (pairOperator u v x) := by
  funext i
  simp only [pairOperator_apply, rightScalar, Finset.sum_mul, mul_assoc]

private lemma pairCorrection_pure (u v : ι → ℍ) : (pairCorrection u v).re = 0 := by
  change (QuaternionAlgebra.reₗ (-1 : ℝ) 0 (-1)) (∑ i,
    (star (u i) * v i - star (v i) * u i)) = 0
  rw [map_sum]
  apply Finset.sum_eq_zero
  intro i _
  change (star (u i) * v i - star (v i) * u i).re = 0
  simp
  ring

variable [DecidableEq ι]

private lemma pairBlock_diagonal_zero_of_operator_zero (u v : ι → ℍ)
    (hzero : pairOperator u v = 0) (i : ι) : pairBlock u v i i = 0 := by
  have h := congrArg (fun A : (ι → ℍ) →ₗ[ℝ] (ι → ℍ) => A (Pi.single i 1) i) hzero
  simpa [pairOperator_apply, Pi.single_apply] using h

private lemma correction_summand_zero_of_diagonal_zero (u v : ℍ)
    (h : u * star v - v * star u = 0) : star u * v - star v * u = 0 := by
  by_cases hu : u = 0
  · simp [hu]
  have hn : ((normSq u : ℝ) : ℍ) ≠ 0 := by
    intro hz
    apply Quaternion.normSq_ne_zero.mpr hu
    simpa using congrArg (fun q : ℍ => q.re) hz
  have hc : star u * (u * star v - v * star u) * u =
      ((normSq u : ℝ) : ℍ) * (star v * u - star u * v) := by
    calc
      star u * (u * star v - v * star u) * u =
          (star u * u) * (star v * u) - (star u * v) * (star u * u) := by
        simp only [mul_sub, sub_mul, mul_assoc]
      _ = ((normSq u : ℝ) : ℍ) * (star v * u) -
          (star u * v) * ((normSq u : ℝ) : ℍ) := by rw [Quaternion.star_mul_self]
      _ = ((normSq u : ℝ) : ℍ) * (star v * u - star u * v) := by
        rw [← Quaternion.coe_commutes, ← mul_sub]
  rw [h, mul_zero, zero_mul] at hc
  have hs := (mul_eq_zero.mp hc.symm).resolve_left hn
  exact sub_eq_zero.mpr (sub_eq_zero.mp hs).symm

private lemma pairCorrection_zero_of_operator_zero (u v : ι → ℍ)
    (hzero : pairOperator u v = 0) : pairCorrection u v = 0 := by
  apply Finset.sum_eq_zero
  intro i _
  exact correction_summand_zero_of_diagonal_zero (u i) (v i)
    (pairBlock_diagonal_zero_of_operator_zero u v hzero i)

/-- The actual pair tangent has zero quaternionic right correction whenever its square is
real scalar. This concerns the full tangent carrier; no boundary-horizontal restriction or
identification with the reproductive action is assumed or concluded. -/
-- Review role: MAIN | QuaternionicPairReturn.pairCorrection_eq_zero_of_quadratic
theorem pairCorrection_eq_zero_of_quadratic (u v : ι → ℍ) (c : ℝ)
    (hquad : ∀ x, tangentAction (pairOperator u v) (pairCorrection u v)
      (tangentAction (pairOperator u v) (pairCorrection u v) x) = c • x) :
    pairCorrection u v = 0 := by
  by_cases hzero : pairOperator u v = 0
  · exact pairCorrection_zero_of_operator_zero u v hzero
  · exact correction_eq_zero_of_quadratic (pairOperator u v)
      (pairOperator_rightLinear u v) hzero (pairCorrection u v) (pairCorrection_pure u v)
      c hquad

omit [DecidableEq ι] in
private lemma pairOperator_formula (u v x : ι → ℍ) :
    pairOperator u v x = rightScalar (∑ j, star (v j) * x j) u -
      rightScalar (∑ j, star (u j) * x j) v := by
  funext i
  simp only [pairOperator_apply, pairBlock, Pi.sub_apply, rightScalar]
  simp_rw [sub_mul, mul_assoc]
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum]

omit [DecidableEq ι] in
private lemma conjugate_image_mem (u v x : ι → ℍ) :
    (fun i => star (pairOperator u v x i)) ∈
      Submodule.span ℍ (Set.range ![(fun i => star (u i)), (fun i => star (v i))]) := by
  have hform : (fun i => star (pairOperator u v x i)) =
      star (∑ j, star (v j) * x j) • (fun i => star (u i)) -
        star (∑ j, star (u j) * x j) • (fun i => star (v i)) := by
    rw [pairOperator_formula]
    funext i
    simp [rightScalar, star_sub, star_mul]
  rw [hform]
  apply Submodule.sub_mem
  · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨0, rfl⟩)
  · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨1, rfl⟩)

/-- A nonzero real scalar square of this actual full tangent pair forces quaternionic
carrier dimension at most two. The image bound is calculated from the same pair. -/
-- Review role: ALTERNATIVE | QuaternionicPairReturn.dimension_le_two
theorem dimension_le_two (u v : ι → ℍ) (c : ℝ) (hc : c ≠ 0)
    (hquad : ∀ x, tangentAction (pairOperator u v) (pairCorrection u v)
      (tangentAction (pairOperator u v) (pairCorrection u v) x) = c • x) :
    Fintype.card ι ≤ 2 := by
  have hd := pairCorrection_eq_zero_of_quadratic u v c hquad
  have hzero (x : ι → ℍ) : rightScalar (0 : ℍ) x = 0 := by
    funext i
    exact mul_zero (x i)
  have hAA (x : ι → ℍ) : pairOperator u v (pairOperator u v x) = c • x := by
    simpa only [tangentAction, hd, hzero, sub_zero] using hquad x
  have hspan : Submodule.span ℍ
      (Set.range ![(fun i => star (u i)), (fun i => star (v i))]) = ⊤ := by
    apply top_unique
    intro y _
    have hreturn : pairOperator u v (pairOperator u v (c⁻¹ • (fun i => star (y i)))) =
        (fun i => star (y i)) := by
      rw [hAA, smul_smul, mul_inv_cancel₀ hc, one_smul]
    have hmem := conjugate_image_mem u v (pairOperator u v (c⁻¹ • (fun i => star (y i))))
    simpa only [hreturn, star_star] using hmem
  have hdim := finrank_range_le_card (R := ℍ)
    ![(fun i => star (u i)), (fun i => star (v i))]
  change Module.finrank ℍ
    (Submodule.span ℍ (Set.range ![(fun i => star (u i)), (fun i => star (v i))])) ≤ 2 at hdim
  rw [hspan] at hdim
  simpa using hdim

/-- Noncompact quaternionic displacement with distinguished scalar coordinate `none`. -/
-- Review role: SUPPORT | QuaternionicPairReturn.displacement
def displacement (u : ι → ℍ) : Matrix (Option ι) (Option ι) ℍ
  | some i, none => u i
  | none, some j => star (u j)
  | _, _ => 0

/-- Both blocks of the actual pair bracket are retained. -/
-- Review role: SUPPORT | QuaternionicPairReturn.pairStabilizer
def pairStabilizer (u v : ι → ℍ) : Matrix (Option ι) (Option ι) ℍ
  | some i, some j => pairBlock u v i j
  | none, none => pairCorrection u v
  | _, _ => 0

omit [DecidableEq ι] in
-- Review role: SUPPORT | QuaternionicPairReturn.displacement_commutator
lemma displacement_commutator (u v : ι → ℍ) :
    displacement u * displacement v - displacement v * displacement u =
      pairStabilizer u v := by
  funext i j
  cases i <;> cases j <;>
    simp [displacement, pairStabilizer, pairBlock, pairCorrection, Matrix.mul_apply,
      Fintype.sum_option, Finset.sum_sub_distrib]

omit [DecidableEq ι] in
/-- The full tangent action calculated from the same double commutator is A x - x a. -/
-- Review role: BRIDGE | QuaternionicPairReturn.double_commutator_tangent
theorem double_commutator_tangent (u v x : ι → ℍ) (i : ι) :
    ((displacement u * displacement v - displacement v * displacement u) *
        displacement x - displacement x *
        (displacement u * displacement v - displacement v * displacement u))
      (some i) none =
      tangentAction (pairOperator u v) (pairCorrection u v) x i := by
  rw [displacement_commutator]
  simp [displacement, pairStabilizer, Matrix.mul_apply, Fintype.sum_option,
    tangentAction, pairOperator_apply, rightScalar]

end Pair
end Drk.FPL.QuaternionicPairReturn
