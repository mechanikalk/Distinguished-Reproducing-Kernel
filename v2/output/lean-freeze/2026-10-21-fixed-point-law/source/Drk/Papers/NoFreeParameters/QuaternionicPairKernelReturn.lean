import Drk.Papers.NoFreeParameters.QuaternionicPairReturn
import Drk.Papers.NoFreeParameters.QuaternionicCoordinateRestriction

/-!
Exact return of the existing quaternion-valued coordinate kernels supplies the
quadratic for the same calculated full tangent pair. No separate norm, skewness,
trace-balance, quadratic or carrier-rank hypothesis enters the kernel endpoints.

The compact diagonal is (1 + radius)^3 and the inverse diagonal is
(1 - radius)^(-3). Equality of the full kernel values implies equality of these
real values and hence preservation of the same radius. Skewness is calculated
from both quaternionic pair blocks. Polarization and positive definiteness then
force Q^2 = -I, and QuaternionicPairReturn gives quaternionic dimension at most two.

The kernels are exactly QuaternionicCoordinateRestriction.compactKernel and
inverseKernel, including their existing order and normalization. This connects
this explicit kernel-return construction; it does not identify every quaternionic
reproductive realization with either kernel. The carrier is the full tangent H^m,
with no claim about boundary-horizontal restriction or primitive boundary descent.
-/
noncomputable section
namespace Drk.FPL.QuaternionicPairKernelReturn
open Quaternion QuaternionicPairReturn QuaternionicCoordinateRestriction
open scoped BigOperators
variable {ι : Type*} [Fintype ι]

-- Review role: SUPPORT | QuaternionicPairKernelReturn.gram
def gram (x y : ι → ℍ) : ℝ := ∑ i, (star (x i) * y i).re

-- Review role: SUPPORT | QuaternionicPairKernelReturn.generator
def generator (u v x : ι → ℍ) : ι → ℍ :=
  tangentAction (pairOperator u v) (pairCorrection u v) x

private lemma re_sum (f : ι → ℍ) : (∑ i, f i).re = ∑ i, (f i).re :=
  map_sum (QuaternionAlgebra.reₗ (-1 : ℝ) 0 (-1)) f Finset.univ

private lemma re_mul_comm (a b : ℍ) : (a * b).re = (b * a).re := by
  simp [Quaternion.re_mul]
  ring

omit [Fintype ι] in
private lemma block_star (u v : ι → ℍ) (i j : ι) :
    star (pairBlock u v i j) = -pairBlock u v j i := by
  simp [pairBlock]

private lemma correction_star (u v : ι → ℍ) :
    star (pairCorrection u v) = -pairCorrection u v := by
  simp only [pairCorrection, star_sum, star_sub, star_mul, star_star, Finset.sum_sub_distrib]
  abel

private lemma left_skew (u v x y : ι → ℍ) :
    gram (pairOperator u v x) y = -gram x (pairOperator u v y) := by
  simp only [gram, pairOperator_apply, star_sum, Finset.sum_mul, star_mul,
    block_star, mul_neg, neg_mul, Quaternion.re_neg, re_sum, Finset.sum_neg_distrib,
    Finset.mul_sum]
  rw [Finset.sum_comm]
  simp only [mul_assoc]

private lemma right_skew (a : ℍ) (ha : star a = -a) (x y : ι → ℍ) :
    gram (rightScalar a x) y = -gram x (rightScalar a y) := by
  simp only [gram, rightScalar, star_mul, ha, neg_mul, Quaternion.re_neg,
    Finset.sum_neg_distrib]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  rw [mul_assoc, re_mul_comm a (star (x i) * y i), mul_assoc]

private lemma gram_sub_left (x y z : ι → ℍ) : gram (x-y) z = gram x z - gram y z := by
  simp [gram, sub_mul, Finset.sum_sub_distrib]

private lemma gram_sub_right (x y z : ι → ℍ) : gram x (y-z) = gram x y - gram x z := by
  simp [gram, mul_sub, Finset.sum_sub_distrib]

/-- The real skewness is calculated from both blocks of the actual pair. -/
-- Review role: BRIDGE | QuaternionicPairKernelReturn.generator_skew
theorem generator_skew (u v x y : ι → ℍ) :
    gram (generator u v x) y = -gram x (generator u v y) := by
  rw [generator, tangentAction, gram_sub_left, left_skew,
    right_skew _ (correction_star u v), generator, tangentAction, gram_sub_right]
  ring

private lemma generator_add (u v x y : ι → ℍ) :
    generator u v (x+y) = generator u v x + generator u v y := by
  simp only [generator, tangentAction, map_add]
  funext i
  simp only [Pi.sub_apply, Pi.add_apply, rightScalar, add_mul]
  abel

private lemma gram_self (x : ι → ℍ) : gram x x = QuaternionicCoordinateRestriction.radius x := by
  simp [gram, QuaternionicCoordinateRestriction.radius, Quaternion.star_mul_self]

private lemma radius_add (x y : ι → ℍ) :
    QuaternionicCoordinateRestriction.radius (x+y) =
      QuaternionicCoordinateRestriction.radius x + QuaternionicCoordinateRestriction.radius y +
        2 * gram x y := by
  simp only [QuaternionicCoordinateRestriction.radius, Pi.add_apply, normSq_add,
    Finset.sum_add_distrib, Finset.mul_sum, gram]
  congr 2
  funext i
  simp

private lemma gram_add_left (x y z : ι → ℍ) : gram (x+y) z = gram x z + gram y z := by
  simp [gram, add_mul, Finset.sum_add_distrib]

private lemma gram_eq_zero_all (x : ι → ℍ) (hx : ∀ y, gram x y = 0) : x = 0 := by
  have hr : ∑ i, normSq (x i) = 0 := by simpa [gram_self, QuaternionicCoordinateRestriction.radius] using hx x
  have hz := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => Quaternion.normSq_nonneg (a := x i))).mp hr
  funext i
  exact Quaternion.normSq_eq_zero.mp (hz i (Finset.mem_univ i))

-- Review role: BRIDGE | QuaternionicPairKernelReturn.quadratic_of_radius_return
theorem quadratic_of_radius_return (u v : ι → ℍ)
    (hreturn : ∀ x, QuaternionicCoordinateRestriction.radius (generator u v x) =
      QuaternionicCoordinateRestriction.radius x) (x : ι → ℍ) :
    generator u v (generator u v x) = (-1 : ℝ) • x := by
  have hgram (x y : ι → ℍ) : gram (generator u v x) (generator u v y) = gram x y := by
    have h := hreturn (x+y)
    rw [generator_add, radius_add, radius_add, hreturn x, hreturn y] at h
    linarith
  have hz : generator u v (generator u v x) + x = 0 := by
    apply gram_eq_zero_all
    intro y
    rw [gram_add_left, generator_skew, hgram]
    ring
  have he : generator u v (generator u v x) = -x := eq_neg_of_add_eq_zero_left hz
  rw [he]
  funext i
  apply Quaternion.ext <;> simp

-- Review role: BRIDGE | QuaternionicPairKernelReturn.compact_diagonal
theorem compact_diagonal (x : ι → ℍ) :
    compactKernel x x = (((1 + radius x) ^ 3 : ℝ) : ℍ) := by
  have h : (1 : ℍ) + ∑ i, x i * star (x i) = ((1 + radius x : ℝ) : ℍ) := by
    have hs := (map_sum (algebraMap ℝ ℍ) (fun i => normSq (x i)) Finset.univ).symm
    simp only [Quaternion.algebraMap_def] at hs
    simpa only [self_mul_star, radius, coe_add, coe_one] using congrArg (fun q : ℍ => 1 + q) hs
  rw [compactKernel, h]
  simp only [normSq_coe, Quaternion.smul_coe]
  congr 1

private theorem compact_radius_of_diagonal_return (F : (ι → ℍ) → (ι → ℍ))
    (x : ι → ℍ) (h : compactKernel (F x) (F x) = compactKernel x x) :
    radius (F x) = radius x := by
  rw [compact_diagonal, compact_diagonal] at h
  have hc := congrArg (fun q : ℍ => q.re) h
  simp only [Quaternion.re_coe] at hc
  have he := (show Odd 3 by decide).pow_injective hc
  linarith

-- Review role: BRIDGE | QuaternionicPairKernelReturn.inverse_diagonal
theorem inverse_diagonal (x : ι → ℍ) :
    inverseKernel x x = (((1 - radius x)⁻¹ ^ 3 : ℝ) : ℍ) := by
  have h : (1 : ℍ) - ∑ i, star (x i) * x i = ((1 - radius x : ℝ) : ℍ) := by
    have hs := (map_sum (algebraMap ℝ ℍ) (fun i => normSq (x i)) Finset.univ).symm
    simp only [Quaternion.algebraMap_def] at hs
    simpa only [star_mul_self, radius, coe_sub, coe_one] using congrArg (fun q : ℍ => 1 - q) hs
  rw [inverseKernel, h]
  simp only [normSq_coe, star_coe, Quaternion.smul_coe]
  congr 1
  by_cases hz : 1 - radius x = 0
  · simp [hz]
  · field_simp

private theorem inverse_radius_of_diagonal_return (F : (ι → ℍ) → (ι → ℍ))
    (x : ι → ℍ) (h : inverseKernel (F x) (F x) = inverseKernel x x) :
    radius (F x) = radius x := by
  rw [inverse_diagonal, inverse_diagonal] at h
  have hc := congrArg (fun q : ℍ => q.re) h
  simp only [Quaternion.re_coe] at hc
  have he := (show Odd 3 by decide).pow_injective hc
  have hsub := inv_injective he
  linarith

/-- Full-valued compact kernel return supplies the quadratic of this same pair. -/
-- Review role: MAIN | QuaternionicPairKernelReturn.quadratic_of_compact_kernel_return
theorem quadratic_of_compact_kernel_return (u v : ι → ℍ)
    (hreturn : ∀ x y, compactKernel (generator u v x) (generator u v y) = compactKernel x y)
    (x : ι → ℍ) : generator u v (generator u v x) = (-1 : ℝ) • x :=
  quadratic_of_radius_return u v
    (fun z => compact_radius_of_diagonal_return (generator u v) z (hreturn z z)) x

/-- Full-valued inverse kernel return supplies the quadratic, including the total
formula at zero denominators; no change of kernel or ball-support premise occurs. -/
-- Review role: MAIN | QuaternionicPairKernelReturn.quadratic_of_inverse_kernel_return
theorem quadratic_of_inverse_kernel_return (u v : ι → ℍ)
    (hreturn : ∀ x y, inverseKernel (generator u v x) (generator u v y) = inverseKernel x y)
    (x : ι → ℍ) : generator u v (generator u v x) = (-1 : ℝ) • x :=
  quadratic_of_radius_return u v
    (fun z => inverse_radius_of_diagonal_return (generator u v) z (hreturn z z)) x

/-- The actual compact kernel return, with the computed pair action, bounds the
full quaternionic tangent dimension without an independent quadratic premise. -/
-- Review role: MAIN | QuaternionicPairKernelReturn.dimension_le_two_of_compact_kernel_return
theorem dimension_le_two_of_compact_kernel_return (u v : ι → ℍ)
    (hreturn : ∀ x y, compactKernel (generator u v x) (generator u v y) = compactKernel x y) :
    Fintype.card ι ≤ 2 := by
  classical
  exact QuaternionicPairReturn.dimension_le_two u v (-1) (by norm_num)
    (quadratic_of_compact_kernel_return u v hreturn)

/-- The same connection for the existing literal inverse cubic. -/
-- Review role: MAIN | QuaternionicPairKernelReturn.dimension_le_two_of_inverse_kernel_return
theorem dimension_le_two_of_inverse_kernel_return (u v : ι → ℍ)
    (hreturn : ∀ x y, inverseKernel (generator u v x) (generator u v y) = inverseKernel x y) :
    Fintype.card ι ≤ 2 := by
  classical
  exact QuaternionicPairReturn.dimension_le_two u v (-1) (by norm_num)
    (quadratic_of_inverse_kernel_return u v hreturn)

end Drk.FPL.QuaternionicPairKernelReturn
