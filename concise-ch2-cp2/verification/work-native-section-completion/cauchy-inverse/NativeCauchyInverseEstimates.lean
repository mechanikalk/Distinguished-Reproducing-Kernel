import NativeGaussianRationalField

/-! Concrete inverse/distance estimates in Gaussian rationals. The norm is the
squared modulus; no norm, ordered-field or inverse law is supplied as a premise. -/
set_option genInjectivity false
set_option backward.match.sparseCases false
set_option maxHeartbeats 0
namespace Concise.NativeCauchyInverseEstimates
open NativeGaussianRational (Scalar norm norm_nonneg square_nonneg)

theorem norm_zero : norm (0 : Scalar) = 0 := by
  change (0 : Rat)*0+0*0=0
  grind

theorem norm_one : norm (1 : Scalar) = 1 := by
  change (1 : Rat)*1+0*0=1
  grind

theorem norm_sub_self (a : Scalar) : norm (a-a) = 0 := by
  rw [show a-a=0 by grind, norm_zero]

theorem norm_sub_zero (a : Scalar) : norm (a-0) = norm a := by
  rw [show a-0=a by grind]

theorem norm_sub_swap (a b : Scalar) : norm (a-b) = norm (b-a) := by
  have h : a-b = -(b-a) := by grind
  rw [h]
  exact NativeGaussianRational.norm_neg _

theorem norm_add_le (a b : Scalar) : norm (a+b) ≤ 2*(norm a+norm b) := by
  have hr := square_nonneg (a.re-b.re)
  have hi := square_nonneg (a.im-b.im)
  change norm (NativeGaussianRational.add a b) ≤ _
  simp only [norm,NativeGaussianRational.add]
  grind

theorem norm_le_dist (a b : Scalar) : norm a ≤ 2*(norm (a-b)+norm b) := by
  have h := norm_add_le (a-b) b
  rw [show a-b+b=a by grind] at h
  exact h

theorem norm_mul (a b : Scalar) : norm (a*b) = norm a * norm b :=
  NativeGaussianRational.norm_mul a b

theorem norm_inv (a : Scalar) : norm a⁻¹ = (norm a)⁻¹ := by
  by_cases ha : a=0
  · subst a
    rw [show (0 : Scalar)⁻¹=0 from NativeGaussianRational.inv_zero,norm_zero,Rat.inv_zero]
  · have hn := congrArg norm (NativeGaussianRational.mul_inv_cancel ha)
    change norm (a*a⁻¹)=norm (1 : Scalar) at hn
    rw [norm_mul,norm_one] at hn
    have hz := NativeGaussianRational.norm_ne_zero ha
    grind

theorem inverse_difference (a b : Scalar) (ha : a ≠ 0) (hb : b ≠ 0) :
    a⁻¹-b⁻¹ = (b-a)*(a⁻¹*b⁻¹) := by
  have hia : a*a⁻¹=1 := NativeGaussianRational.mul_inv_cancel ha
  have hib : b*b⁻¹=1 := NativeGaussianRational.mul_inv_cancel hb
  grind

theorem norm_inverse_difference (a b : Scalar) (ha : a ≠ 0) (hb : b ≠ 0) :
    norm (a⁻¹-b⁻¹) = norm (a-b) / (norm a * norm b) := by
  rw [inverse_difference a b ha hb,norm_mul,
    norm_mul,norm_inv,norm_inv,norm_sub_swap b a]
  grind

theorem norm_inverse_difference_cross (a b : Scalar) (ha : a ≠ 0) (hb : b ≠ 0) :
    norm (a⁻¹-b⁻¹)*(norm a * norm b) = norm (a-b) := by
  rw [norm_inverse_difference a b ha hb]
  have hna := NativeGaussianRational.norm_ne_zero ha
  have hnb := NativeGaussianRational.norm_ne_zero hb
  grind

theorem nonzero_of_lower {a : Scalar} {d : Rat} (hd : 0 < d) (ha : d ≤ norm a) : a ≠ 0 := by
  intro h
  subst a
  rw [norm_zero] at ha
  grind

/-- Distances of inverses are controlled once both points are bounded away from zero. -/
theorem inverse_difference_small (a b : Scalar) (d epsilon : Rat)
    (hd : 0 < d) (ha : d ≤ norm a) (hb : d ≤ norm b)
    (hab : norm (a-b) < epsilon*(d*d)) : norm (a⁻¹-b⁻¹) < epsilon := by
  have hda := Rat.mul_le_mul_of_nonneg_right ha (Rat.le_of_lt hd)
  have hdb := Rat.mul_le_mul_of_nonneg_left hb (norm_nonneg a)
  have hl : d*d ≤ norm a*norm b := by grind only
  have hm := Rat.mul_le_mul_of_nonneg_left hl (norm_nonneg (a⁻¹-b⁻¹))
  rw [norm_inverse_difference_cross a b (nonzero_of_lower hd ha) (nonzero_of_lower hd hb)] at hm
  have ht : norm (a⁻¹-b⁻¹)*(d*d) < epsilon*(d*d) := by grind only
  exact Rat.lt_of_mul_lt_mul_right ht (Rat.mul_nonneg (Rat.le_of_lt hd) (Rat.le_of_lt hd))

end Concise.NativeCauchyInverseEstimates
