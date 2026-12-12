import NativeCauchyScalarQuotient

/-! Anisotropy derived on the concrete Gaussian Cauchy-sequence quotient.
Pointwise rational nonnegativity forces each component of a null sum of norms
to be null-equivalent. No ordered/positive-field interface is supplied. -/
set_option genInjectivity false
namespace Concise.NativeCauchyScalarPositive
open NativeGaussianRational (Scalar norm ofRat)
open NativeCauchyScalars

theorem norm_sub_zero (a : Scalar) : norm (a-0) = norm a := by
  rw [show a-0=a by grind]

theorem norm_sum_small (a b : Scalar) (epsilon : Rat) (he : 0 < epsilon)
    (h : norm (NativeGaussianRational.star a*a+NativeGaussianRational.star b*b) < epsilon*epsilon) :
    norm a < epsilon ∧ norm b < epsilon := by
  have ha : NativeGaussianRational.star a*a = ofRat (norm a) := NativeGaussianRational.star_mul_self a
  have hb : NativeGaussianRational.star b*b = ofRat (norm b) := NativeGaussianRational.star_mul_self b
  rw [ha,hb,← NativeGaussianRational.ofRat_add,NativeHyperbolicRemainderBounds.norm_ofRat] at h
  have hna := NativeGaussianRational.norm_nonneg a
  have hnb := NativeGaussianRational.norm_nonneg b
  have hs : norm a+norm b < epsilon := by
    by_cases hs : norm a+norm b < epsilon
    · exact hs
    · have hlow : 0 ≤ norm a+norm b-epsilon := by grind only
      have hhigh : 0 ≤ norm a+norm b+epsilon := by grind only
      have hprod := Rat.mul_nonneg hlow hhigh
      simp only [Rat.pow_succ,Rat.pow_zero] at h
      grind only
  exact ⟨by grind only,by grind only⟩

theorem equivalent_components {f g : Seq}
    (h : Equivalent (fun n => NativeGaussianRational.star (f n)*f n+
      NativeGaussianRational.star (g n)*g n) (constant 0)) :
    Equivalent f (constant 0) ∧ Equivalent g (constant 0) := by
  have hsmall (epsilon : Rat) (he : 0 < epsilon) :
      ∃ N : Nat, ∀ n, N ≤ n → norm (f n) < epsilon ∧ norm (g n) < epsilon := by
    obtain ⟨N,hN⟩ := h (epsilon*epsilon) (Rat.mul_pos he he)
    refine ⟨N,fun n hn => ?_⟩
    have ht := hN n hn
    change norm ((NativeGaussianRational.star (f n)*f n+
      NativeGaussianRational.star (g n)*g n)-0) < epsilon*epsilon at ht
    rw [norm_sub_zero] at ht
    exact norm_sum_small (f n) (g n) epsilon he ht
  constructor
  · intro epsilon he
    obtain ⟨N,hN⟩ := hsmall epsilon he
    refine ⟨N,fun n hn => ?_⟩
    change norm (f n-0) < epsilon
    rw [norm_sub_zero]
    exact (hN n hn).1
  · intro epsilon he
    obtain ⟨N,hN⟩ := hsmall epsilon he
    refine ⟨N,fun n hn => ?_⟩
    change norm (g n-0) < epsilon
    rw [norm_sub_zero]
    exact (hN n hn).2

/-- Actual two-coordinate anisotropy on the constructed quotient carrier. -/
theorem anisotropy (a b : CompletedScalar)
    (h : add (mul (star a) a) (mul (star b) b) = zero) : a = zero ∧ b = zero := by
  revert h
  refine Quotient.inductionOn₂ a b ?_
  intro a b h
  have heq : Equivalent (fun n => NativeGaussianRational.star (a.values n)*a.values n+
      NativeGaussianRational.star (b.values n)*b.values n) (constant 0) :=
    (ofSequence_eq_iff (sequenceAdd (sequenceMul (sequenceStar a) a)
      (sequenceMul (sequenceStar b) b)) (sequenceConstant 0)).mp h
  have hz := equivalent_components heq
  exact ⟨(ofSequence_eq_iff a (sequenceConstant 0)).mpr hz.1,
    (ofSequence_eq_iff b (sequenceConstant 0)).mpr hz.2⟩

theorem star_mul_self_zero (a : CompletedScalar) (h : mul (star a) a = zero) : a = zero := by
  have hz : add (mul (star a) a) (mul (star zero) zero) = zero := by
    rw [h,star_zero,zero_mul,zero_add]
  exact (anisotropy a zero hz).1

end Concise.NativeCauchyScalarPositive
