import NativeCauchyScalarRing
import NativeCauchyScalarInverse

/-! Field structure on the actual Gaussian Cauchy quotient, assembled from the
proved ring and total inverse laws. No field law or completeness premise is
assumed of this concrete carrier. -/
set_option genInjectivity false
set_option backward.match.sparseCases false
set_option maxHeartbeats 0
namespace Concise.NativeCauchyScalars
open NativeCauchyScalarInverse (inverse)

noncomputable def divide (a b : CompletedScalar) : CompletedScalar := mul a (inverse b)

noncomputable def zpower (a : CompletedScalar) : Int → CompletedScalar
  | .ofNat n => power a n
  | .negSucc n => inverse (power a (n+1))

theorem zpower_neg (a : CompletedScalar) (n : Int) : zpower a (-n) = inverse (zpower a n) := by
  cases n with
  | ofNat n =>
    cases n with
    | zero => exact NativeCauchyScalarInverse.inverse_one.symm
    | succ n => rfl
  | negSucc n => exact (NativeCauchyScalarInverse.inverse_inverse _).symm

noncomputable instance field : Lean.Grind.Field CompletedScalar where
  toCommRing := commRing
  inv := inverse
  div := divide
  zpow := ⟨zpower⟩
  div_eq_mul_inv := by intros; rfl
  zero_ne_one := zero_ne_one
  inv_zero := NativeCauchyScalarInverse.inverse_zero
  mul_inv_cancel := by
    intro a ha
    exact NativeCauchyScalarInverse.mul_inverse_cancel a ha
  zpow_zero := by intros; rfl
  zpow_succ := by intros; rfl
  zpow_neg := zpower_neg

theorem embed_inverse (a : NativeGaussianRational.Scalar) : embed a⁻¹ = (embed a)⁻¹ :=
  (NativeCauchyScalarInverse.inverse_embed a).symm

theorem field_inverse_mul (a b : CompletedScalar) : (a*b)⁻¹ = a⁻¹*b⁻¹ :=
  Lean.Grind.Field.inv_mul a b

theorem star_inverse (a : CompletedScalar) : star a⁻¹ = (star a)⁻¹ := by
  classical
  by_cases ha : a=zero
  · subst a
    change star (inverse zero)=inverse (star zero)
    rw [NativeCauchyScalarInverse.inverse_zero,star_zero,NativeCauchyScalarInverse.inverse_zero]
  · have hs : star a ≠ zero := by
      intro h
      have hi := congrArg star h
      rw [star_involutive,star_zero] at hi
      exact ha hi
    have hp : mul (star a) (star (inverse a)) = one := by
      rw [← star_mul,NativeCauchyScalarInverse.mul_inverse_cancel a ha,star_one]
    exact NativeCauchyScalarInverse.inverse_unique (star a) (star (inverse a)) hs hp

theorem half_doubles : (2 : CompletedScalar)*(2 : CompletedScalar)⁻¹=1 :=
  NativeCauchyScalarInverse.mul_inverse_cancel _ two_ne_zero

end Concise.NativeCauchyScalars
