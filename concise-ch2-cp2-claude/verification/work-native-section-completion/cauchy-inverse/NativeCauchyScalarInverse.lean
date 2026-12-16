import NativeCauchyScalarQuotient
import NativeCauchyTotalInverseValues

/-! Actual total inverse on the concrete quotient of Gaussian Cauchy sequences.
The representative branch is explicit and well-defined; both nonzero inverse
laws are proved from the sequence estimates, not supplied as class fields. -/
set_option genInjectivity false
set_option backward.match.sparseCases false
set_option maxHeartbeats 0
namespace Concise.NativeCauchyScalarInverse
open NativeGaussianRational (Scalar)
open NativeCauchyScalars

noncomputable def sequenceInverse (a : Sequence) : Sequence :=
  ⟨NativeCauchyTotalInverseValues.values a.values,NativeCauchyTotalInverseValues.values_cauchy a.cauchy⟩

noncomputable def inverse : CompletedScalar → CompletedScalar :=
  Quotient.lift (fun a => ofSequence (sequenceInverse a)) (fun a b h =>
    (ofSequence_eq_iff _ _).mpr
      (NativeCauchyTotalInverseValues.values_equivalent a.cauchy b.cauchy h))

theorem inverse_ofSequence (a : Sequence) : inverse (ofSequence a) = ofSequence (sequenceInverse a) := rfl

theorem inverse_zero : inverse zero = zero := by
  change ofSequence (sequenceInverse (sequenceConstant 0))=ofSequence (sequenceConstant 0)
  apply ofSequence_eq_of_values_eq
  exact NativeCauchyTotalInverseValues.values_zero

theorem inverse_embed (a : Scalar) : inverse (embed a) = embed a⁻¹ := by
  apply ofSequence_eq_of_values_eq
  exact NativeCauchyTotalInverseValues.values_constant a

theorem inverse_mul_cancel (a : CompletedScalar) (ha : a ≠ zero) : mul (inverse a) a = one := by
  revert ha
  refine Quotient.inductionOn a ?_
  intro a ha
  change ofSequence (sequenceMul (sequenceInverse a) a) = ofSequence (sequenceConstant 1)
  apply (ofSequence_eq_iff _ _).mpr
  have hn : ¬ Equivalent a.values (constant 0) := fun h =>
    ha ((ofSequence_eq_iff a (sequenceConstant 0)).mpr h)
  exact NativeCauchyTotalInverseValues.values_mul_equivalent_one a.cauchy hn

theorem mul_inverse_cancel (a : CompletedScalar) (ha : a ≠ zero) : mul a (inverse a) = one := by
  rw [mul_comm]
  exact inverse_mul_cancel a ha

theorem inverse_unique (a b : CompletedScalar) (ha : a ≠ zero) (hab : mul a b = one) : b = inverse a := by
  calc
    b = mul one b := (one_mul b).symm
    _ = mul (mul (inverse a) a) b := by rw [inverse_mul_cancel a ha]
    _ = mul (inverse a) (mul a b) := mul_assoc _ _ _
    _ = mul (inverse a) one := congrArg (mul (inverse a)) hab
    _ = inverse a := mul_one _

theorem inverse_nonzero (a : CompletedScalar) (ha : a ≠ zero) : inverse a ≠ zero := by
  intro hz
  have h := inverse_mul_cancel a ha
  rw [hz,zero_mul] at h
  exact zero_ne_one h

theorem inverse_inverse (a : CompletedScalar) : inverse (inverse a) = a := by
  classical
  by_cases ha : a=zero
  · rw [ha,inverse_zero,inverse_zero]
  · exact (inverse_unique (inverse a) a (inverse_nonzero a ha) (inverse_mul_cancel a ha)).symm

theorem inverse_one : inverse one = one := by
  exact (inverse_unique one one (fun h => zero_ne_one h.symm) (one_mul one)).symm

end Concise.NativeCauchyScalarInverse
