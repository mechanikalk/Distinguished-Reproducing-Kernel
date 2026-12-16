import NativeDatumGaussianIntegers
import NativeJointOperatorReflectionQuotient

/-! The existing action quotient is identified with the concrete integer
normal forms. This proves anisotropy for a fully constructed G/J/K instance,
without silently replacing the old quotient by rational or complex scalars. -/
namespace Concise.NativeDatumGaussianQuotient
open NativeJointOperatorScalarsCore NativeJointOperatorReflectionCore
open NativeDatumGaussianIntegers

abbrev Scalar := NativeJointOperatorScalarsQuotient.Scalar pointGroup quarterTurn

def coefficients : Scalar → Gaussian := Quotient.lift
  NativeDatumGaussianIntegers.coefficients
  (fun a b h => (equivalent_iff_coefficients a b).mp h)

def fromCoefficients (x : Gaussian) : Scalar := NativeJointOperatorScalarsQuotient.ofWord pointGroup quarterTurn (quote x)

theorem coefficients_ofWord (a : ScalarWord) :
    coefficients (NativeJointOperatorScalarsQuotient.ofWord pointGroup quarterTurn a) = NativeDatumGaussianIntegers.coefficients a := rfl

theorem coefficients_fromCoefficients (x : Gaussian) : coefficients (fromCoefficients x) = x :=
  coefficients_quote x

theorem fromCoefficients_coefficients (x : Scalar) : fromCoefficients (coefficients x) = x := by
  induction x using Quotient.inductionOn with
  | h a => exact Quotient.sound (ScalarWord.equivalent_symm pointGroup quarterTurn (normal_form a))

theorem coefficients_injective (x y : Scalar) (h : coefficients x = coefficients y) : x = y :=
  (fromCoefficients_coefficients x).symm.trans
    ((congrArg fromCoefficients h).trans (fromCoefficients_coefficients y))

theorem coefficients_zero : coefficients (NativeJointOperatorScalarsQuotient.zero pointGroup quarterTurn) = zero := rfl
theorem coefficients_one : coefficients (NativeJointOperatorScalarsQuotient.one pointGroup quarterTurn) = one := rfl
theorem coefficients_imag : coefficients (NativeJointOperatorScalarsQuotient.imag pointGroup quarterTurn) = imag := rfl

theorem coefficients_neg (x : Scalar) :
    coefficients (NativeJointOperatorScalarsQuotient.neg pointGroup quarterTurn x) = neg (coefficients x) := by
  induction x using Quotient.inductionOn with
  | h a => rfl

theorem coefficients_add (x y : Scalar) :
    coefficients (NativeJointOperatorScalarsQuotient.add pointGroup quarterTurn x y) = add (coefficients x) (coefficients y) := by
  exact Quotient.inductionOn₂ x y (fun _ _ => rfl)

theorem coefficients_mul (x y : Scalar) :
    coefficients (NativeJointOperatorScalarsQuotient.mul pointGroup quarterTurn x y) = mul (coefficients x) (coefficients y) := by
  exact Quotient.inductionOn₂ x y (fun _ _ => rfl)

theorem coefficients_star (x : Scalar) :
    coefficients (NativeJointOperatorReflectionQuotient.star pointGroup quarterTurn reflection x) = star (coefficients x) := by
  induction x using Quotient.inductionOn with
  | h a => exact coefficients_conjugate a

theorem compact_anisotropy (x y : Scalar)
    (h : NativeJointOperatorScalarsQuotient.add pointGroup quarterTurn
      (NativeJointOperatorScalarsQuotient.mul pointGroup quarterTurn (NativeJointOperatorReflectionQuotient.star pointGroup quarterTurn reflection x) x)
      (NativeJointOperatorScalarsQuotient.mul pointGroup quarterTurn (NativeJointOperatorReflectionQuotient.star pointGroup quarterTurn reflection y) y) =
      NativeJointOperatorScalarsQuotient.zero pointGroup quarterTurn) :
    x = NativeJointOperatorScalarsQuotient.zero pointGroup quarterTurn ∧ y = NativeJointOperatorScalarsQuotient.zero pointGroup quarterTurn := by
  have hc := congrArg coefficients h
  rw [coefficients_add,coefficients_mul,coefficients_mul,
    coefficients_star,coefficients_star,coefficients_zero,star_mul_self,star_mul_self] at hc
  have hn := congrArg Prod.fst hc
  have hp := NativeDatumGaussianIntegers.compact_anisotropy (coefficients x) (coefficients y) hn
  exact ⟨coefficients_injective x _ hp.1, coefficients_injective y _ hp.2⟩

theorem no_zero_divisors (x y : Scalar)
    (h : NativeJointOperatorScalarsQuotient.mul pointGroup quarterTurn x y =
      NativeJointOperatorScalarsQuotient.zero pointGroup quarterTurn) :
    x = NativeJointOperatorScalarsQuotient.zero pointGroup quarterTurn ∨
      y = NativeJointOperatorScalarsQuotient.zero pointGroup quarterTurn := by
  have hc := congrArg coefficients h
  rw [coefficients_mul,coefficients_zero] at hc
  exact (NativeDatumGaussianIntegers.no_zero_divisors _ _ hc).elim
    (fun hx => Or.inl (coefficients_injective x _ hx))
    (fun hy => Or.inr (coefficients_injective y _ hy))

theorem nontrivial : NativeJointOperatorScalarsQuotient.one pointGroup quarterTurn ≠ NativeJointOperatorScalarsQuotient.zero pointGroup quarterTurn := by
  intro h
  exact one_ne_zero (congrArg coefficients h)

/-- The formal i²=-1 carrier has no reciprocal of two. Extending it to a field
requires a separately justified extension of the generated presentation. -/
theorem two_has_no_inverse (x : Scalar) :
    NativeJointOperatorScalarsQuotient.mul pointGroup quarterTurn
      (NativeJointOperatorScalarsQuotient.add pointGroup quarterTurn (NativeJointOperatorScalarsQuotient.one pointGroup quarterTurn) (NativeJointOperatorScalarsQuotient.one pointGroup quarterTurn)) x ≠
      NativeJointOperatorScalarsQuotient.one pointGroup quarterTurn := by
  intro h
  have hc := congrArg coefficients h
  rw [coefficients_mul,coefficients_add,coefficients_one] at hc
  exact NativeDatumGaussianIntegers.two_has_no_inverse (coefficients x) hc

end Concise.NativeDatumGaussianQuotient
