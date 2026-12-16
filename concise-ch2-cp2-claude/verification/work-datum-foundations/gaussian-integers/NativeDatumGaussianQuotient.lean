import NativeDatumGaussianIntegers
import NativeJointOperatorReflectionQuotient

/-! The existing action quotient is identified with the concrete integer
normal forms. This proves anisotropy for a fully constructed G/J/K instance,
without silently replacing the old quotient by rational or complex scalars. -/
namespace Concise.NativeDatumGaussianQuotient
open NativeJointOperatorScalarsCore NativeJointOperatorReflectionCore
open NativeDatumGaussianIntegers
namespace Q := NativeJointOperatorScalarsQuotient
namespace R := NativeJointOperatorReflectionQuotient

abbrev Scalar := Q.Scalar pointGroup quarterTurn

def coefficients : Scalar → Gaussian := Quotient.lift
  NativeDatumGaussianIntegers.coefficients
  (fun a b h => (equivalent_iff_coefficients a b).mp h)

def fromCoefficients (x : Gaussian) : Scalar := Q.ofWord pointGroup quarterTurn (quote x)

theorem coefficients_ofWord (a : ScalarWord) :
    coefficients (Q.ofWord pointGroup quarterTurn a) = NativeDatumGaussianIntegers.coefficients a := rfl

theorem coefficients_fromCoefficients (x : Gaussian) : coefficients (fromCoefficients x) = x :=
  coefficients_quote x

theorem fromCoefficients_coefficients (x : Scalar) : fromCoefficients (coefficients x) = x := by
  induction x using Quotient.inductionOn with
  | h a => exact Quotient.sound (ScalarWord.equivalent_symm (normal_form a))

theorem coefficients_injective (x y : Scalar) (h : coefficients x = coefficients y) : x = y :=
  (fromCoefficients_coefficients x).symm.trans
    ((congrArg fromCoefficients h).trans (fromCoefficients_coefficients y))

theorem coefficients_zero : coefficients (Q.zero pointGroup quarterTurn) = zero := rfl
theorem coefficients_one : coefficients (Q.one pointGroup quarterTurn) = one := rfl
theorem coefficients_imag : coefficients (Q.imag pointGroup quarterTurn) = imag := rfl

theorem coefficients_neg (x : Scalar) :
    coefficients (Q.neg pointGroup quarterTurn x) = neg (coefficients x) := by
  induction x using Quotient.inductionOn with
  | h a => rfl

theorem coefficients_add (x y : Scalar) :
    coefficients (Q.add pointGroup quarterTurn x y) = add (coefficients x) (coefficients y) := by
  exact Quotient.inductionOn₂ x y (fun _ _ => rfl)

theorem coefficients_mul (x y : Scalar) :
    coefficients (Q.mul pointGroup quarterTurn x y) = mul (coefficients x) (coefficients y) := by
  exact Quotient.inductionOn₂ x y (fun _ _ => rfl)

theorem coefficients_star (x : Scalar) :
    coefficients (R.star pointGroup quarterTurn reflection x) = star (coefficients x) := by
  induction x using Quotient.inductionOn with
  | h a => exact coefficients_conjugate a

theorem compact_anisotropy (x y : Scalar)
    (h : Q.add pointGroup quarterTurn
      (Q.mul pointGroup quarterTurn (R.star pointGroup quarterTurn reflection x) x)
      (Q.mul pointGroup quarterTurn (R.star pointGroup quarterTurn reflection y) y) =
      Q.zero pointGroup quarterTurn) :
    x = Q.zero pointGroup quarterTurn ∧ y = Q.zero pointGroup quarterTurn := by
  have hc := congrArg coefficients h
  rw [coefficients_add,coefficients_mul,coefficients_mul,
    coefficients_star,coefficients_star,coefficients_zero,star_mul_self,star_mul_self] at hc
  have hn := congrArg Prod.fst hc
  have hp := NativeDatumGaussianIntegers.compact_anisotropy (coefficients x) (coefficients y) hn
  exact ⟨coefficients_injective x _ hp.1, coefficients_injective y _ hp.2⟩

theorem nontrivial : Q.one pointGroup quarterTurn ≠ Q.zero pointGroup quarterTurn := by
  intro h
  exact one_ne_zero (congrArg coefficients h)

/-- The formal i²=-1 carrier has no reciprocal of two. Extending it to a field
requires a separately justified extension of the generated presentation. -/
theorem two_has_no_inverse (x : Scalar) :
    Q.mul pointGroup quarterTurn
      (Q.add pointGroup quarterTurn (Q.one pointGroup quarterTurn) (Q.one pointGroup quarterTurn)) x ≠
      Q.one pointGroup quarterTurn := by
  intro h
  have hc := congrArg coefficients h
  rw [coefficients_mul,coefficients_add,coefficients_one] at hc
  exact NativeDatumGaussianIntegers.two_has_no_inverse (coefficients x) hc

end Concise.NativeDatumGaussianQuotient
