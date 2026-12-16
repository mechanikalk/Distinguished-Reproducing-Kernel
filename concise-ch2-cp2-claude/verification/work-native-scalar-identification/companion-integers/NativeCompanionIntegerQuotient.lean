import NativeScalarWordNormalForm
import NativeDatumGaussianQuotient
import NativeCompanionRationalAction

/-! Exact integer-scalar identification for the actual anti-linear native
companion, not the auxiliary Int×Int point action. Evaluating the actual
operators at firstAxis proves coefficient faithfulness. The explicit inverse
maps below preserve the old quotient's ring operations and reflected star.
No new law or faithfulness assumption is supplied. -/
set_option genInjectivity false
namespace Concise.NativeCompanionIntegerQuotient
open NativeJointOperatorScalarsCore NativeJointOperatorReflectionCore

abbrev G := NativeDatumPointGeometry.pointGroup
abbrev J := NativeDatumPointGeometry.quarterTurn
abbrev K := NativeDatumPointGeometry.reflection
abbrev Scalar := NativeJointOperatorScalarsQuotient.Scalar G J
abbrev Coefficients := NativeDatumGaussianIntegers.Gaussian

/-- Converse faithfulness uses the actual native first axis. -/
theorem equivalent_iff_coefficients (a b : ScalarWord) :
    ScalarWord.Equivalent G J a b ↔
      NativeDatumGaussianIntegers.coefficients a = NativeDatumGaussianIntegers.coefficients b := by
  constructor
  · intro h
    have hp := h NativeDatumPointGeometry.firstAxis
    rw [NativeCompanionRationalAction.word_action,NativeCompanionRationalAction.word_action] at hp
    exact NativeGaussianFractionPresentation.embedInteger_injective _ _
      (NativeCompanionRationalAction.firstAxis_separates _ _ hp)
  · exact NativeScalarWordNormalForm.equivalent_of_coefficients G J

theorem word_equivalence_matches_integer_presentation (a b : ScalarWord) :
    ScalarWord.Equivalent G J a b ↔
      ScalarWord.Equivalent NativeDatumGaussianIntegers.pointGroup NativeDatumGaussianIntegers.quarterTurn a b :=
  (equivalent_iff_coefficients a b).trans (NativeDatumGaussianIntegers.equivalent_iff_coefficients a b).symm

def coefficients : Scalar → Coefficients := Quotient.lift
  NativeDatumGaussianIntegers.coefficients (fun a b h => (equivalent_iff_coefficients a b).mp h)

def fromCoefficients (c : Coefficients) : Scalar :=
  NativeJointOperatorScalarsQuotient.ofWord G J (NativeDatumGaussianIntegers.quote c)

theorem coefficients_ofWord (a : ScalarWord) :
    coefficients (NativeJointOperatorScalarsQuotient.ofWord G J a) =
      NativeDatumGaussianIntegers.coefficients a := rfl

theorem coefficients_fromCoefficients (c : Coefficients) : coefficients (fromCoefficients c) = c :=
  NativeDatumGaussianIntegers.coefficients_quote c

theorem fromCoefficients_coefficients (a : Scalar) : fromCoefficients (coefficients a) = a := by
  induction a using Quotient.inductionOn with
  | h a => exact Quotient.sound (ScalarWord.equivalent_symm G J (NativeScalarWordNormalForm.normal_form G J a))

theorem coefficients_injective (a b : Scalar) (h : coefficients a = coefficients b) : a = b :=
  (fromCoefficients_coefficients a).symm.trans
    ((congrArg fromCoefficients h).trans (fromCoefficients_coefficients b))

theorem coefficients_zero : coefficients (NativeJointOperatorScalarsQuotient.zero G J) =
    NativeDatumGaussianIntegers.zero := rfl

theorem coefficients_one : coefficients (NativeJointOperatorScalarsQuotient.one G J) =
    NativeDatumGaussianIntegers.one := rfl

theorem coefficients_imag : coefficients (NativeJointOperatorScalarsQuotient.imag G J) =
    NativeDatumGaussianIntegers.imag := rfl

theorem coefficients_neg (a : Scalar) :
    coefficients (NativeJointOperatorScalarsQuotient.neg G J a) =
      NativeDatumGaussianIntegers.neg (coefficients a) := by
  exact Quotient.inductionOn a (fun _ => rfl)

theorem coefficients_add (a b : Scalar) :
    coefficients (NativeJointOperatorScalarsQuotient.add G J a b) =
      NativeDatumGaussianIntegers.add (coefficients a) (coefficients b) := by
  exact Quotient.inductionOn₂ a b (fun _ _ => rfl)

theorem coefficients_mul (a b : Scalar) :
    coefficients (NativeJointOperatorScalarsQuotient.mul G J a b) =
      NativeDatumGaussianIntegers.mul (coefficients a) (coefficients b) := by
  exact Quotient.inductionOn₂ a b (fun _ _ => rfl)

theorem coefficients_star (a : Scalar) :
    coefficients (NativeJointOperatorReflectionQuotient.star G J K a) =
      NativeDatumGaussianIntegers.star (coefficients a) := by
  exact Quotient.inductionOn a (fun a => NativeDatumGaussianIntegers.coefficients_conjugate a)

def toInteger (a : Scalar) : NativeDatumGaussianQuotient.Scalar :=
  NativeDatumGaussianQuotient.fromCoefficients (coefficients a)

def fromInteger (a : NativeDatumGaussianQuotient.Scalar) : Scalar :=
  fromCoefficients (NativeDatumGaussianQuotient.coefficients a)

theorem toInteger_fromInteger (a : NativeDatumGaussianQuotient.Scalar) : toInteger (fromInteger a) = a := by
  rw [toInteger,fromInteger,coefficients_fromCoefficients,NativeDatumGaussianQuotient.fromCoefficients_coefficients]

theorem fromInteger_toInteger (a : Scalar) : fromInteger (toInteger a) = a := by
  rw [fromInteger,toInteger,NativeDatumGaussianQuotient.coefficients_fromCoefficients,fromCoefficients_coefficients]

theorem toInteger_injective (a b : Scalar) (h : toInteger a = toInteger b) : a = b :=
  (fromInteger_toInteger a).symm.trans ((congrArg fromInteger h).trans (fromInteger_toInteger b))

theorem toInteger_ofWord (a : ScalarWord) :
    toInteger (NativeJointOperatorScalarsQuotient.ofWord G J a) =
      NativeJointOperatorScalarsQuotient.ofWord NativeDatumGaussianIntegers.pointGroup NativeDatumGaussianIntegers.quarterTurn a := by
  exact NativeDatumGaussianQuotient.fromCoefficients_coefficients
    (NativeJointOperatorScalarsQuotient.ofWord NativeDatumGaussianIntegers.pointGroup NativeDatumGaussianIntegers.quarterTurn a)

theorem toInteger_zero : toInteger (NativeJointOperatorScalarsQuotient.zero G J) =
    NativeJointOperatorScalarsQuotient.zero NativeDatumGaussianIntegers.pointGroup NativeDatumGaussianIntegers.quarterTurn := toInteger_ofWord .zero

theorem toInteger_one : toInteger (NativeJointOperatorScalarsQuotient.one G J) =
    NativeJointOperatorScalarsQuotient.one NativeDatumGaussianIntegers.pointGroup NativeDatumGaussianIntegers.quarterTurn := toInteger_ofWord .one

theorem toInteger_imag : toInteger (NativeJointOperatorScalarsQuotient.imag G J) =
    NativeJointOperatorScalarsQuotient.imag NativeDatumGaussianIntegers.pointGroup NativeDatumGaussianIntegers.quarterTurn := toInteger_ofWord .imag

theorem toInteger_neg (a : Scalar) : toInteger (NativeJointOperatorScalarsQuotient.neg G J a) =
    NativeJointOperatorScalarsQuotient.neg NativeDatumGaussianIntegers.pointGroup NativeDatumGaussianIntegers.quarterTurn (toInteger a) := by
  apply NativeDatumGaussianQuotient.coefficients_injective
  simp only [toInteger,NativeDatumGaussianQuotient.coefficients_fromCoefficients,
    coefficients_neg,NativeDatumGaussianQuotient.coefficients_neg]

theorem toInteger_add (a b : Scalar) : toInteger (NativeJointOperatorScalarsQuotient.add G J a b) =
    NativeJointOperatorScalarsQuotient.add NativeDatumGaussianIntegers.pointGroup NativeDatumGaussianIntegers.quarterTurn (toInteger a) (toInteger b) := by
  apply NativeDatumGaussianQuotient.coefficients_injective
  simp only [toInteger,NativeDatumGaussianQuotient.coefficients_fromCoefficients,
    coefficients_add,NativeDatumGaussianQuotient.coefficients_add]

theorem toInteger_mul (a b : Scalar) : toInteger (NativeJointOperatorScalarsQuotient.mul G J a b) =
    NativeJointOperatorScalarsQuotient.mul NativeDatumGaussianIntegers.pointGroup NativeDatumGaussianIntegers.quarterTurn (toInteger a) (toInteger b) := by
  apply NativeDatumGaussianQuotient.coefficients_injective
  simp only [toInteger,NativeDatumGaussianQuotient.coefficients_fromCoefficients,
    coefficients_mul,NativeDatumGaussianQuotient.coefficients_mul]

theorem toInteger_star (a : Scalar) : toInteger (NativeJointOperatorReflectionQuotient.star G J K a) =
    NativeJointOperatorReflectionQuotient.star NativeDatumGaussianIntegers.pointGroup NativeDatumGaussianIntegers.quarterTurn NativeDatumGaussianIntegers.reflection (toInteger a) := by
  apply NativeDatumGaussianQuotient.coefficients_injective
  simp only [toInteger,NativeDatumGaussianQuotient.coefficients_fromCoefficients,
    coefficients_star,NativeDatumGaussianQuotient.coefficients_star]

theorem action_eq (a : Scalar) (x : NativeDatumPointGeometry.Point) :
    NativeJointOperatorScalarsQuotient.act G J a x =
      NativeCompanionRationalAction.act (NativeGaussianFractionPresentation.embedInteger (coefficients a)) x := by
  exact Quotient.inductionOn a (fun a => NativeCompanionRationalAction.word_action a x)

/-- Algebraic imaginary generator acts as the actual anti-linear companion. -/
theorem imaginary_action (x : NativeDatumPointGeometry.Point) :
    NativeJointOperatorScalarsQuotient.act G J (NativeJointOperatorScalarsQuotient.imag G J) x = J.act x := rfl

/-- It is not ordinary scalar-i multiplication on the rational coordinates. -/
theorem imaginary_action_distinct_from_scalar_i :
    NativeJointOperatorScalarsQuotient.act G J (NativeJointOperatorScalarsQuotient.imag G J) NativeDatumPointGeometry.firstAxis ≠
      NativeDatumPointGeometry.scalarImaginaryAction NativeDatumPointGeometry.firstAxis :=
  NativeDatumPointGeometry.companion_differs_from_scalar_imaginary

theorem nontrivial : NativeJointOperatorScalarsQuotient.one G J ≠ NativeJointOperatorScalarsQuotient.zero G J := by
  intro h
  apply NativeDatumGaussianIntegers.one_ne_zero
  exact congrArg coefficients h

theorem no_zero_divisors (a b : Scalar)
    (h : NativeJointOperatorScalarsQuotient.mul G J a b = NativeJointOperatorScalarsQuotient.zero G J) :
    a = NativeJointOperatorScalarsQuotient.zero G J ∨ b = NativeJointOperatorScalarsQuotient.zero G J := by
  have hc := congrArg coefficients h
  rw [coefficients_mul,coefficients_zero] at hc
  exact (NativeDatumGaussianIntegers.no_zero_divisors _ _ hc).elim
    (fun ha => Or.inl (coefficients_injective a _ ha)) (fun hb => Or.inr (coefficients_injective b _ hb))

theorem compact_anisotropy (a b : Scalar)
    (h : NativeJointOperatorScalarsQuotient.add G J
      (NativeJointOperatorScalarsQuotient.mul G J (NativeJointOperatorReflectionQuotient.star G J K a) a)
      (NativeJointOperatorScalarsQuotient.mul G J (NativeJointOperatorReflectionQuotient.star G J K b) b) =
      NativeJointOperatorScalarsQuotient.zero G J) :
    a = NativeJointOperatorScalarsQuotient.zero G J ∧ b = NativeJointOperatorScalarsQuotient.zero G J := by
  have hc := congrArg coefficients h
  rw [coefficients_add,coefficients_mul,coefficients_mul,coefficients_star,coefficients_star,
    coefficients_zero,NativeDatumGaussianIntegers.star_mul_self,NativeDatumGaussianIntegers.star_mul_self] at hc
  have hp := NativeDatumGaussianIntegers.compact_anisotropy (coefficients a) (coefficients b) (congrArg Prod.fst hc)
  exact ⟨coefficients_injective a _ hp.1, coefficients_injective b _ hp.2⟩

theorem two_has_no_inverse (a : Scalar) :
    NativeJointOperatorScalarsQuotient.mul G J
      (NativeJointOperatorScalarsQuotient.add G J (NativeJointOperatorScalarsQuotient.one G J) (NativeJointOperatorScalarsQuotient.one G J)) a ≠
      NativeJointOperatorScalarsQuotient.one G J := by
  intro h
  have hc := congrArg coefficients h
  rw [coefficients_mul,coefficients_add,coefficients_one] at hc
  exact NativeDatumGaussianIntegers.two_has_no_inverse (coefficients a) hc

end Concise.NativeCompanionIntegerQuotient
