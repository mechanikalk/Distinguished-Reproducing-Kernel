import NativeDatumGaussianIntegers
import NativeScalarOperatorRing

/-! Every existing scalar word has an integer-linear normal form a+bJ in
any point-group/quarter-turn action quotient. The ring equations used here
were already derived from point addition and J²=-Id; no new algebraic laws
are assumed. Faithfulness is a separate property of a concrete action. -/
set_option genInjectivity false
set_option maxHeartbeats 0
namespace Concise.NativeScalarWordNormalForm
open NativeJointOperatorScalarsCore NativeJointOperatorReflectionCore
open NativeScalarOperatorRing
open Lean.Grind.Semiring Lean.Grind.Ring Lean.Grind.AddCommGroup
attribute [local instance] Lean.Grind.Semiring.natCast Lean.Grind.Ring.intCast
universe u
variable {Point : Type u} (G : PointGroup Point) (J : QuarterTurn G)

abbrev Coefficients := NativeDatumGaussianIntegers.Gaussian

def normalValue (c : Coefficients) : Scalar G J :=
  (c.1 : Scalar G J) + (c.2 : Scalar G J) * NativeJointOperatorScalarsQuotient.imag G J

theorem scalar_one : (1 : Scalar G J) = NativeJointOperatorScalarsQuotient.one G J := by
  change NativeJointOperatorScalarsQuotient.add G J (NativeJointOperatorScalarsQuotient.zero G J) (NativeJointOperatorScalarsQuotient.one G J) = _
  exact NativeJointOperatorScalarsQuotient.zero_add G J _

theorem normal_zero : normalValue G J NativeDatumGaussianIntegers.zero = 0 := by
  simp only [normalValue,NativeDatumGaussianIntegers.zero,intCast_zero,zero_mul,add_zero]

theorem normal_one : normalValue G J NativeDatumGaussianIntegers.one = 1 := by
  simp only [normalValue,NativeDatumGaussianIntegers.one,intCast_zero,intCast_one,zero_mul,add_zero]

theorem normal_imag : normalValue G J NativeDatumGaussianIntegers.imag =
    NativeJointOperatorScalarsQuotient.imag G J := by
  simp only [normalValue,NativeDatumGaussianIntegers.imag,intCast_zero,intCast_one,one_mul,Lean.Grind.AddCommMonoid.zero_add]

theorem normal_neg (c : Coefficients) : normalValue G J (NativeDatumGaussianIntegers.neg c) =
    - normalValue G J c := by
  simp only [normalValue,NativeDatumGaussianIntegers.neg,intCast_neg]
  grind

theorem normal_add (c d : Coefficients) : normalValue G J (NativeDatumGaussianIntegers.add c d) =
    normalValue G J c + normalValue G J d := by
  simp only [normalValue,NativeDatumGaussianIntegers.add,intCast_add]
  grind

theorem normal_mul (c d : Coefficients) : normalValue G J (NativeDatumGaussianIntegers.mul c d) =
    normalValue G J c * normalValue G J d := by
  have hi : NativeJointOperatorScalarsQuotient.imag G J * NativeJointOperatorScalarsQuotient.imag G J = -(1 : Scalar G J) := by
    rw [scalar_one]
    exact NativeJointOperatorScalarsQuotient.imag_square G J
  simp only [normalValue,NativeDatumGaussianIntegers.mul,intCast_sub,intCast_mul,intCast_add]
  grind

theorem ofWord_eq_normal_form (a : ScalarWord) :
    NativeJointOperatorScalarsQuotient.ofWord G J a =
      normalValue G J (NativeDatumGaussianIntegers.coefficients a) := by
  induction a with
  | zero => exact (normal_zero G J).symm
  | one => exact (scalar_one G J).symm.trans (normal_one G J).symm
  | imag => exact (normal_imag G J).symm
  | neg a ih =>
    change -NativeJointOperatorScalarsQuotient.ofWord G J a = normalValue G J (NativeDatumGaussianIntegers.neg _)
    rw [normal_neg,ih]
  | add a b ha hb =>
    change NativeJointOperatorScalarsQuotient.ofWord G J a + NativeJointOperatorScalarsQuotient.ofWord G J b = normalValue G J (NativeDatumGaussianIntegers.add _ _)
    rw [normal_add,ha,hb]
  | mul a b ha hb =>
    change NativeJointOperatorScalarsQuotient.ofWord G J a * NativeJointOperatorScalarsQuotient.ofWord G J b = normalValue G J (NativeDatumGaussianIntegers.mul _ _)
    rw [normal_mul,ha,hb]

theorem quote_value (c : Coefficients) :
    NativeJointOperatorScalarsQuotient.ofWord G J (NativeDatumGaussianIntegers.quote c) = normalValue G J c := by
  rw [ofWord_eq_normal_form,NativeDatumGaussianIntegers.coefficients_quote]

/-- Coefficient equality suffices in every quarter-turn action; injectivity
is deliberately not assumed for an arbitrary point group. -/
theorem equivalent_of_coefficients {a b : ScalarWord}
    (h : NativeDatumGaussianIntegers.coefficients a = NativeDatumGaussianIntegers.coefficients b) :
    ScalarWord.Equivalent G J a b := by
  have hq : NativeJointOperatorScalarsQuotient.ofWord G J a = NativeJointOperatorScalarsQuotient.ofWord G J b := by
    rw [ofWord_eq_normal_form,ofWord_eq_normal_form,h]
  exact Quotient.exact (s := ScalarWord.actionSetoid G J) hq

theorem normal_form (a : ScalarWord) :
    ScalarWord.Equivalent G J a (NativeDatumGaussianIntegers.quote (NativeDatumGaussianIntegers.coefficients a)) :=
  equivalent_of_coefficients G J (NativeDatumGaussianIntegers.coefficients_quote _).symm

theorem quotient_generated (x : Scalar G J) : ∃ c : Coefficients, x = normalValue G J c := by
  induction x using Quotient.inductionOn with
  | h a => exact ⟨NativeDatumGaussianIntegers.coefficients a,ofWord_eq_normal_form G J a⟩

end Concise.NativeScalarWordNormalForm
