import NativeJointOperatorReflectionQuotient
import NativeJointOperatorCubic

/-! Consequences in the actual quotient of generated point actions. Every
scalar operation and polynomial interpretation below is already constructed
from G,J,K; no ring or field law is a supplied field of this proposition. -/
namespace Concise.NativeJointMemberScalarConclusions
open NativeJointOperatorScalarsCore NativeJointOperatorReflectionCore
open NativeJointOperatorScalarsQuotient
open NativeJointOperatorReflectionQuotient (star star_imag)
open NativeJointOperatorCubic (power interpretation)
universe u
variable {Point : Type u}

def Conclusions (G : PointGroup Point) (J : QuarterTurn G) (K : Reflection G J) : Prop :=
  zero G J ≠ one G J ∧
  mul G J (imag G J) (imag G J) = neg G J (one G J) ∧
  star G J K (imag G J) = neg G J (imag G J) ∧
  (∀ a b : Scalar G J,
    power G J (add G J (add G J (one G J) a) b) 3 =
      PolynomialSemanticsCore.evaluateTable (interpretation G J) a b CompactCubicCore.table)

theorem derive (G : PointGroup Point) (J : QuarterTurn G) (K : Reflection G J)
    (w : Point) (hw : w ≠ G.zero) : Conclusions G J K :=
  ⟨zero_ne_one G J w hw, imag_square G J, star_imag G J K,
    NativeJointOperatorCubic.compact_cubic G J⟩

end Concise.NativeJointMemberScalarConclusions
