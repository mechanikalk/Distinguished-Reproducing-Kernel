import NativeJointFixedPointFreeCore
import NativeJointOperatorScalarsQuotient

/-! Transfer of the explicitly conditional two-nonzero result to the existing
quotient operator ring. No division operation or inverse is constructed. -/
namespace Concise.NativeJointFixedPointFreeQuotient
open NativeJointOperatorScalarsCore NativeJointFixedPointFreeCore
universe u
variable {Point : Type u} (G : PointGroup Point) (J : QuarterTurn G)

theorem quotient_two_ne_zero (hfree : FixedPointFree G J)
    (w : Point) (hw : w ≠ G.zero) :
    NativeJointOperatorScalarsQuotient.ofWord G J twoWord ≠
      NativeJointOperatorScalarsQuotient.zero G J := by
  intro h
  exact generated_two_ne_zero G J hfree w hw (Quotient.exact h)

end Concise.NativeJointFixedPointFreeQuotient
