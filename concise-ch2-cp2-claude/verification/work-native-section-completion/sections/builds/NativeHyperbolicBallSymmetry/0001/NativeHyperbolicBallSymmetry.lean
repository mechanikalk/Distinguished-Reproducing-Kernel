import NativeHyperbolicSectionPairing

/-! The actual companion and axis reflection preserve the constructed ball.
They induce conjugate-kernel and kernel-preserving maps respectively. The
companion is anti-linear; its fourth return is not scalar multiplication by i. -/
set_option genInjectivity false
set_option maxHeartbeats 0
namespace Concise.NativeHyperbolicBallSymmetry
open NativeGaussianRational (Scalar ofRat)
open NativeGaussianScalarAlgebra (star star_add star_mul star_neg star_involutive)
open NativeDatumPointGeometry (Point quarterTurn pointReflect)
open NativeDatumKernelDomain (Ball realNorm overlap)
open NativeHyperbolicSectionCarrier (BallPoint)
open NativeHyperbolicKernelPositive (kernel)

theorem turn_realNorm (x : Point) : realNorm (quarterTurn.act x) = realNorm x := by
  apply NativeGaussianRational.ofRat_injective
  rw [← NativeDatumKernelDomain.pointNorm_eq_realNorm,← NativeDatumKernelDomain.pointNorm_eq_realNorm]
  exact NativeDatumPointGeometry.phaseCompanion_norm _ NativeDatumPointGeometry.one_phase_unit x

theorem reflect_realNorm (x : Point) : realNorm (pointReflect x) = realNorm x := by
  change NativeGaussianRational.norm x.1 + NativeGaussianRational.norm (NativeGaussianRational.neg x.2) = _
  rw [NativeGaussianRational.norm_neg]
  rfl

def turn (z : BallPoint) : BallPoint :=
  ⟨quarterTurn.act z.val,by change realNorm (quarterTurn.act z.val)<1; rw [turn_realNorm]; exact z.property⟩
def reflect (z : BallPoint) : BallPoint :=
  ⟨pointReflect z.val,by change realNorm (pointReflect z.val)<1; rw [reflect_realNorm]; exact z.property⟩

theorem turn_four_returns (z : BallPoint) : turn (turn (turn (turn z))) = z :=
  Subtype.ext (NativeDatumPointGeometry.quarterTurn_four_returns z.val)

theorem reflect_involutive (z : BallPoint) : reflect (reflect z) = z :=
  Subtype.ext (NativeDatumPointGeometry.pointReflect_involutive z.val)

def turnInv (z : BallPoint) : BallPoint := turn (turn (turn z))
theorem turn_turnInv (z : BallPoint) : turn (turnInv z) = z := turn_four_returns z
theorem turnInv_turn (z : BallPoint) : turnInv (turn z) = z := turn_four_returns z

theorem overlap_turn (x y : Point) : overlap (quarterTurn.act x) (quarterTurn.act y) = star (overlap x y) := by
  rw [NativeDatumPointGeometry.quarterTurn_formula,NativeDatumPointGeometry.quarterTurn_formula]
  change (-star x.2)*star (-star y.2)+star x.1*star (star y.1) = star (x.1*star y.1+x.2*star y.2)
  simp only [star_neg,star_involutive,star_add,star_mul]
  grind

theorem overlap_reflect (x y : Point) : overlap (pointReflect x) (pointReflect y) = overlap x y := by
  change x.1*star y.1+(-x.2)*star (-y.2) = x.1*star y.1+x.2*star y.2
  rw [star_neg]
  grind

theorem kernel_turn (z w : BallPoint) : kernel (turn z).val (turn w).val = star (kernel z.val w.val) := by
  unfold kernel NativeHyperbolicKernelPositive.kernel
  rw [NativeHyperbolicSeries.native_kernel_eq_inverse,NativeHyperbolicSeries.native_kernel_eq_inverse]
  change ((1-overlap (quarterTurn.act z.val) (quarterTurn.act w.val))^3)⁻¹ = star ((1-overlap z.val w.val)^3)⁻¹
  rw [overlap_turn,NativeHyperbolicGramAlgebra.star_inv,NativeHyperbolicGramAlgebra.star_pow,
    NativeHyperbolicGramAlgebra.star_sub,NativeGaussianScalarAlgebra.star_one]

theorem kernel_reflect (z w : BallPoint) : kernel (reflect z).val (reflect w).val = kernel z.val w.val := by
  unfold kernel NativeHyperbolicKernelPositive.kernel
  rw [NativeHyperbolicSeries.native_kernel_eq_inverse,NativeHyperbolicSeries.native_kernel_eq_inverse]
  change ((1-overlap (pointReflect z.val) (pointReflect w.val))^3)⁻¹ = ((1-overlap z.val w.val)^3)⁻¹
  rw [overlap_reflect]

end Concise.NativeHyperbolicBallSymmetry
