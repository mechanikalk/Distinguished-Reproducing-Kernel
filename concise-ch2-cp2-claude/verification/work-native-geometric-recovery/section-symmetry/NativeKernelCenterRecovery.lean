import NativeCompletedDatumBridge
import NativeSectionCompletedAction

/-! Recover a center in the full scalar chart from the two cubic kernel
formulas. On each axis the probes are the four Gaussian interior points at
signed distances 1/4 and 1/2. Their two odd differences remove the cubic
term. The computation works separately on each compact-dual face. -/
noncomputable section
set_option genInjectivity false
set_option maxHeartbeats 1000000
namespace Concise.NativeKernelCenterRecovery
open NativeCompletedPointGeometry (Point Scalar star_zero)
open NativeCompletedDatumBridge (scalarOps pointEmbed)
open NativeCauchyScalars (embed star)
open NativeHyperbolicSectionCarrier (BallPoint)
open NativeGaussianRational (ofRat)

def coordinate (axis : Bool) (x : Point) : Scalar := if axis then x.2 else x.1

def axisPoint (axis : Bool) (r : Rat) : NativeDatumPointGeometry.Point :=
  if axis then (0,ofRat r) else (ofRat r,0)

theorem axis_in_ball (axis : Bool) (r : Rat) (hr : r*r < 1) :
    NativeDatumKernelDomain.Ball (axisPoint axis r) := by
  cases axis
  · change r*r + 0*0 + (0*0 + 0*0) < 1
    grind
  · change 0*0 + 0*0 + (r*r + 0*0) < 1
    grind

def probe (face axis : Bool) (r : Rat) (hr : r*r < 1) : BallPoint :=
  ⟨axisPoint axis (if face then r else -r),axis_in_ball _ _ (by cases face <;> simp <;> grind)⟩

/-- First-argument kernel sections restricted to actual rational ball probes. -/
def response (face : Bool) (x : Point) (z : BallPoint) : Scalar :=
  NativeJointGenericSentence.kernel (Index := Unit) scalarOps face x (pointEmbed z.val)

def cubic (face : Bool) (value : Scalar) : Scalar := if face then value else value⁻¹

def overlap (x y : Point) := x.1 * star y.1 + x.2 * star y.2

theorem overlap_axis (x : Point) (axis : Bool) (r : Rat) :
    overlap x (pointEmbed (axisPoint axis r)) = coordinate axis x * embed (ofRat r) := by
  have hr : star (embed (ofRat r)) = embed (ofRat r) := by
    rw [← NativeCauchyScalars.embed_star]
    exact congrArg embed (by apply NativeGaussianRational.Scalar.ext <;> simp [ofRat,NativeGaussianRational.star])
  have hz : embed (0 : NativeGaussianRational.Scalar) = (0 : Scalar) := rfl
  cases axis <;> simp only [axisPoint,coordinate,Bool.false_eq_true,if_false,if_true,
    overlap,pointEmbed,hr,hz,star_zero] <;> grind

theorem embed_negative (r : Rat) : embed (ofRat (-r)) = -embed (ofRat r) := by
  have h : ofRat (-r) = -(ofRat r) := by
    apply NativeGaussianRational.Scalar.ext
    · rfl
    · change (0 : Rat) = -0
      grind
  rw [h]
  exact NativeCauchyScalars.embed_neg _

theorem cubic_response (face axis : Bool) (r : Rat) (hr : r*r < 1) (x : Point) :
    cubic face (response face x (probe face axis r hr)) =
      (1+coordinate axis x * embed (ofRat r))^3 := by
  cases face
  · change NativeCauchyScalarInverse.inverse (NativeCauchyScalarInverse.inverse
      ((1-overlap x (pointEmbed (axisPoint axis (-r)))) *
       (1-overlap x (pointEmbed (axisPoint axis (-r)))) *
       (1-overlap x (pointEmbed (axisPoint axis (-r)))))) = _
    rw [NativeCauchyScalarInverse.inverse_inverse,overlap_axis]
    rw [embed_negative]
    grind
  · change (1+overlap x (pointEmbed (axisPoint axis r))) *
      (1+overlap x (pointEmbed (axisPoint axis r))) *
      (1+overlap x (pointEmbed (axisPoint axis r))) = _
    rw [overlap_axis]
    grind

def oddDifference (face axis : Bool) (f : BallPoint → Scalar) (r : Rat) (hr : r*r < 1) : Scalar :=
  cubic face (f (probe face axis r hr)) -
    cubic face (f (probe face axis (-r) (by grind)))

theorem odd_response (face axis : Bool) (x : Point) (r : Rat) (hr : r*r < 1) :
    oddDifference face axis (response face x) r hr =
      6*(coordinate axis x * embed (ofRat r)) + 2*(coordinate axis x * embed (ofRat r))^3 := by
  unfold oddDifference
  rw [cubic_response,cubic_response]
  rw [embed_negative]
  grind

def readCoordinate (face axis : Bool) (f : BallPoint → Scalar) : Scalar :=
  (8*oddDifference face axis f (1/4) (by grind) -
     oddDifference face axis f (1/2) (by grind)) * (9 : Scalar)⁻¹

theorem readCoordinate_response (face axis : Bool) (x : Point) :
    readCoordinate face axis (response face x) = coordinate axis x := by
  unfold readCoordinate
  rw [odd_response,odd_response]
  have half : embed (ofRat (1/2)) = 2 * embed (ofRat (1/4)) := by
    change _ = NativeCauchyScalars.mul (embed (2 : NativeGaussianRational.Scalar)) _
    rw [← NativeCauchyScalars.embed_mul]
    apply congrArg embed
    apply NativeGaussianRational.Scalar.ext
    · change (1/2 : Rat) = 2*(1/4)-0*0
      grind
    · change (0 : Rat) = 2*0+0*(1/4)
      grind
  have quarter : 4 * embed (ofRat (1/4)) = (1 : Scalar) := by
    change NativeCauchyScalars.mul (embed (4 : NativeGaussianRational.Scalar)) _ = _
    rw [← NativeCauchyScalars.embed_mul]
    change embed _ = embed (1 : NativeGaussianRational.Scalar)
    apply congrArg embed
    apply NativeGaussianRational.Scalar.ext
    · change (4 : Rat)*(1/4)-0*0 = 1
      grind
    · change (4 : Rat)*0+0*(1/4) = 0
      grind
  have nine : (9 : Scalar) * (9 : Scalar)⁻¹ = 1 :=
    NativeCauchyScalarInverse.mul_inverse_cancel _ (NativeCauchyScalars.cast_nat_ne_zero (n := 9) (by decide))
  rw [half]
  grind

def readCenter (face : Bool) (f : BallPoint → Scalar) : Point :=
  (readCoordinate face false f,readCoordinate face true f)

theorem readCenter_response (face : Bool) (x : Point) :
    readCenter face (response face x) = x := by
  unfold readCenter
  rw [readCoordinate_response,readCoordinate_response]
  rfl

theorem response_injective (face : Bool) (x y : Point) (h : response face x = response face y) :
    x = y := (readCenter_response face x).symm.trans
      ((congrArg (readCenter face) h).trans (readCenter_response face y))

end Concise.NativeKernelCenterRecovery
