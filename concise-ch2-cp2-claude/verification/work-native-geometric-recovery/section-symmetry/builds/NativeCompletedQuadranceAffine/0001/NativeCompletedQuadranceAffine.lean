import NativeCompletedQuadrance
import NativeJointSignedFamily

/-! The signed chart denominators yield the two kernels. Conversely, the
linear coefficient can be read from four kernel values by cancelling the
cubic term. This recovers the signed forms and the two normalized readouts
from every specified kernel family, without a choice of cube root. -/
noncomputable section
set_option genInjectivity false
set_option maxHeartbeats 2000000
namespace Concise.NativeCompletedQuadrance
open NativeCompletedScalarAlgebra
open NativeCompletedPointGeometry (Point pairing pointAdd)
open NativeJointSigned (NKernel canonical Family Specified)

def affineLift (x : Point) : Homogeneous := (1,x)

def signedDenominator (face : Bool) (x y : Point) : Scalar :=
  1 + (if face then 1 else -1) * pairing y x

theorem signed_overlap (face : Bool) (x y : Point) :
    signedDenominator face x y =
    1 + (if face then 1 else -1) *
      NativeSelection.overlap (NativeSelection.vector x) (NativeSelection.vector y) := by
  rw [NativeSelection.overlap_pairing,NativeSelection.point_vector,NativeSelection.point_vector]
  rfl

theorem affine_pairing (face : Bool) (x y : Point) :
    signedHermitian face (affineLift x) (affineLift y) = signedDenominator face x y := by
  simp only [affineLift,signedHermitian,signedDenominator,pairing,star_one]
  grind only

theorem signed_kernel (face : Bool) (x y : Point) :
    canonical face x y = if face then (signedDenominator face x y)^3
      else ((signedDenominator face x y)^3)⁻¹ := by
  rw [NativeJointSigned.kernel_eq]
  cases face
  · change ((1-pairing y x)^3)⁻¹=((1+(-1)*pairing y x)^3)⁻¹
    rw [show 1+(-1)*pairing y x=1-pairing y x by grind only]
  · change (1+pairing y x)^3=(1+1*pairing y x)^3
    grind only

theorem affine_kernel {I : Type} (f : Family I) (hf : Specified I f)
    (face : Bool) (x y : Point) :
    f.1 face x y = if face then (signedHermitian face (affineLift x) (affineLift y))^3
      else ((signedHermitian face (affineLift x) (affineLift y))^3)⁻¹ := by
  rw [NativeJointSigned.specified_eq_selected f hf,affine_pairing]
  exact signed_kernel face x y

def oddPart (K : Bool → NKernel) (x y : Point) : Scalar := K true x y - (K false x y)⁻¹

def readOverlap (K : Bool → NKernel) (x y : Point) : Scalar :=
  (8*oddPart K x y - oddPart K (pointAdd x x) y) / 36

theorem odd_canonical (x y : Point) :
    oddPart canonical x y = 6*pairing y x + 2*(pairing y x)^3 := by
  rw [oddPart,NativeJointSigned.kernel_eq,NativeJointSigned.kernel_eq]
  change (1+pairing y x)^3 - (((1-pairing y x)^3)⁻¹)⁻¹ = _
  rw [show (((1-pairing y x)^3)⁻¹)⁻¹ = (1-pairing y x)^3 from
    NativeCauchyScalarInverse.inverse_inverse _]
  grind only

theorem readOverlap_eq {I : Type} (f : Family I) (hf : Specified I f) (x y : Point) :
    readOverlap f.1 x y = pairing y x := by
  rw [NativeJointSigned.specified_eq_selected f hf]
  change readOverlap canonical x y = _
  rw [readOverlap,odd_canonical,odd_canonical,div_mul]
  have hc : (36 : Scalar) * (36 : Scalar)⁻¹=1 :=
    cancel _ (NativeCauchyScalars.cast_nat_ne_zero (n := 36) (by decide))
  have hd : pairing y (pointAdd x x) = 2*pairing y x := by
    simp only [pairing,pointAdd]
    grind only
  rw [hd]
  grind only

def readForm (K : Bool → NKernel) (face : Bool) (x p : Homogeneous) : Scalar :=
  x.1*star p.1 + (if face then 1 else -1) * readOverlap K x.2 p.2

theorem readForm_eq {I : Type} (f : Family I) (hf : Specified I f)
    (face : Bool) (x p : Homogeneous) :
    readForm f.1 face x p = signedHermitian face x p := by
  rw [readForm,readOverlap_eq f hf]
  unfold pairing signedHermitian
  grind only

def readSpread (K : Bool → NKernel) (face : Bool) (x p : Homogeneous) : Scalar :=
  normSq (readForm K face x p) / (readForm K face x x * readForm K face p p)

def readQuadrance (K : Bool → NKernel) (face : Bool) (x p : Homogeneous) : Scalar :=
  1 - readSpread K face x p

theorem readouts_from_kernel {I : Type} (f : Family I) (hf : Specified I f)
    (face : Bool) (x p : Homogeneous) (hd : PairDomain face x p) :
    readQuadrance f.1 face x p = quadrance face x p ∧
    readSpread f.1 face x p = pointLineSpread face x p := by
  rw [quadrance_eq_one_sub_pairEta _ _ _ hd,pointLineSpread_eq_pairEta _ _ _ hd,
    readQuadrance,readSpread,readForm_eq f hf,readForm_eq f hf,readForm_eq f hf]
  exact ⟨rfl,rfl⟩

end Concise.NativeCompletedQuadrance
