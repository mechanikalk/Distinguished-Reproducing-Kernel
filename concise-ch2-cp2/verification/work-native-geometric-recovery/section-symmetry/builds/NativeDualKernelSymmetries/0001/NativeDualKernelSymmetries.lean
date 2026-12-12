import NativeDualKernelCoordinates

/-! The point group of consistent two-face signatures. In each input pair,
interchanging the faces and taking reciprocals implements a sign change.
The companion exchanges axes, applies conjugation, and changes one sign.
The additive law is determined uniquely by the two odd finite differences. -/
noncomputable section
set_option genInjectivity false
namespace Concise.NativeDualKernelCoordinates
open NativeCompletedPointGeometry (Point Scalar pointAdd pointNeg pointReflect origin
  star_one star_add star_mul star_neg)
open NativeKernelCenterRecovery (response coordinate overlap overlap_axis)
open NativeJointOperatorScalarsCore (PointGroup QuarterTurn)
open NativeJointOperatorReflectionCore (Reflection)
open NativeCauchyScalars (star)

def feature (t : Scalar) (face : Bool) : Scalar :=
  if face then (1+t)*(1+t)*(1+t) else ((1-t)*(1-t)*(1-t))⁻¹

theorem feature_neg (t : Scalar) (face : Bool) :
    feature (-t) face = (feature t (!face))⁻¹ := by
  cases face
  · change ((1- -t)*(1- -t)*(1- -t))⁻¹ = ((1+t)*(1+t)*(1+t))⁻¹
    rw [show 1- -t = 1+t by grind]
  · change (1+ -t)*(1+ -t)*(1+ -t) = NativeCauchyScalarInverse.inverse
      (NativeCauchyScalarInverse.inverse ((1-t)*(1-t)*(1-t)))
    rw [NativeCauchyScalarInverse.inverse_inverse]
    rfl

theorem feature_star (t : Scalar) (face : Bool) :
    feature (star t) face = star (feature t face) := by
  have hsub : star (1-t) = 1-star t := by
    change star (1+ -t) = 1 + -star t
    rw [star_add,star_one,star_neg]
  cases face
  · change ((1-star t)*(1-star t)*(1-star t))⁻¹ = star ((1-t)*(1-t)*(1-t))⁻¹
    rw [NativeCauchyScalars.star_inverse,star_mul,star_mul,hsub]
  · change (1+star t)*(1+star t)*(1+star t) = star ((1+t)*(1+t)*(1+t))
    rw [star_mul,star_mul,star_add,star_one]

def radius (large : Bool) : Scalar :=
  NativeCauchyScalars.embed (NativeGaussianRational.ofRat (if large then 1/2 else 1/4))

theorem star_radius (large : Bool) : star (radius large) = radius large := by
  unfold radius
  rw [← NativeCauchyScalars.embed_star]
  apply congrArg NativeCauchyScalars.embed
  apply NativeGaussianRational.Scalar.ext <;> simp [NativeGaussianRational.ofRat,NativeGaussianRational.star]

theorem sample_formula (x : Point) (axis large face : Bool) :
    sample x axis large face = feature (coordinate axis x * radius large) face := by
  have hk : sample x axis large face =
      feature (overlap x (NativeCompletedDatumBridge.pointEmbed (center axis large).val)) face := by
    cases face <;> rfl
  rw [hk]
  cases large
  · exact congrArg (fun t => feature t face) (overlap_axis x axis (1/4))
  · exact congrArg (fun t => feature t face) (overlap_axis x axis (1/2))

/-- These three transformations apply directly to the eight measured values. -/
def reversePairs (s : Samples) : Samples := fun i j f => (s i j (!f))⁻¹
def reflectPairs (s : Samples) : Samples := fun i j f =>
  if i then reversePairs s i j f else s i j f
def turnPairs (s : Samples) : Samples := fun i j f =>
  if i then star (s false j f) else star (reversePairs s true j f)

theorem reversePairs_sample (x : Point) : reversePairs (sample x) = sample (pointNeg x) := by
  funext i j f
  unfold reversePairs
  rw [sample_formula,sample_formula,← feature_neg]
  have h : coordinate i (pointNeg x) = -coordinate i x := by cases i <;> rfl
  rw [h,show (-coordinate i x)*radius j = -(coordinate i x*radius j) by grind]

theorem reflectPairs_sample (x : Point) : reflectPairs (sample x) = sample (pointReflect x) := by
  funext i j f
  cases i
  · change sample x false j f = sample (pointReflect x) false j f
    rw [sample_formula,sample_formula]
    rfl
  · change reversePairs (sample x) true j f = sample (pointReflect x) true j f
    rw [reversePairs_sample,sample_formula,sample_formula]
    rfl

theorem turnPairs_sample (x : Point) :
    turnPairs (sample x) = sample (NativeCompletedPointGeometry.quarterTurn.act x) := by
  funext i j f
  rw [NativeCompletedPointGeometry.quarterTurn_formula]
  cases i
  · change star (reversePairs (sample x) true j f) = _
    rw [reversePairs_sample,sample_formula,sample_formula,← feature_star,star_mul,star_radius]
    change feature (star (-x.2)*radius j) f = feature (-star x.2*radius j) f
    rw [star_neg]
  · change star (sample x false j f) = _
    rw [sample_formula,sample_formula,← feature_star,star_mul,star_radius]
    rfl

def zero : Signature := encode origin
def add (s t : Signature) : Signature := encode (pointAdd (point s) (point t))
def neg (s : Signature) : Signature := encode (pointNeg (point s))
def turn (s : Signature) : Signature := encode (NativeCompletedPointGeometry.quarterTurn.act (point s))
def reflect (s : Signature) : Signature := encode (pointReflect (point s))

theorem neg_values (s : Signature) : (neg s).val = reversePairs s.val := by
  change sample (pointNeg (point s)) = _
  rw [← reversePairs_sample]
  exact congrArg reversePairs s.property

theorem reflect_values (s : Signature) : (reflect s).val = reflectPairs s.val := by
  change sample (pointReflect (point s)) = _
  rw [← reflectPairs_sample]
  exact congrArg reflectPairs s.property

theorem turn_values (s : Signature) : (turn s).val = turnPairs s.val := by
  change sample (NativeCompletedPointGeometry.quarterTurn.act (point s)) = _
  rw [← turnPairs_sample]
  exact congrArg turnPairs s.property

theorem point_add (s t : Signature) : point (add s t) = pointAdd (point s) (point t) := point_encode _
theorem point_neg (s : Signature) : point (neg s) = pointNeg (point s) := point_encode _
theorem point_zero : point zero = origin := point_encode _
theorem point_turn (s : Signature) :
    point (turn s) = NativeCompletedPointGeometry.quarterTurn.act (point s) := point_encode _
theorem point_reflect (s : Signature) : point (reflect s) = pointReflect (point s) := point_encode _

def pointGroup : PointGroup Signature where
  zero := zero
  add := add
  neg := neg
  add_assoc := by
    intro a b c
    apply point_injective
    rw [point_add,point_add,point_add,point_add]
    exact NativeCompletedPointGeometry.pointGroup.add_assoc _ _ _
  add_comm := by
    intro a b
    apply point_injective
    rw [point_add,point_add]
    exact NativeCompletedPointGeometry.pointGroup.add_comm _ _
  zero_add := by
    intro a
    apply point_injective
    rw [point_add,point_zero]
    exact NativeCompletedPointGeometry.pointGroup.zero_add _
  neg_add := by
    intro a
    apply point_injective
    rw [point_add,point_neg,point_zero]
    exact NativeCompletedPointGeometry.pointGroup.neg_add _

def quarterTurn : QuarterTurn pointGroup where
  act := turn
  additive := by
    intro a b
    apply point_injective
    change point (turn (add a b)) = point (add (turn a) (turn b))
    rw [point_turn,point_add,point_add,point_turn,point_turn]
    exact NativeCompletedPointGeometry.quarterTurn.additive _ _
  square := by
    intro a
    apply point_injective
    change point (turn (turn a)) = point (neg a)
    rw [point_turn,point_turn,point_neg]
    exact NativeCompletedPointGeometry.quarterTurn.square _

def reflection : Reflection pointGroup quarterTurn where
  act := reflect
  additive := by
    intro a b
    apply point_injective
    change point (reflect (add a b)) = point (add (reflect a) (reflect b))
    rw [point_reflect,point_add,point_add,point_reflect,point_reflect]
    exact NativeCompletedPointGeometry.pointReflect_additive _ _
  involutive := by
    intro a
    apply point_injective
    rw [point_reflect,point_reflect]
    exact NativeCompletedPointGeometry.pointReflect_involutive _
  anti_commute := by
    intro a
    apply point_injective
    change point (reflect (turn a)) = point (neg (turn (reflect a)))
    rw [point_reflect,point_turn,point_neg,point_turn,point_reflect]
    exact NativeCompletedPointGeometry.reflection.anti_commute _

end Concise.NativeDualKernelCoordinates
