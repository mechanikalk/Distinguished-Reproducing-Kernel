import NativeJointSignedReturn

/-! The completed signed forms have the convention diag(1, ε, ε), linear in
the first argument. The pole projection is solved from incidence and the
direction of displacement. A nonnull pole suffices for the decomposition. -/
noncomputable section
set_option genInjectivity false
set_option maxHeartbeats 2000000
namespace Concise.NativeCompletedQuadrance
open NativeCompletedScalarAlgebra
open NativeCompletedPointGeometry (Point)

abbrev Homogeneous := Scalar × Point

def scale (a : Scalar) (x : Homogeneous) : Homogeneous :=
  (a*x.1,a*x.2.1,a*x.2.2)

def sub (x y : Homogeneous) : Homogeneous :=
  (x.1-y.1,x.2.1-y.2.1,x.2.2-y.2.2)

def signedHermitian (face : Bool) (x p : Homogeneous) : Scalar :=
  x.1 * star p.1 + (if face then 1 else -1) *
    (x.2.1 * star p.2.1 + x.2.2 * star p.2.2)

def PairDomain (face : Bool) (x p : Homogeneous) : Prop :=
  signedHermitian face x x ≠ 0 ∧ signedHermitian face p p ≠ 0

def normSq (a : Scalar) : Scalar := a * star a

theorem mul_ne_zero {a b : Scalar} (ha : a≠0) (hb : b≠0) : a*b≠0 :=
  fun h => ((mul_eq_zero_iff _ _).mp h).elim ha hb

theorem star_ne_zero {a : Scalar} (ha : a≠0) : star a≠0 := by
  intro h
  apply ha
  rw [← star_involutive a,h,star_zero]

theorem star_sub (a b : Scalar) : star (a-b) = star a-star b := by
  change star (a+ -b) = _
  rw [star_add,star_neg]
  rfl

theorem div_mul (a b : Scalar) : a/b=a*b⁻¹ := rfl
theorem cancel (a : Scalar) (ha : a ≠ 0) : a*a⁻¹=1 :=
  NativeCauchyScalarInverse.mul_inverse_cancel _ ha
theorem inv_mul (a b : Scalar) : (a*b)⁻¹=a⁻¹*b⁻¹ :=
  NativeCauchyScalars.field_inverse_mul _ _
theorem star_div (a b : Scalar) : star (a/b)=star a/star b := by
  rw [div_mul,star_mul,show star (b⁻¹)=(star b)⁻¹ from NativeCauchyScalars.star_inverse b]
  rfl

theorem signedHermitian_swap (face : Bool) (x p : Homogeneous) :
    signedHermitian face p x = star (signedHermitian face x p) := by
  cases face <;>
    simp only [signedHermitian, Bool.false_eq_true, if_false, if_true,
      star_add,star_mul,star_involutive,star_neg,star_one] <;> grind only

theorem diagonal_star (face : Bool) (x : Homogeneous) :
    star (signedHermitian face x x) = signedHermitian face x x :=
  (signedHermitian_swap face x x).symm

theorem pair_product (face : Bool) (x p : Homogeneous) :
    signedHermitian face x p * signedHermitian face p x = normSq (signedHermitian face x p) := by
  rw [signedHermitian_swap face x p]
  rfl

theorem pairing_sub_left (face : Bool) (x y p : Homogeneous) :
    signedHermitian face (sub x y) p = signedHermitian face x p - signedHermitian face y p := by
  simp only [signedHermitian,sub]
  grind only

theorem pairing_sub_right (face : Bool) (x y p : Homogeneous) :
    signedHermitian face x (sub y p) = signedHermitian face x y - signedHermitian face x p := by
  rw [signedHermitian_swap face (sub y p),pairing_sub_left,star_sub,
    ← signedHermitian_swap,← signedHermitian_swap]

theorem pairing_smul_left (face : Bool) (a : Scalar) (x p : Homogeneous) :
    signedHermitian face (scale a x) p = a * signedHermitian face x p := by
  simp only [signedHermitian,scale]
  grind only

theorem pairing_smul_right (face : Bool) (a : Scalar) (x p : Homogeneous) :
    signedHermitian face x (scale a p) = star a * signedHermitian face x p := by
  rw [signedHermitian_swap face (scale a p),pairing_smul_left,star_mul,
    ← signedHermitian_swap]

theorem signedHermitian_smul (face : Bool) (a b : Scalar) (x p : Homogeneous) :
    signedHermitian face (scale a x) (scale b p) = a * star b * signedHermitian face x p := by
  rw [pairing_smul_left,pairing_smul_right]
  grind only

def projected (face : Bool) (x p : Homogeneous) : Homogeneous :=
  sub x (scale (signedHermitian face x p / signedHermitian face p p) p)

def discarded (face : Bool) (x p : Homogeneous) : Homogeneous :=
  sub x (projected face x p)

theorem projection_incident (face : Bool) (x p : Homogeneous)
    (hp : signedHermitian face p p ≠ 0) :
    signedHermitian face (projected face x p) p = 0 := by
  rw [projected,pairing_sub_left,pairing_smul_left,div_mul]
  have hc := cancel _ hp
  grind only

theorem sub_sub (x y : Homogeneous) : sub x (sub x y) = y := by
  apply Prod.ext
  · simp only [sub]
    grind only
  · apply Prod.ext <;> simp only [sub] <;> grind only

theorem discarded_eq (face : Bool) (x p : Homogeneous) :
    discarded face x p = scale (signedHermitian face x p / signedHermitian face p p) p :=
  sub_sub _ _

def IsProjection (face : Bool) (x p y : Homogeneous) : Prop :=
  signedHermitian face y p = 0 ∧ ∃ a : Scalar, sub x y = scale a p

theorem projection_exists_unique (face : Bool) (x p : Homogeneous)
    (hp : signedHermitian face p p ≠ 0) :
    ∃ y, IsProjection face x p y ∧ ∀ z, IsProjection face x p z → z=y := by
  refine ⟨projected face x p,⟨projection_incident face x p hp,_,discarded_eq face x p⟩,?_⟩
  rintro z ⟨hz,a,ha⟩
  have he := congrArg (fun t => signedHermitian face t p) ha
  change signedHermitian face (sub x z) p = signedHermitian face (scale a p) p at he
  rw [pairing_sub_left,pairing_smul_left,hz] at he
  have hc := cancel _ hp
  have h : a = signedHermitian face x p / signedHermitian face p p := by
    rw [div_mul]
    grind only
  rw [← sub_sub x z,ha,h]
  rfl

theorem retained_discarded_orthogonal (face : Bool) (x p : Homogeneous)
    (hp : signedHermitian face p p ≠ 0) :
    signedHermitian face (projected face x p) (discarded face x p) = 0 := by
  rw [discarded_eq,pairing_smul_right,projection_incident face x p hp]
  grind only

theorem mixed_projection_norm (face : Bool) (x p : Homogeneous)
    (hp : signedHermitian face p p ≠ 0) :
    signedHermitian face x (projected face x p) =
    signedHermitian face (projected face x p) (projected face x p) := by
  have h := retained_discarded_orthogonal face x p hp
  rw [discarded,pairing_sub_right,signedHermitian_swap face x] at h
  rw [signedHermitian_swap face (projected face x p)]
  rw [← signedHermitian_swap] at h
  rw [← diagonal_star face (projected face x p)]
  apply congrArg star
  grind only

theorem projected_norm (face : Bool) (x p : Homogeneous)
    (hp : signedHermitian face p p ≠ 0) :
    signedHermitian face (projected face x p) (projected face x p) =
      signedHermitian face x x - normSq (signedHermitian face x p) / signedHermitian face p p := by
  rw [← mixed_projection_norm face x p hp,projected,pairing_sub_right,pairing_smul_right,
    star_div,diagonal_star,normSq,div_mul,div_mul]
  grind only

theorem discarded_norm (face : Bool) (x p : Homogeneous)
    (hp : signedHermitian face p p ≠ 0) :
    signedHermitian face (discarded face x p) (discarded face x p) =
      normSq (signedHermitian face x p) / signedHermitian face p p := by
  rw [discarded_eq,signedHermitian_smul,star_div,diagonal_star,normSq,div_mul,div_mul,div_mul]
  have hc := cancel _ hp
  grind only

end Concise.NativeCompletedQuadrance
