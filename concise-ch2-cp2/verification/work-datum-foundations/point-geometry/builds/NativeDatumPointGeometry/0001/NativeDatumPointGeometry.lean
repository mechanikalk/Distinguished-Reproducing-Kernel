import NativeGaussianRational
import NativeJointOperatorReflectionCore
import NativeJointGenericSentence

/-! Concrete two-coordinate geometry over the constructed Gaussian rational
field. Point addition, quarter-turn and reflection are built with proved laws,
not supplied as G/J/K hypotheses. This anti-linear companion quarter-turn is
distinct from multiplication by the scalar imaginary unit. It does not assert
that the full datum uniquely selects this field or a complex completion. -/
namespace Concise.NativeDatumPointGeometry
open NativeGaussianRational NativeJointOperatorScalarsCore NativeJointOperatorReflectionCore

abbrev Point := Scalar × Scalar

def origin : Point := (zero,zero)
def pointAdd (x y : Point) : Point := (add x.1 y.1,add x.2 y.2)
def pointNeg (x : Point) : Point := (neg x.1,neg x.2)
def firstAxis : Point := (one,zero)
def secondAxis : Point := (zero,one)

def scalarGroup : PointGroup Scalar where
  zero := zero
  add := add
  neg := neg
  add_assoc := add_assoc
  add_comm := add_comm
  zero_add := zero_add
  neg_add := neg_add

def pointGroup : PointGroup Point where
  zero := origin
  add := pointAdd
  neg := pointNeg
  add_assoc := fun _ _ _ => Prod.ext (add_assoc _ _ _) (add_assoc _ _ _)
  add_comm := fun _ _ => Prod.ext (add_comm _ _) (add_comm _ _)
  zero_add := fun _ => Prod.ext (zero_add _) (zero_add _)
  neg_add := fun _ => Prod.ext (neg_add _) (neg_add _)

theorem scalar_neg_add (a b : Scalar) : neg (add a b) = add (neg a) (neg b) :=
  scalarGroup.neg_add_eq a b

theorem scalar_mul_neg (a b : Scalar) : mul a (neg b) = neg (mul a b) :=
  (mul_comm a (neg b)).trans ((neg_mul b a).trans (congrArg neg (mul_comm b a)))

def PhaseUnit (delta : Scalar) : Prop := mul (star delta) delta = one

def phaseCompanion (delta : Scalar) (x : Point) : Point :=
  (neg (mul delta (star x.2)), mul delta (star x.1))

theorem phaseCompanion_additive (delta : Scalar) : pointGroup.Additive (phaseCompanion delta) := by
  intro x y
  apply Prod.ext <;> simp only [pointGroup,pointAdd,phaseCompanion,star_add,mul_add,scalar_neg_add]

theorem phaseCompanion_square (delta : Scalar) (hdelta : PhaseUnit delta) (x : Point) :
    phaseCompanion delta (phaseCompanion delta x) = pointNeg x := by
  have hd : mul delta (star delta) = one := (mul_comm _ _).trans hdelta
  apply Prod.ext
  · change neg (mul delta (star (mul delta (star x.1)))) = neg x.1
    rw [star_mul,star_involutive,← mul_assoc,hd,one_mul]
  · change mul delta (star (neg (mul delta (star x.2)))) = neg x.2
    rw [star_neg,star_mul,star_involutive,scalar_mul_neg,← mul_assoc,hd,one_mul]

def phaseQuarterTurn (delta : Scalar) (hdelta : PhaseUnit delta) : QuarterTurn pointGroup where
  act := phaseCompanion delta
  additive := phaseCompanion_additive delta
  square := phaseCompanion_square delta hdelta

theorem one_phase_unit : PhaseUnit one := (congrArg (fun a => mul a one) star_one).trans (one_mul one)

def quarterTurn : QuarterTurn pointGroup := phaseQuarterTurn one one_phase_unit

theorem quarterTurn_formula (x : Point) : quarterTurn.act x = (neg (star x.2),star x.1) := by
  apply Prod.ext <;> simp only [quarterTurn,phaseQuarterTurn,phaseCompanion,one_mul]

def pointReflect (x : Point) : Point := (x.1,neg x.2)

theorem pointReflect_additive : pointGroup.Additive pointReflect := by
  intro x y
  exact Prod.ext rfl (scalar_neg_add _ _)

theorem pointReflect_involutive (x : Point) : pointReflect (pointReflect x) = x :=
  Prod.ext rfl (neg_neg x.2)

theorem pointReflect_anti_commutes (delta : Scalar) (x : Point) :
    pointReflect (phaseCompanion delta x) = pointNeg (phaseCompanion delta (pointReflect x)) := by
  apply Prod.ext
  · change neg (mul delta (star x.2)) = neg (neg (mul delta (star (neg x.2))))
    rw [star_neg,scalar_mul_neg,neg_neg]
  · rfl

def phaseReflection (delta : Scalar) (hdelta : PhaseUnit delta) :
    Reflection pointGroup (phaseQuarterTurn delta hdelta) where
  act := pointReflect
  additive := pointReflect_additive
  involutive := pointReflect_involutive
  anti_commute := pointReflect_anti_commutes delta

def reflection : Reflection pointGroup quarterTurn := phaseReflection one one_phase_unit

def pairing (x y : Point) : Scalar := add (mul (star x.1) y.1) (mul (star x.2) y.2)
def pointNorm (x : Point) : Scalar := pairing x x
def determinant (x y : Point) : Scalar := add (mul x.1 y.2) (neg (mul x.2 y.1))

theorem phaseCompanion_orthogonal (delta : Scalar) (x : Point) :
    pairing x (phaseCompanion delta x) = zero := by
  apply Scalar.ext <;> simp only [pairing,phaseCompanion,add,mul,neg,star,zero] <;> grind

theorem phaseCompanion_determinant (delta : Scalar) (x : Point) :
    determinant x (phaseCompanion delta x) = mul delta (pointNorm x) := by
  apply Scalar.ext <;> simp only [determinant,phaseCompanion,pointNorm,pairing,add,mul,neg,star] <;> grind

theorem phaseCompanion_norm (delta : Scalar) (hdelta : PhaseUnit delta) (x : Point) :
    pointNorm (phaseCompanion delta x) = pointNorm x := by
  have hr := congrArg Scalar.re hdelta
  apply Scalar.ext <;>
    simp only [PhaseUnit,phaseCompanion,pointNorm,pairing,add,mul,neg,star,one] at * <;> grind

theorem point_anisotropy (x : Point) (h : pointNorm x = zero) : x = origin := by
  have hx := anisotropy x.1 x.2 h
  exact Prod.ext hx.1 hx.2

theorem phaseCompanion_fixed_point_free (delta : Scalar) (x : Point)
    (h : phaseCompanion delta x = x) : x = origin := by
  apply point_anisotropy x
  have ho := phaseCompanion_orthogonal delta x
  rw [h] at ho
  exact ho

theorem quarterTurn_fixed_point_free (x : Point) (h : quarterTurn.act x = x) : x = origin :=
  phaseCompanion_fixed_point_free one x h

theorem nontrivial_point : firstAxis ≠ origin := by
  intro h
  exact zero_ne_one (congrArg Prod.fst h).symm

theorem firstAxis_unit : pointNorm firstAxis = one := by
  change add (mul (star one) one) (mul (star zero) zero) = one
  rw [star_one,star_zero,one_mul,zero_mul,add_zero]

theorem quarterTurn_firstAxis : quarterTurn.act firstAxis = secondAxis := by
  rw [quarterTurn_formula]
  exact Prod.ext (star_zero.trans neg_zero) star_one

theorem quarterTurn_four_returns (x : Point) :
    quarterTurn.act (quarterTurn.act (quarterTurn.act (quarterTurn.act x))) = x := by
  rw [quarterTurn.square,pointGroup.additive_neg quarterTurn.additive,quarterTurn.square]
  exact pointGroup.neg_neg x

/-- Scalar i multiplication is linear and has a different action on the first axis. -/
def scalarImaginaryAction (x : Point) : Point := (mul imag x.1,mul imag x.2)

theorem companion_differs_from_scalar_imaginary :
    quarterTurn.act firstAxis ≠ scalarImaginaryAction firstAxis := by
  rw [quarterTurn_firstAxis]
  intro h
  have hh := congrArg Prod.snd h
  change one = mul imag zero at hh
  rw [mul_zero] at hh
  exact zero_ne_one hh.symm

def scalarOps : NativeJointTypedMeaning.ScalarOps Scalar :=
  ⟨zero,one,neg,add,mul,inv,star⟩

/-- Exact determinant/orthogonality predicate from the existing native
sentence. The only direction condition is its actual unit equation. -/
theorem native_companion (Index : Type)
    (s : NativeJointGenericSentence.State (Scalar := Scalar) (Index := Index))
    (hu : pointNorm s.2.2.1 = one) :
    NativeJointGenericSentence.Companion scalarOps s (phaseCompanion s.2.1 s.2.2.1) := by
  refine ⟨phaseCompanion_orthogonal _ _, ?_⟩
  change determinant s.2.2.1 (phaseCompanion s.2.1 s.2.2.1) = s.2.1
  rw [phaseCompanion_determinant,hu,mul_one]

end Concise.NativeDatumPointGeometry
