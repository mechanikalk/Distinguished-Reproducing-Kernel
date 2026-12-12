import NativeCauchyScalarRing
import NativeJointOperatorReflectionCore

/-! Concrete point addition and companion/reflection geometry over the actual
Gaussian Cauchy quotient. The laws below are derived from its proved ring and
conjugation, not supplied as point-group or symmetry assumptions. -/
set_option genInjectivity false
set_option maxHeartbeats 0
namespace Concise.NativeCompletedPointGeometry
open NativeCauchyScalars (CompletedScalar star)
open NativeJointOperatorScalarsCore NativeJointOperatorReflectionCore
abbrev Scalar := CompletedScalar
abbrev Point := Scalar × Scalar

theorem star_zero : star (0 : Scalar)=0 := NativeCauchyScalars.star_zero
theorem star_one : star (1 : Scalar)=1 := NativeCauchyScalars.star_one
theorem star_add (a b : Scalar) : star (a+b)=star a+star b := NativeCauchyScalars.star_add a b
theorem star_mul (a b : Scalar) : star (a*b)=star a*star b := NativeCauchyScalars.star_mul a b
theorem star_neg (a : Scalar) : star (-a)= -star a := NativeCauchyScalars.star_neg a
theorem star_involutive (a : Scalar) : star (star a)=a := NativeCauchyScalars.star_involutive a

def origin : Point := (0,0)
def pointAdd (x y : Point) : Point := (x.1+y.1,x.2+y.2)
def pointNeg (x : Point) : Point := (-x.1,-x.2)
def firstAxis : Point := (1,0)
def secondAxis : Point := (0,1)

def pointGroup : PointGroup Point where
  zero := origin
  add := pointAdd
  neg := pointNeg
  add_assoc := by intro a b c; apply Prod.ext <;> change (_+_)+_=_+(_+_) <;> grind
  add_comm := by intro a b; apply Prod.ext <;> change _+_=_+_ <;> grind
  zero_add := by intro a; apply Prod.ext <;> change 0+_=_ <;> grind
  neg_add := by intro a; apply Prod.ext <;> change -_+_=0 <;> grind

def PhaseUnit (delta : Scalar) : Prop := star delta*delta=1

def phaseCompanion (delta : Scalar) (x : Point) : Point :=
  (-delta*star x.2,delta*star x.1)

theorem phaseCompanion_additive (delta : Scalar) : pointGroup.Additive (phaseCompanion delta) := by
  intro x y
  apply Prod.ext <;> simp only [pointGroup,pointAdd,phaseCompanion,star_add] <;> grind

theorem phaseCompanion_square (delta : Scalar) (hd : PhaseUnit delta) (x : Point) :
    phaseCompanion delta (phaseCompanion delta x) = pointNeg x := by
  have hd' : star delta*delta=1 := hd
  apply Prod.ext <;> simp only [phaseCompanion,pointNeg,star_mul,star_neg,star_involutive] <;> grind

def phaseQuarterTurn (delta : Scalar) (hd : PhaseUnit delta) : QuarterTurn pointGroup where
  act := phaseCompanion delta
  additive := phaseCompanion_additive delta
  square := phaseCompanion_square delta hd

theorem one_phase_unit : PhaseUnit 1 := by
  unfold PhaseUnit
  rw [star_one]
  grind

def quarterTurn : QuarterTurn pointGroup := phaseQuarterTurn 1 one_phase_unit

theorem quarterTurn_formula (x : Point) : quarterTurn.act x=(-star x.2,star x.1) := by
  apply Prod.ext <;> change _=_ <;> simp only [quarterTurn,phaseQuarterTurn,phaseCompanion] <;> grind

def pointReflect (x : Point) : Point := (x.1,-x.2)

theorem pointReflect_additive : pointGroup.Additive pointReflect := by
  intro x y
  apply Prod.ext <;> simp only [pointGroup,pointAdd,pointReflect] <;> grind

theorem pointReflect_involutive (x : Point) : pointReflect (pointReflect x)=x := by
  apply Prod.ext
  · rfl
  · change -(-x.2)=x.2; grind

theorem pointReflect_anti_commutes (delta : Scalar) (x : Point) :
    pointReflect (phaseCompanion delta x)=pointNeg (phaseCompanion delta (pointReflect x)) := by
  apply Prod.ext <;> simp only [pointReflect,phaseCompanion,pointNeg,star_neg] <;> grind

def phaseReflection (delta : Scalar) (hd : PhaseUnit delta) : Reflection pointGroup (phaseQuarterTurn delta hd) where
  act := pointReflect
  additive := pointReflect_additive
  involutive := pointReflect_involutive
  anti_commute := pointReflect_anti_commutes delta

def reflection : Reflection pointGroup quarterTurn := phaseReflection 1 one_phase_unit

def pairing (x y : Point) : Scalar := star x.1*y.1+star x.2*y.2
def pointNorm (x : Point) : Scalar := pairing x x
def determinant (x y : Point) : Scalar := x.1*y.2-x.2*y.1

theorem pairing_hermitian (x y : Point) : star (pairing x y)=pairing y x := by
  simp only [pairing,star_add,star_mul,star_involutive]
  grind

theorem phaseCompanion_orthogonal (delta : Scalar) (x : Point) : pairing x (phaseCompanion delta x)=0 := by
  unfold pairing phaseCompanion
  grind

theorem phaseCompanion_determinant (delta : Scalar) (x : Point) :
    determinant x (phaseCompanion delta x)=delta*pointNorm x := by
  unfold determinant phaseCompanion pointNorm pairing
  grind

theorem phaseCompanion_norm (delta : Scalar) (hd : PhaseUnit delta) (x : Point) :
    pointNorm (phaseCompanion delta x)=pointNorm x := by
  have hd' : star delta*delta=1 := hd
  simp only [pointNorm,pairing,phaseCompanion,star_mul,star_neg,star_involutive]
  grind

theorem nontrivial_point : firstAxis ≠ origin := by
  intro h
  exact NativeCauchyScalars.zero_ne_one (congrArg Prod.fst h).symm

theorem firstAxis_unit : pointNorm firstAxis=1 := by
  simp only [pointNorm,pairing,firstAxis,star_one,star_zero]
  grind

theorem quarterTurn_firstAxis : quarterTurn.act firstAxis=secondAxis := by
  rw [quarterTurn_formula]
  apply Prod.ext <;> simp only [firstAxis,secondAxis,star_zero,star_one] <;> grind

theorem quarterTurn_four_returns (x : Point) :
    quarterTurn.act (quarterTurn.act (quarterTurn.act (quarterTurn.act x)))=x := by
  rw [quarterTurn.square,quarterTurn.square]
  exact pointGroup.neg_neg x

def scalarImaginaryAction (x : Point) : Point := (NativeCauchyScalars.imag*x.1,NativeCauchyScalars.imag*x.2)

theorem companion_differs_from_scalar_imaginary :
    quarterTurn.act firstAxis ≠ scalarImaginaryAction firstAxis := by
  rw [quarterTurn_firstAxis]
  intro h
  have hh := congrArg Prod.snd h
  change (1 : Scalar)=NativeCauchyScalars.imag*0 at hh
  have hz : NativeCauchyScalars.imag*0=0 := by grind
  rw [hz] at hh
  exact NativeCauchyScalars.zero_ne_one hh.symm

end Concise.NativeCompletedPointGeometry
