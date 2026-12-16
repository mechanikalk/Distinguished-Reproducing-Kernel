import NativeSelectedFrame
import NativeCompletedCompanionScalars

/-! A selected predecessor on one face forces the same pair on the other.
The diagonal anchor and the coordinate axis give different projected lines
for one and the same return. -/
noncomputable section
set_option genInjectivity false
set_option maxHeartbeats 1800000
namespace Concise.NativeSelection
open NativeCompletedScalarAlgebra
open NativeCompletedPointGeometry (Point PhaseUnit phaseCompanion pairing determinant)
open NativeCauchyScalars (imag)
variable {m : Nat} {face : Bool}

theorem admits_of_isometry (u v : Vec m)
    (h : ∀ x y, overlap (generator u v x) (generator u v y)=overlap x y)
    (sign : Bool) : Admits sign u v := by
  apply (admits_iff _ _ _).mpr
  constructor
  · intro x hx
    unfold Chart
    rw [h]
    exact hx
  · intro x y _ _
    unfold kernel
    rw [h]

theorem selected_other {u v : Vec m} (h : Selected face u v) (sign : Bool) :
    Selected sign u v := by
  have he := dimension_of_selected h
  subst m
  exact ⟨h.1,h.2.1,admits_of_isometry _ _
    (global_isometry ((admits_iff _ _ _).mp h.2.2).2) sign⟩

def Joint (u v : Vec m) : Prop := ∀ sign, Selected sign u v

theorem joint_iff (face : Bool) (u v : Vec m) : Joint u v ↔ Selected face u v :=
  ⟨fun h => h face,fun h => selected_other h⟩

theorem joint_iff_two (m : Nat) : (∃ u v : Vec m, Joint u v) ↔ m=2 := by
  constructor
  · rintro ⟨_,_,h⟩
    exact dimension_of_selected (h true)
  · intro h
    subst m
    exact ⟨anchor,transverse 1,fun sign => selected_axis sign 1 NativeCompletedPointGeometry.one_phase_unit⟩

/-- The selected phase family is the image of the joint search. -/
theorem phase_range (d : Scalar) :
    (∃ u v : Vec 2, Joint u v ∧ phase u v=d) ↔ PhaseUnit d := by
  constructor
  · rintro ⟨u,v,h,rfl⟩
    exact recovered_unit (h true)
  · intro hd
    refine ⟨anchor,transverse d,fun sign => selected_axis sign d hd,?_⟩
    unfold phase recovered
    rw [generator_axis]
    change 1*(-(-(1*d)))-0*(-(0*star d))=d
    grind

def diagonalFactor : Scalar := (1+imag)*(2 : Scalar)⁻¹
def diagonal : Vec 2 := vec diagonalFactor diagonalFactor
def perpendicular : Vec 2 := vec (-diagonalFactor) diagonalFactor

theorem diagonal_length : diagonalFactor*star diagonalFactor+diagonalFactor*star diagonalFactor=1 := by
  have ht := NativeCauchyScalars.half_doubles
  have hi := NativeCompletedPhaseCoverage.imag_square
  have hs : star imag= -imag := NativeCompletedPhaseCoverage.imag_skew
  have h2 : star (2 : Scalar)=2 := NativeCauchyScalars.star_nat 2
  unfold diagonalFactor
  rw [star_mul,star_add,star_one,hs,show star ((2 : Scalar)⁻¹)=(star 2)⁻¹ from NativeCauchyScalars.star_inverse _,h2]
  grind

theorem diagonal_trace : pairTrace diagonal perpendicular=0 := by
  let p := diagonalFactor
  change p*star (-p)-(-p)*star p+(p*star p-p*star p+0)=0
  rw [star_neg]; grind

theorem diagonal_generator (x : Vec 2) :
    generator diagonal perpendicular x=generator anchor (transverse 1) x := by
  rw [generator_axis,star_one]
  let p := diagonalFactor
  have hh : p*star p+p*star p=1 := diagonal_length
  have hu : overlap x diagonal=x 0*star p+x 1*star p := overlap_two _ _
  have hv : overlap x perpendicular=x 0*(-star p)+x 1*star p := by
    rw [overlap_two]
    change x 0*star (-p)+x 1*star p=_
    rw [star_neg]
  apply vec_ext <;> simp only [generator,diagonal_trace,hu,hv]
  · change _*p- _*(-p)+0*x 0=x 1*1
    grind only
  · change _*p- _*p+0*x 1= -(x 0*1)
    grind only

theorem joint_diagonal : Joint diagonal perpendicular := by
  intro sign
  refine ⟨(overlap_two _ _).trans diagonal_length,?_,admits_of_isometry _ _ ?_ sign⟩
  · rw [trace_formula,diagonal_trace]; grind
  · intro x y
    rw [diagonal_generator,diagonal_generator]
    exact axis_isometry 1 NativeCompletedPointGeometry.one_phase_unit x y

/-- Only the two frame equations specify the foot of a projection. -/
def Foot (a x y : Point) : Prop := determinant a y=0 ∧ pairing a y=pairing a x

def project (a x : Point) : Point := (pairing a x*a.1,pairing a x*a.2)

theorem foot_iff (a x y : Point) (ha : pairing a a=1) :
    Foot a x y ↔ y=project a x := by
  unfold Foot determinant project pairing at *
  constructor
  · rintro ⟨h₁,h₂⟩
    apply Prod.ext <;> simp only <;> grind only
  · intro h
    subst y
    simp only
    constructor <;> grind only

def action (u v : Vec 2) (x : Point) : Point := point (generator u v (vector x))

theorem axis_action (d : Scalar) (x : Point) :
    action anchor (transverse d) x = (x.2*star d,-(x.1*d)) := by
  rw [action,generator_axis]
  rfl

theorem project_axis (x : Point) : project (point anchor) x=(x.1,0) := by
  change ((star 1*x.1+star 0*x.2)*1,(star 1*x.1+star 0*x.2)*0)=_
  rw [star_one,star_zero]
  apply Prod.ext <;> simp only <;> grind

theorem project_diagonal (x : Point) : project (point diagonal) x=
    ((x.1+x.2)*(2 : Scalar)⁻¹,(x.1+x.2)*(2 : Scalar)⁻¹) := by
  have hh := diagonal_length
  have ht := NativeCauchyScalars.half_doubles
  let p := diagonalFactor
  change ((star p*x.1+star p*x.2)*p,(star p*x.1+star p*x.2)*p)=_
  unfold p
  apply Prod.ext <;> simp only <;> grind only

end Concise.NativeSelection
