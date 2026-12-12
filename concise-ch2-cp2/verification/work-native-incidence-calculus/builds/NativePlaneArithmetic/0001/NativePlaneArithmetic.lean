import NativeCoordinates

/-! Arithmetic graphs on the first radial line. Each predicate uses
only incidence, equality and logic with two marked points e and f. -/
noncomputable section
set_option genInjectivity false
set_option maxHeartbeats 1700000
namespace Concise.NativeIncidencePlane
open NativeCompletedScalarAlgebra NativeRelationSelection
variable {X : Type}

def Plus (P : X → X → Prop) (e f a b c : X) : Prop :=
  Radial P e c ∧ ∃ z d, Grid P e f a b z ∧ Corner P e f d ∧ Same P d z c

def Times (P : X → X → Prop) (e f a b c : X) : Prop :=
  ∃ z w, Grid P e f a c z ∧ Grid P e f e b w ∧ Radial P w z

def Difference (P : X → X → Prop) (e f a b c : X) : Prop := Plus P e f b c a

def Opposite (P : X → X → Prop) (e f a b : X) : Prop :=
  ∃ o, Origin P o ∧ Plus P e f a b o

def Inverse (P : X → X → Prop) (e f a b : X) : Prop := Times P e f a b e

def Conjugate (P : X → X → Prop) (e f a b : X) : Prop :=
  Radial P e a ∧ Radial P e b ∧ ∀ w, Radial P e w →
    (P w a ↔ ∃ c, Times P e f w b c ∧ Opposite P e f e c)

namespace ChartMap
variable {P : X → X → Prop} (C : ChartMap P)

theorem axis_eq (a b : Scalar) : C.axisPoint a=C.axisPoint b ↔ a=b := by
  rw [axisPoint,axisPoint,C.xy_iff]
  exact and_iff_left rfl

theorem on_axis (a : Scalar) : Radial P C.E (C.axisPoint a) := (C.axis _).mpr ⟨a,rfl⟩

theorem plus (a b : Scalar) (z : X) :
    Plus P C.E C.F (C.axisPoint a) (C.axisPoint b) z ↔ z=C.axisPoint (a+b) := by
  constructor
  · rintro ⟨hz,x,d,hx,hd,hs⟩
    obtain ⟨c,rfl⟩ := (C.axis _).mp hz
    rw [(C.corner _).mp hd,(C.grid _ _ _).mp hx,axisPoint,C.same_D] at hs
    exact (C.axis_eq _ _).mpr (by grind only)
  · rintro rfl
    exact ⟨C.on_axis _,C.xy a b,C.D,(C.grid _ _ _).mpr rfl,(C.corner _).mpr rfl,
      (C.same_D a b (a+b) 0).mpr (by grind only)⟩

theorem times (a b : Scalar) (z : X) :
    Times P C.E C.F (C.axisPoint a) (C.axisPoint b) z ↔ z=C.axisPoint (a*b) := by
  constructor
  · rintro ⟨x,w,hx,hw,hr⟩
    obtain ⟨c,rfl⟩ := (C.axis z).mp hx.2.1
    rw [(C.grid a c x).mp hx,(C.grid 1 b w).mp hw,C.radial] at hr
    exact (C.axis_eq _ _).mpr (by grind only)
  · rintro rfl
    exact ⟨C.xy a (a*b),C.xy 1 b,(C.grid _ _ _).mpr rfl,(C.grid 1 _ _).mpr rfl,
      (C.radial _ _ _ _).mpr (by grind only)⟩

theorem difference (a b : Scalar) (z : X) :
    Difference P C.E C.F (C.axisPoint a) (C.axisPoint b) z ↔ z=C.axisPoint (a-b) := by
  constructor
  · rintro h
    obtain ⟨c,rfl⟩ := (C.axis _).mp h.2.choose_spec.choose_spec.1.2.1
    have he := (C.axis_eq _ _).mp ((C.plus _ _ _).mp h)
    exact (C.axis_eq _ _).mpr (by grind only)
  · rintro rfl
    exact (C.plus _ _ _).mpr ((C.axis_eq _ _).mpr (by grind only))

theorem opposite (a : Scalar) (z : X) :
    Opposite P C.E C.F (C.axisPoint a) z ↔ z=C.axisPoint (-a) := by
  constructor
  · rintro ⟨o,ho,h⟩
    rw [(C.origin _).mp ho] at h
    exact ((C.difference 0 a z).mp h).trans ((C.axis_eq _ _).mpr (by grind only))
  · rintro rfl
    exact ⟨C.axisPoint 0,(C.origin _).mpr rfl,(C.plus _ _ _).mpr
      ((C.axis_eq _ _).mpr (by grind only))⟩

theorem inverse (a : Scalar) (z : X) :
    Inverse P C.E C.F (C.axisPoint a) z ↔ a≠0 ∧ z=C.axisPoint a⁻¹ := by
  constructor
  · rintro ⟨x,w,hx,hw,hr⟩
    obtain ⟨c,rfl⟩ := (C.axis _).mp hw.2.1
    have ht : 1=a*c := (C.axis_eq 1 _).mp ((C.times a c _).mp ⟨x,w,hx,hw,hr⟩)
    have hn : a≠0 := by
      intro hz
      exact zero_ne_one (by grind only)
    have hi := NativeCauchyScalarInverse.inverse_mul_cancel _ hn
    exact ⟨hn,(C.axis_eq c _).mpr (by grind only)⟩
  · rintro ⟨hn,rfl⟩
    exact (C.times a _ _).mpr ((C.axis_eq 1 _).mpr
      (NativeCauchyScalarInverse.mul_inverse_cancel a hn).symm)

theorem conjugate (a : Scalar) (z : X) :
    Conjugate P C.E C.F (C.axisPoint a) z ↔ z=C.axisPoint (star a) := by
  have iff_test (b t : Scalar) :
      (∃ c, Times P C.E C.F (C.axisPoint t) (C.axisPoint b) c ∧ Opposite P C.E C.F C.E c) ↔
        1+t*b=0 := by
    constructor
    · rintro ⟨c,ht,ho⟩
      have he := (C.axis_eq _ _).mp (((C.times _ _ _).mp ht).symm.trans ((C.opposite 1 _).mp ho))
      grind only
    · intro h
      exact ⟨_,(C.times _ _ _).mpr rfl,(C.opposite 1 _).mpr ((C.axis_eq _ _).mpr (by grind only))⟩
  have key (t : Scalar) : P (C.axisPoint t) (C.axisPoint a) ↔ 1+t*star a=0 := by
    rw [axisPoint,axisPoint,C.incident]
    grind only
  constructor
  · rintro ⟨_,hz,h⟩
    obtain ⟨b,rfl⟩ := (C.axis _).mp hz
    apply (C.axis_eq _ _).mpr
    exact affine_zeros_determine b _ (fun t => (iff_test b t).symm.trans
      ((h _ (C.on_axis t)).symm.trans (key t)))
  · rintro rfl
    refine ⟨C.on_axis _,C.on_axis _,?_⟩
    intro w hw
    obtain ⟨t,rfl⟩ := (C.axis _).mp hw
    exact (key t).trans (iff_test _ t).symm

end ChartMap
end Concise.NativeIncidencePlane
