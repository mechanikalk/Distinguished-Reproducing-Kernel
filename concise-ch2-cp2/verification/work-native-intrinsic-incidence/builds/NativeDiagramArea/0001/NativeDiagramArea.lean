import NativePlaneLanguage

/-! Scale and area use the coordinates recovered from the marked grid.
Stretch adds a multiple of the first point to the input, then scales
the sum by the shifted pairing. -/
set_option genInjectivity false
set_option maxHeartbeats 1800000
namespace Concise.NativeIncidenceDiagram
open NativeIncidencePlane NativeCompletedScalarAlgebra
variable {X : Type}

def Scale (Q : X → X → Prop) (e f a x y : X) : Prop :=
  Radial Q e a ∧ ∃ p q r s, Grid Q e f p q x ∧ Times Q e f a p r ∧
    Times Q e f a q s ∧ Grid Q e f r s y

def Area (Q : X → X → Prop) (e f x y z : X) : Prop :=
  ∃ a b c d r s, Grid Q e f a b x ∧ Grid Q e f c d y ∧
    Times Q e f a d r ∧ Times Q e f b c s ∧ Difference Q e f r s z

def Shift (Q : X → X → Prop) (e f x y z : X) : Prop :=
  ∃ a, Pairing Q e f x y a ∧ Plus Q e f e a z

def Stretch (Q : X → X → Prop) (e f x y w z : X) : Prop :=
  ∃ k, Pairing Q e f w y k ∧ ∃ v, Scale Q e f k x v ∧
    ∃ u, AddPoint Q e f w v u ∧ ∃ h, Shift Q e f x y h ∧ Scale Q e f h u z

variable {Q : X → X → Prop} (C : ChartMap Q)

theorem scale_iff (a p q : Scalar) (z : X) :
    Scale Q C.E C.F (C.axisPoint a) (C.xy p q) z ↔ z=C.xy (a*p) (a*q) := by
  constructor
  · rintro ⟨_,u,v,r,s,hx,hr,hs,hz⟩
    obtain ⟨rfl,rfl⟩ := (C.grid_xy _ _ _ _).mp hx
    obtain rfl := (C.times _ _ _).mp hr
    obtain rfl := (C.times _ _ _).mp hs
    exact (C.grid _ _ _).mp hz
  · rintro rfl
    exact ⟨C.on_axis _,_,_,_,_,(C.grid _ _ _).mpr rfl,
      (C.times _ _ _).mpr rfl,(C.times _ _ _).mpr rfl,(C.grid _ _ _).mpr rfl⟩

theorem area_iff (a b c d : Scalar) (z : X) :
    Area Q C.E C.F (C.xy a b) (C.xy c d) z ↔ z=C.axisPoint (a*d-b*c) := by
  constructor
  · rintro ⟨p,q,u,v,r,s,hx,hy,hr,hs,hz⟩
    obtain ⟨rfl,rfl⟩ := (C.grid_xy _ _ _ _).mp hx
    obtain ⟨rfl,rfl⟩ := (C.grid_xy _ _ _ _).mp hy
    obtain rfl := (C.times _ _ _).mp hr
    obtain rfl := (C.times _ _ _).mp hs
    exact (C.difference _ _ _).mp hz
  · rintro rfl
    exact ⟨_,_,_,_,_,_,(C.grid _ _ _).mpr rfl,(C.grid _ _ _).mpr rfl,
      (C.times _ _ _).mpr rfl,(C.times _ _ _).mpr rfl,(C.difference _ _ _).mpr rfl⟩

theorem shift_iff (a b c d : Scalar) (z : X) :
    Shift Q C.E C.F (C.xy a b) (C.xy c d) z ↔
      z=C.axisPoint (1+(a*star c+b*star d)) := by
  simp only [Shift,C.pairing,exists_eq_left]
  exact C.plus 1 _ _

theorem stretch_iff (a b c d p q : Scalar) (z : X) :
    Stretch Q C.E C.F (C.xy a b) (C.xy c d) (C.xy p q) z ↔
      z=C.xy ((1+(a*star c+b*star d))*(p+a*(p*star c+q*star d)))
        ((1+(a*star c+b*star d))*(q+b*(p*star c+q*star d))) := by
  simp only [Stretch,C.pairing,exists_eq_left,scale_iff C,C.addPoint,shift_iff C]
  rw [show (p*star c+q*star d)*a=a*(p*star c+q*star d) by grind only,
    show (p*star c+q*star d)*b=b*(p*star c+q*star d) by grind only]

#print axioms Scale
#print axioms Area
#print axioms Shift
#print axioms Stretch
#print axioms stretch_iff
end Concise.NativeIncidenceDiagram
