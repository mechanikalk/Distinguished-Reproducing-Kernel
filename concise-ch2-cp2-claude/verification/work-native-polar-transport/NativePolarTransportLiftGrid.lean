import NativePolarTransportLift
import NativePolarTransportReciprocal

/-! Preserve the individual axial readings of a grid. A terminal point on a
ray is chosen after its initial point, so an equality on the base does not
require literal equality of two independently chosen representatives. -/
set_option genInjectivity false
set_option maxHeartbeats 4000000
set_option maxRecDepth 16000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Lift
open NativeIncidencePlane (Corner Grid Radial Plus Times)
variable {X Y : Type} {Q : X → X → Prop} {π : Y → X}
variable {e f o w : X} {a b x y z k : Y}
variable (l : Lift Q e π)
include l

theorem lift_ray (r : Radial Q (π k) w) :
    ∃ u, π u=w ∧ Radial (Pull Q π) k u := by
  obtain ⟨_,eq,_,ru⟩ := l.bridge.flip.ray (show π k=π k from rfl) r
  exact ⟨_,eq,ru⟩

theorem corner (a b k : Y) :
    Corner (Pull Q π) a b k ↔ Corner Q (π a) (π b) (π k) :=
  and_congr (l.same a a k) (l.same b b k)

theorem grid_on (ea : π a=e) (fb : π b=f) :
    Grid (Pull Q π) a b x y z ↔ Grid Q e f (π x) (π y) (π z) := by
  subst e f
  have axis := l.radial_iff (k:=a) (.inl rfl)
  constructor
  · rintro ⟨rx,ry,xz,k,u,c,r,s,t⟩
    exact ⟨l.radial rx,l.radial ry,(l.same _ _ _).mp xz,π k,π u,(l.corner _ _ _).mp c,
      l.radial r,(l.same _ _ _).mp s,(l.same _ _ _).mp t⟩
  · rintro ⟨rx,ry,xz,d,_,c,r,s,t⟩
    obtain ⟨k,rfl⟩ := l.onto d
    obtain ⟨u,rfl,ru⟩ := l.lift_ray r
    exact ⟨(axis _).mpr rx,(axis _).mpr ry,(l.same _ _ _).mpr xz,k,u,(l.corner _ _ _).mpr c,
      ru,(l.same _ _ _).mpr s,(l.same _ _ _).mpr t⟩

theorem grid (_p : Spine Q e f o) (ea : π a=e) (fb : π b=f) :
    Grid (Pull Q π) a b x y z ↔ Grid Q e f (π x) (π y) (π z) :=
  l.grid_on ea fb

theorem adjoint (p : Spine Q e f o) (ea : π a=e) (fb : π b=f) :
    Adjoint (Pull Q π) a b x y ↔ Adjoint Q e f (π x) (π y) := by
  subst e f
  constructor
  · rintro ⟨ry,k,g,s⟩
    exact ⟨l.radial ry,π k,(l.grid p rfl rfl).mp g,(l.same _ _ _).mp s⟩
  · rintro ⟨ry,d,g,s⟩
    obtain ⟨k,rfl⟩ := l.onto d
    exact ⟨(l.radial_iff (.inl rfl) _).mpr ry,k,(l.grid p rfl rfl).mpr g,(l.same _ _ _).mpr s⟩

theorem plus (p : Spine Q e f o) (ea : π a=e) (fb : π b=f) :
    Plus (Pull Q π) a b x y z ↔ Plus Q e f (π x) (π y) (π z) := by
  subst e f
  constructor
  · rintro ⟨rz,u,k,g,c,s⟩
    exact ⟨l.radial rz,π u,π k,(l.grid p rfl rfl).mp g,(l.corner _ _ _).mp c,(l.same _ _ _).mp s⟩
  · rintro ⟨rz,w,d,g,c,s⟩
    obtain ⟨u,rfl⟩ := l.onto w
    obtain ⟨k,rfl⟩ := l.onto d
    exact ⟨(l.radial_iff (.inl rfl) _).mpr rz,u,k,(l.grid p rfl rfl).mpr g,
      (l.corner _ _ _).mpr c,(l.same _ _ _).mpr s⟩

theorem times (p : Spine Q e f o) (ea : π a=e) (fb : π b=f) :
    Times (Pull Q π) a b x y z ↔ Times Q e f (π x) (π y) (π z) := by
  subst e f
  constructor
  · rintro ⟨u,k,g,h,r⟩
    exact ⟨π u,π k,(l.grid p rfl rfl).mp g,(l.grid p rfl rfl).mp h,l.radial r⟩
  · rintro ⟨_,d,g,h,r⟩
    obtain ⟨k,rfl⟩ := l.onto d
    obtain ⟨u,rfl,ru⟩ := l.lift_ray r
    exact ⟨u,k,(l.grid p rfl rfl).mpr g,(l.grid p rfl rfl).mpr h,ru⟩

#print axioms lift_ray
#print axioms corner
#print axioms grid_on
#print axioms grid
#print axioms adjoint
#print axioms plus
#print axioms times
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Lift
