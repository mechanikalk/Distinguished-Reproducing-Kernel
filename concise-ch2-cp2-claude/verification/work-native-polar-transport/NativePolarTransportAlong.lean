import NativePolarTransportSurvey

/-! Project a table motion by retaining its two representatives together.
At an axial target, the lift has only one representative. This gives the
required uniqueness up to double negation in the orbit condition. -/
set_option genInjectivity false
set_option maxHeartbeats 4000000
set_option maxRecDepth 16000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar
open Seed Direction Generation
variable {X Y : Type} {Q R : X → X → Prop} {π : Y → X} {S : Y → Y → Prop}
variable {e f o : X} {u v : Y} {K : X → X → X → Prop}

def Push (π : Y → X) (S : Y → Y → Prop) (x y : X) :=
  ∃ a b, π a=x ∧ π b=y ∧ S a b

namespace Lift
variable (l : Lift Q e π)
include l

theorem push_transport (t : Transport (Table K π) S) : Transport K (Push π S) := by
  refine ⟨?_,?_,?_⟩
  · intro x
    obtain ⟨a,rfl⟩ := l.onto x
    obtain ⟨b,ab⟩ := t.1 a
    exact ⟨_,a,b,rfl,rfl,ab⟩
  · intro y
    obtain ⟨b,rfl⟩ := l.onto y
    obtain ⟨a,ab⟩ := t.2.1 b
    exact ⟨_,a,b,rfl,rfl,ab⟩
  · rintro _ _ _ _ ⟨a,b,rfl,rfl,ab⟩ ⟨c,d,rfl,rfl,cd⟩ z
    obtain ⟨w,rfl⟩ := l.onto z
    exact t.2.2 ab cd w

theorem pull_transport (t : Transport K R) : Transport (Table K π) (Pull R π) := by
  refine ⟨?_,?_,fun r s z => t.2.2 r s (π z)⟩
  · intro x
    obtain ⟨b,xb⟩ := t.1 (π x)
    obtain ⟨_,rfl⟩ := l.onto b
    exact ⟨_,xb⟩
  · intro y
    obtain ⟨a,ay⟩ := t.2.1 (π y)
    obtain ⟨_,rfl⟩ := l.onto a
    exact ⟨_,ay⟩

theorem along (eu : π u=e) (fv : π v=f) :
    AlongTable (Pull Q π) u v (Table K π) ↔ AlongTable Q e f K := by
  subst e f
  constructor
  · rintro ⟨⟨_,m,uv,vu,fix⟩,reach⟩
    refine ⟨⟨_,l.push_transport m,⟨u,v,rfl,rfl,uv⟩,⟨v,u,rfl,rfl,vu⟩,?_⟩,?_⟩
    · intro k x ck r
      obtain ⟨a,rfl⟩ := l.onto k
      obtain ⟨b,rfl,rb⟩ := l.lift_ray r
      exact ⟨b,b,rfl,rfl,fix a b ((l.corner _ _ _).mpr ck) rb⟩
    · intro x
      obtain ⟨a,rfl⟩ := l.onto x
      obtain ⟨_,b,n,ab,rb,back⟩ := reach a
      have r := l.radial rb
      refine ⟨_,_,l.push_transport n,⟨a,b,rfl,rfl,ab⟩,r,?_⟩
      rintro _ ⟨c,d,rfl,db,cd⟩ ne
      obtain rfl := l.single r db.symm
      exact back c cd (fun eq => ne (congrArg π eq))
  · rintro ⟨⟨_,m,uv,vu,fix⟩,reach⟩
    refine ⟨⟨_,l.pull_transport m,uv,vu,?_⟩,?_⟩
    · exact fun _ _ ck r => fix _ _ ((l.corner _ _ _).mp ck) (l.radial r)
    · intro x
      obtain ⟨_,y,n,xy,ry,back⟩ := reach (π x)
      obtain ⟨b,rfl⟩ := l.onto y
      exact ⟨_,b,l.pull_transport n,xy,(l.axis_iff rfl b).mpr ry,
        fun z zy ne => back (π z) zy (fun eq => l.thin eq ne)⟩

#print axioms Push
#print axioms push_transport
#print axioms pull_transport
#print axioms along
end Lift

theorem along_direct (p : Spine Q e f o) (a : Anchor Q e) (c : Abelian Q e f)
    (s : Bool) (eq : Agree K (Dual Q e s)) : AlongTable Q e f K := by
  have d := flag_drawing p a c
  have m := (planar_iff.mp d.plane).mobile d.spine.origin
  have l := flag_lift p
  apply (l.along (u:=east p) (v:=north p) rfl rfl).mp
  exact along_of_mobile m s
    ((l.dual_agree p (a:=east p) (b:=north p) (c:=center p) rfl rfl rfl a s).mpr eq)

#print axioms along_direct
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar
