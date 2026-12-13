import NativePolarTransportBase

/-! Pull incidence and motions back along a surjection. Only fibres over
the marked line require literal uniqueness. Other fibres need only exclude
a proof of distinctness. -/
set_option genInjectivity false
set_option maxHeartbeats 4000000
set_option maxRecDepth 16000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar
open Seed Direction Generation
open NativeIncidencePlane (Origin Radial Same)
variable {X Y : Type} {Q M : X → X → Prop} {π : Y → X}
variable {e f o : X} {a b c k u v : Y}

def Pull (Q : X → X → Prop) (π : Y → X) (u v : Y) := Q (π u) (π v)

structure Lift (Q : X → X → Prop) (e : X) (π : Y → X) : Prop where
  onto : ∀ x, ∃ y, π y=x
  single : ∀ {u v}, Radial Q e (π u) → π u=π v → u=v
  thin : ∀ {u v}, π u=π v → ¬u≠v

namespace Lift
variable (l : Lift Q e π)
include l

theorem bridge : Bridge (Pull Q π) Q (fun y x => π y=x) :=
  ⟨fun _ => ⟨_,rfl⟩,l.onto,fun p q => by cases p; cases q; exact Iff.rfl⟩

theorem origin (u : Y) : Origin (Pull Q π) u ↔ Origin Q (π u) :=
  l.bridge.origin rfl

theorem same (k u v : Y) : Same (Pull Q π) k u v ↔ Same Q (π k) (π u) (π v) :=
  ⟨l.bridge.same rfl rfl rfl,l.bridge.flip.same rfl rfl rfl⟩

theorem radial (r : Radial (Pull Q π) k u) : Radial Q (π k) (π u) := by
  obtain ⟨_,eq,_,t⟩ := l.bridge.ray rfl r
  exact eq.symm ▸ t

theorem radial_iff (rk : Radial Q e (π k)) (u : Y) :
    Radial (Pull Q π) k u ↔ Radial Q (π k) (π u) := by
  refine ⟨l.radial,?_⟩
  rintro (h|h)
  · exact .inl (l.single rk h)
  · exact .inr fun ⟨_,a,b⟩ => h ⟨_,a,b⟩

theorem transport (m : Bridge Q Q M) : Bridge (Pull Q π) (Pull Q π) (Pull M π) := by
  constructor
  · intro x
    obtain ⟨y,d⟩ := m.left (π x)
    obtain ⟨_,rfl⟩ := l.onto y
    exact ⟨_,d⟩
  · intro y
    obtain ⟨x,d⟩ := m.right (π y)
    obtain ⟨_,rfl⟩ := l.onto x
    exact ⟨_,d⟩
  · exact fun d t => m.edge d t

theorem parallel (m : Generation.Parallel Q M) :
    Generation.Parallel (Pull Q π) (Pull M π) := by
  constructor
  · intro x
    obtain ⟨y,d⟩ := m.total (π x)
    obtain ⟨_,rfl⟩ := l.onto y
    exact ⟨_,d⟩
  · intro y
    obtain ⟨x,d⟩ := m.onto (π y)
    obtain ⟨_,rfl⟩ := l.onto x
    exact ⟨_,d⟩
  · intro k x y u v nk xu yv
    exact (l.same k x y).trans ((m.compare (fun z => nk ((l.origin k).mpr z)) xu yv).trans
      (l.same k u v).symm)

theorem slide (m : Slide Q (π k) M) : Slide (Pull Q π) k (Pull M π) :=
  ⟨l.parallel m.toParallel,fun h => (l.same _ _ _).mpr (m.along h)⟩

theorem spine (p : Spine Q e f o) (ea : π a=e) (fb : π b=f) (oc : π c=o) :
    Spine (Pull Q π) a b c := by
  subst e f o
  have axis := l.radial_iff (k:=a) (.inl rfl)
  refine ⟨(l.origin c).mpr p.origin,?_,fun h => p.unit ((l.origin a).mp h),
    fun x => (axis x).trans ((p.low _).trans (l.same b c x).symm),?_,?_,?_,?_,?_,?_⟩
  · intro x hx
    have h := (l.origin x).mp hx
    exact l.single (PencilMoves.zero_axis h) (p.pin h)
  · intro x rx nx y
    have r := l.radial rx
    exact (l.radial_iff r y).trans ((p.pencil r (fun h => nx ((l.origin x).mpr h)) _).trans
      (axis y).symm)
  · exact fun r hit => p.reverse (l.radial r) hit
  · obtain ⟨_,d,ef,fe,fix⟩ := p.exchange
    refine ⟨_,l.transport d,ef,fe,?_⟩
    intro k x ck r
    exact fix ⟨(l.same _ _ _).mp ck.1,(l.same _ _ _).mp ck.2⟩ (l.radial r)
  · intro x
    obtain ⟨_,y,m,xy,r,back⟩ := p.orbits (π x)
    obtain ⟨_,rfl⟩ := l.onto y
    exact ⟨_,_,l.transport m,xy,(axis _).mpr r,
      fun z zy ne => back (π z) zy (fun eq => l.thin eq ne)⟩
  · intro x
    obtain ⟨_,y,m,xy,s⟩ := p.center (π x)
    obtain ⟨_,rfl⟩ := l.onto y
    exact ⟨_,_,l.slide m,xy,(l.same _ _ _).mpr s⟩
  · intro x rx nx
    obtain ⟨_,m,mo,ex⟩ := p.normalize (l.radial rx) (fun h => nx ((l.origin x).mpr h))
    exact ⟨_,c,l.parallel m,(l.origin c).mpr p.origin,mo,ex⟩

theorem step_on (ea : π a=e) (fb : π b=f) (oc : π c=o) (s : Step Q e f o) :
    Step (Pull Q π) a b c := by
  subst e f o
  obtain ⟨_,x,m,oe,xo,hit⟩ := s
  obtain ⟨_,rfl⟩ := l.onto x
  exact ⟨_,_,l.slide m,oe,xo,hit⟩

theorem step (_p : Spine Q e f o) (ea : π a=e) (fb : π b=f) (oc : π c=o) :
    Step Q e f o → Step (Pull Q π) a b c :=
  l.step_on ea fb oc

#print axioms Pull
#print axioms Lift
#print axioms bridge
#print axioms origin
#print axioms same
#print axioms radial
#print axioms radial_iff
#print axioms transport
#print axioms parallel
#print axioms slide
#print axioms spine
#print axioms step_on
#print axioms step
end Lift
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar
