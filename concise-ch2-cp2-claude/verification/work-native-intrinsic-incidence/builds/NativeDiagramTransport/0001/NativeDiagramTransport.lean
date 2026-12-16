import NativeIncidenceDiagram

/-! The incidence diagrams depend only on the relation. Contact also
requires that the map carry the motion to the relabeled motion. -/
set_option genInjectivity false
namespace Concise.NativeIncidenceDiagram
open NativeIncidencePlane (Radial)
variable {X Y : Type}

structure Relabel (Q : X → X → Prop) (R : Y → Y → Prop) where
  send : X → Y
  inj : ∀ {x y}, send x=send y → x=y
  onto : ∀ y, ∃ x, send x=y
  respects : ∀ x y, Q x y ↔ R (send x) (send y)

namespace Relabel
variable {Q : X → X → Prop} {R : Y → Y → Prop} (e : Relabel Q R)
include e

theorem edge : Edge Q ↔ Edge R := by
  constructor
  · rintro ⟨x,y,h⟩
    exact ⟨_,_,(e.respects x y).mp h⟩
  · rintro ⟨x,y,h⟩
    obtain ⟨a,rfl⟩ := e.onto x
    obtain ⟨b,rfl⟩ := e.onto y
    exact ⟨a,b,(e.respects a b).mpr h⟩

theorem fork : Fork Q ↔ Fork R := by
  constructor
  · rintro ⟨x,y,z,h,hx,hy⟩
    exact ⟨e.send x,e.send y,e.send z,fun he => h (e.inj he),
      (e.respects _ _).mp hx,(e.respects _ _).mp hy⟩
  · rintro ⟨x,y,z,h,hx,hy⟩
    obtain ⟨a,rfl⟩ := e.onto x
    obtain ⟨b,rfl⟩ := e.onto y
    obtain ⟨c,rfl⟩ := e.onto z
    exact ⟨a,b,c,fun he => h (congrArg e.send he),
      (e.respects _ _).mpr hx,(e.respects _ _).mpr hy⟩

theorem box : Box Q ↔ Box R := by
  constructor
  · rintro ⟨x,y,z,w,h,g,hxz,hyz,hxw,hyw⟩
    exact ⟨e.send x,e.send y,e.send z,e.send w,fun he => h (e.inj he),fun he => g (e.inj he),
      (e.respects _ _).mp hxz,(e.respects _ _).mp hyz,
      (e.respects _ _).mp hxw,(e.respects _ _).mp hyw⟩
  · rintro ⟨x,y,z,w,h,g,hxz,hyz,hxw,hyw⟩
    obtain ⟨a,rfl⟩ := e.onto x
    obtain ⟨b,rfl⟩ := e.onto y
    obtain ⟨c,rfl⟩ := e.onto z
    obtain ⟨d,rfl⟩ := e.onto w
    exact ⟨a,b,c,d,fun he => h (congrArg e.send he),fun he => g (congrArg e.send he),
      (e.respects _ _).mpr hxz,(e.respects _ _).mpr hyz,
      (e.respects _ _).mpr hxw,(e.respects _ _).mpr hyw⟩

theorem radial (x y : X) : Radial Q x y ↔ Radial R (e.send x) (e.send y) := by
  constructor
  · rintro (h|h)
    · exact .inl (congrArg e.send h)
    · right
      rintro ⟨z,hx,hy⟩
      obtain ⟨w,rfl⟩ := e.onto z
      exact h ⟨w,(e.respects _ _).mpr hx,(e.respects _ _).mpr hy⟩
  · rintro (h|h)
    · exact .inl (e.inj h)
    · right
      rintro ⟨z,hx,hy⟩
      exact h ⟨e.send z,(e.respects _ _).mp hx,(e.respects _ _).mp hy⟩

theorem contact {g : X → X} {k : Y → Y} (h : ∀ x, e.send (g x)=k (e.send x)) (u : X) :
    Contact Q g u ↔ Contact R k (e.send u) := by
  unfold Contact
  rw [← h u,← h (g u)]
  constructor
  · rintro ⟨hc,hr⟩
    refine ⟨(e.respects _ _).mp hc,?_⟩
    intro z hz hu
    obtain ⟨w,rfl⟩ := e.onto z
    exact hr w ((e.radial _ _).mpr hz) ((e.respects _ _).mpr hu)
  · rintro ⟨hc,hr⟩
    exact ⟨(e.respects _ _).mpr hc,fun z hz hu =>
      hr (e.send z) ((e.radial _ _).mp hz) ((e.respects _ _).mp hu)⟩

#print axioms edge
#print axioms fork
#print axioms box
#print axioms radial
#print axioms contact
end Relabel
end Concise.NativeIncidenceDiagram
