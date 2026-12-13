import NativeRoleProfile

/-! The stopping property B is arbitrary. One-sided containment of the computed edges is enough to start. -/
set_option genInjectivity false
set_option maxHeartbeats 4000000
set_option maxRecDepth 16000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Seed Direction Generation Continuity
open NativeIncidenceDiagram (Area Scale Stretch Volume SignedVolume)
open Flow (Positive Ball End Later)
open Projective (Mark)
open NativeIncidencePlane (Origin Radial Grid Plus Times Opposite Difference Conjugate)
open AreaLaw
open PencilMoves (gram_axis zero_axis cancel_factor)
open NativeIncidencePlane (Numeral Inverse Pairing)
open PencilMoves (drawn_axis product_axis)
open NativeIncidencePlane (Same Corner AddPoint Power KernelGraph Bit Both EitherBit)
variable {X : Type} {Q P : X → X → Prop}
variable {e f g i j k x y z w o a b c r s t u v l d m n : X}

open Projective (quadrance spread metric)
variable {U V W : X → X → Prop} {q : X}
variable {A B K L : X → X → X → Prop} {S : X → X → Prop}


variable {M N D : X → X → Prop} {h : X} {B W : X → Prop} {A : X → X → X → X → Prop}
variable {G F H : (X → X → Prop) → Prop}

def Expansion (Q : X → X → Prop) (K : X → X → X → Prop) (e f o : X) (B : X → Prop) :=
  IncidenceSite Q e f o ∧ (∀ x y, KernelEdges K x y → Q x y) ∧ Populated K ∧
    Agree K (Evolve Q e f o B)

theorem Expansion.appears (g : Expansion Q K e f o B) : Populated (Evolve Q e f o B) := by
  obtain ⟨x,y,z,k⟩ := g.2.2.1
  exact ⟨x,y,z,(g.2.2.2 x y z).mp k⟩

theorem Expansion.base (g : Expansion Q K e f o B) : LoosePlane Q e f o := by
  obtain ⟨_,_,_,_,_,_,⟨_,_,_,_,m,me,_⟩,_⟩ := g.appears
  exact g.1.loose m me

theorem Expansion.spine (g : Expansion Q K e f o B) : Spine Q e f o := by
  apply g.base.spine
  intro he
  have all := g.base.collapse he
  obtain ⟨x,y,z,k⟩ := g.appears
  have l := (g.2.2.2 x y z).mpr k
  have row : ConstantRow K o o := by
    intro w
    rw [all w]
    rw [all x,all y,all z] at l
    exact l
  exact g.base.1 o (g.2.1 o o ⟨o,o,row o,row⟩)

theorem Expansion.not_initial (g : Expansion Q K e f o B) : ¬ B e := by
  intro init
  obtain ⟨_,_,_,h,_,_,tick,_⟩ := g.appears
  have row (x : X) : ConstantRow K x e := by
    intro y
    obtain ⟨a,r⟩ := entry_total g.spine x y
    exact (g.2.2.2 x y e).mpr ⟨h,e,a,tick,init,r,.start⟩
  exact g.base.1 e (g.2.1 o e ⟨e,e,row o e,row e⟩)

theorem Expansion.positive (g : Expansion Q K e f o B)
    (_v : ShiftEntry Q e f o e e h) (s : B t)
    (r : PanelTrack Q e f o b h z t) :
    PositiveTrack Q e f o h t := by
  rcases r.last with init|⟨_,w,prev,_,step⟩
  · exact (g.not_initial (init.2 ▸ s)).elim
  exact ⟨w,prev (fun _ y => PanelTrack Q e f o h h y y)
    .start (fun _ _ _ _ p _ m => p.step m m),step⟩


theorem Expansion.path (g : Expansion Q K e f o B) :
    ∃ h t, ShiftEntry Q e f o e e h ∧ B t ∧ PositiveTrack Q e f o h t := by
  obtain ⟨_,_,_,h,t,_,tick,stop,_,track⟩ := g.appears
  exact ⟨h,t,tick,stop,g.positive tick stop track⟩

theorem Expansion.unit (g : Expansion Q K e f o B) : ConstantRow K o e := by
  obtain ⟨h,t,tick,stop,run⟩ := g.path
  have p := g.spine
  have stay := panel_left p (p.unit_left (show Radial Q e e from .inl rfl))
  exact fun y => (g.2.2.2 o y e).mpr ⟨h,t,e,tick,stop,
    (shift_entry p o y e).mpr (p.origin_form y),run.loops stay stay⟩

theorem Expansion.contact (g : Expansion Q K e f o B) : Anchor Q e := by
  obtain ⟨h,t,tick,stop,positive⟩ := g.path
  have p := g.spine
  have ops := Seed.moves p.incidence p.moves
  have re : Radial Q e e := .inl rfl
  obtain ⟨b,neg⟩ := ops.solve p.origin re (zero_axis p.origin)
  have shift := (p.incidence.projective_plus p.moves _ _ _).mpr (ops.commute p.origin neg)
  have hit := (g.2.2.2 b e o).mpr ⟨h,t,o,tick,stop,
    (shift_entry p b e o).mpr (p.unit_form neg),positive.zero p⟩
  exact ⟨o,b,p.origin,shift.1,shift.2.2.2,g.2.1 b e ⟨o,e,hit,g.unit⟩⟩

#print axioms Expansion
#print axioms Expansion.appears
#print axioms Expansion.base
#print axioms Expansion.spine
#print axioms Expansion.not_initial
#print axioms Expansion.positive
#print axioms Expansion.path
#print axioms Expansion.unit
#print axioms Expansion.contact
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
