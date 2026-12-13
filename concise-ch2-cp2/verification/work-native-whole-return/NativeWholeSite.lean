import NativeWholeBase

/-! The motions used to recognize the axes need only transport incidence. Extra labels in the original table do not enter the motion test. -/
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

variable {M : X → X → Prop} {h : X} {B : X → Prop}

def IncidenceSite (Q : X → X → Prop) (e f o : X) :=
  Origin Q o ∧ (∀ x y, Radial Q e x → Q x y → Q y x) ∧
    TwoSections Q e f o ∧ ExchangeAxes Q e f ∧
    ∀ x, ∃ D y, Bridge Q Q D ∧ D x y ∧ Radial Q e y ∧ ∀ z, D z y → ¬ x≠z

def Retained (K : X → X → X → Prop) (e f o : X) (B : X → Prop) :=
  let Q := KernelEdges K
  let L := Evolve Q e f o B
  IncidenceSite Q e f o ∧ Populated L ∧ ∀ x y z, L x y z → K x y z

theorem BareSite.incidence (g : BareSite K e f o) : IncidenceSite (KernelEdges K) e f o := by
  obtain ⟨ho,rev,sec,ax,move⟩ := g
  refine ⟨ho,rev,sec,ax,?_⟩
  intro x
  obtain ⟨_,_,t,r⟩ := move x
  exact ⟨_,_,t.bridge,r⟩

theorem datum_incidence (d : Datum K e f o) : IncidenceSite (KernelEdges K) e f o :=
  (datum_site d).incidence

theorem IncidenceSite.loose (g : IncidenceSite Q e f o) (m : Slide Q f M)
    (start : M o e) : LoosePlane Q e f o := by
  obtain ⟨ho,rev,sec,ax,move⟩ := g
  have into : MovesInto Q (fun _ _ _ => True) e := by
    intro x
    obtain ⟨_,_,b,r⟩ := move x
    exact ⟨_,_,⟨b.left,b.right,fun _ _ _ => Iff.rfl⟩,b,r⟩
  obtain ⟨_,back⟩ := m.onto o
  refine ⟨ho,?_,motion_thin ho sec ax into,sec,ax,motion_sweep into,
    M,_,slide_relation m,start,back⟩
  intro x y hit
  obtain ⟨_,_,b,xu,ru,_⟩ := move x
  obtain ⟨_,yv⟩ := b.left y
  exact (b.edge yv xu).mpr (rev _ _ ru ((b.edge xu yv).mp hit))

theorem Retained.base (g : Retained K e f o B) : LoosePlane (KernelEdges K) e f o := by
  obtain ⟨_,_,_,_,_,_,⟨_,_,_,_,m,me,_⟩,_⟩ := g.2.1
  exact g.1.loose m me

theorem Retained.spine (g : Retained K e f o B) : Spine (KernelEdges K) e f o := by
  apply g.base.spine
  intro he
  have all := g.base.collapse he
  obtain ⟨x,y,z,k⟩ := g.2.1
  have l := g.2.2 x y z k
  have row : ConstantRow K o o := by
    intro w
    rw [all w]
    rw [all x,all y,all z] at l
    exact l
  exact g.base.1 o ⟨o,o,row o,row⟩

theorem Retained.not_initial (g : Retained K e f o B) : ¬ B e := by
  intro init
  obtain ⟨_,_,_,h,_,_,tick,_⟩ := g.2.1
  have row (x : X) : ConstantRow K x e := by
    intro y
    obtain ⟨a,r⟩ := entry_total g.spine x y
    exact g.2.2 x y e ⟨h,e,a,tick,init,r,.start⟩
  exact g.base.1 e ⟨e,e,row o e,row e⟩

theorem Retained.positive (g : Retained K e f o B)
    (_v : ShiftEntry (KernelEdges K) e f o e e h) (s : B t)
    (r : PanelTrack (KernelEdges K) e f o b h z t) :
    PositiveTrack (KernelEdges K) e f o h t := by
  rcases r.last with init|⟨_,w,prev,_,step⟩
  · exact (g.not_initial (init.2 ▸ s)).elim
  exact ⟨w,prev (fun _ y => PanelTrack (KernelEdges K) e f o h h y y)
    .start (fun _ _ _ _ p _ m => p.step m m),step⟩

theorem Retained.anchor (g : Retained K e f o B) : Anchor (KernelEdges K) e := by
  have p := g.spine
  have ops := Seed.moves p.incidence p.moves
  have re : Radial (KernelEdges K) e e := .inl rfl
  obtain ⟨_,_,_,h,t,_,tick,stop,_,track⟩ := g.2.1
  have positive := g.positive tick stop track
  have stay := panel_left p (p.unit_left re)
  have row : ConstantRow K o e :=
    fun y => g.2.2 o y e ⟨h,t,e,tick,stop,
      (shift_entry p o y e).mpr (p.origin_form y),positive.loops stay stay⟩
  obtain ⟨b,neg⟩ := ops.solve p.origin re (zero_axis p.origin)
  have shift := (p.incidence.projective_plus p.moves _ _ _).mpr (ops.commute p.origin neg)
  have hit := g.2.2 b e o ⟨h,t,o,tick,stop,
    (shift_entry p b e o).mpr (p.unit_form neg),positive.zero p⟩
  exact ⟨o,b,p.origin,shift.1,shift.2.2.2,o,e,hit,row⟩

#print axioms IncidenceSite
#print axioms Retained
#print axioms BareSite.incidence
#print axioms datum_incidence
#print axioms IncidenceSite.loose
#print axioms Retained.base
#print axioms Retained.spine
#print axioms Retained.not_initial
#print axioms Retained.positive
#print axioms Retained.anchor
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
