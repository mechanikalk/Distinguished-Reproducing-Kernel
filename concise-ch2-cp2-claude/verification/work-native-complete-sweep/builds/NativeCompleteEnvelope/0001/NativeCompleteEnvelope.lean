import NativeCompleteEnvelopeBase

/-! The contact and unit panel are forced using only the given direction of edge inclusion. -/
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


variable {M N : X → X → Prop} {h : X}

theorem NearTest.contact (g : NearTest Q K e f o) :
    Anchor Q e ∧ ContactSlide Q e f o ∧ PanelPin Q e f o := by
  have p := g.spine
  obtain ⟨M,h,t,r⟩ := g.2.2.2
  have positive := r.positive g
  obtain ⟨m,me,_,_,rule⟩ := r
  obtain ⟨x,mx⟩ := m.onto o
  have rx := (p.low x).mpr (flip (m.along mx))
  obtain ⟨⟨v,row⟩,label⟩ := (rule x o rx mx o).mpr (positive.zero p)
  have stay := panel_left p (p.unit_left (show Radial Q e e from .inl rfl))
  have edge {z} (path : PanelMove Q e f o e e z e) : Q x z := by
    have val := (rule o e (zero_axis p.origin) me z).mpr (positive.loops path stay)
    exact g.2.1 x z ⟨o,v,label _ ((near_observed p.origin g.2.2.1).mp val),row⟩
  have hit := edge stay
  have slide := slide_relation m
  refine ⟨⟨o,x,p.origin,rx,negate_reverse p (along_adds p p.upright slide me mx),hit⟩,
    ⟨M,x,slide,me,mx,hit⟩,?_⟩
  intro z path
  have side := edge path
  obtain ⟨_,_,_,_,_,_,grid,_⟩ := path
  exact p.axis_unique grid.1 (.inl rfl) ((p.change rx (fun u => u _ hit) _ _).mp
    (form_same p (p.symmetric side) (p.symmetric hit)))

theorem NearTest.anchor (g : NearTest Q K e f o) : Anchor Q e := g.contact.1

theorem NearTest.abelian (g : NearTest Q K e f o) : Abelian Q e f :=
  fun k => panel_abelian g.spine g.contact.2.2 k

theorem NearTest.tests (g : NearTest Q K e f o) : DualTests Q e f o := by
  obtain ⟨ho,sy,thin,sec,ax,sw,_⟩ := g.1
  exact ⟨⟨ho,sy,thin,sec,ax,sw,g.contact.2.1⟩,(dilation_abelian g.spine g.anchor).mpr g.abelian⟩

theorem NearRun.origin (g : NearTest Q K e f o) (r : NearRun Q K e f o M h t) (z : X) :
    ConstantRow K o z ↔ z=e := by
  have p := g.spine
  have stay := panel_left p (p.unit_left (show Radial Q e e from .inl rfl))
  have positive := r.positive g
  obtain ⟨_,me,_,_,rule⟩ := r
  refine (near_observed p.origin g.2.2.1).symm.trans
    ((rule o e (zero_axis p.origin) me z).trans ?_)
  exact ⟨PanelTrack.unit_factor p g.abelian,fun eq => eq.symm ▸ positive.loops stay stay⟩

theorem NearRun.diagonal (g : NearTest Q K e f o) (r : NearRun Q K e f o M h t) (z : X) :
    K e e z ↔ z=t := by
  have observed := observed_at (r.origin g) e z
  obtain ⟨_,_,mh,clock,rule⟩ := r
  refine observed.symm.trans ((rule e h (.inl rfl) mh z).trans ?_)
  exact ⟨PanelTrack.same_factors g.spine g.abelian,fun eq => eq.symm ▸ clock⟩

theorem NearRun.same_end (g : NearTest Q K e f o)
    (r : NearRun Q K e f o M h t) (s : NearRun Q K e f o N k w) : t=w :=
  (s.diagonal g t).mp ((r.diagonal g t).mpr rfl)

#print axioms NearTest.contact
#print axioms NearTest.anchor
#print axioms NearTest.abelian
#print axioms NearTest.tests
#print axioms NearRun.origin
#print axioms NearRun.diagonal
#print axioms NearRun.same_end
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
