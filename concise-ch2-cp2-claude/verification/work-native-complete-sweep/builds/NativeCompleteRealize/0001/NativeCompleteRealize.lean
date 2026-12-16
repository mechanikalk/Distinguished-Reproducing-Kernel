import NativeCompleteFamilyEdges
import NativeCompleteDirection

/-! Realize every positive clock value before imposing the return test, with common label-preserving motions coming from the pairing. -/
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

theorem at_transport (p : Spine Q e f o) (a : Anchor Q e) (h t : X)
    (m : Transport (Projective.form Q e true) D) : Transport (AtClock Q e f o h t) D := by
  refine ⟨m.1,m.2.1,?_⟩
  intro x y u v f1 f2 z
  obtain ⟨_,_,r,_⟩ := form_value p true x y
  exact (at_factor p a r h t z).trans (at_factor p a ((m.2.2 f1 f2 _).mp r) h t z).symm

theorem at_moves (p : Spine Q e f o) (a : Anchor Q e) (c : Abelian Q e f) (h t : X) :
    MovesInto Q (AtClock Q e f o h t) e := by
  intro x
  obtain ⟨_,_,m,rest⟩ := form_moves p a c x
  exact ⟨_,_,at_transport p a h t m,rest⟩

theorem at_survey (p : Spine Q e f o) (a : Anchor Q e) (c : Abelian Q e f)
    (two : Plus Q e f e e h) (s : PositiveTrack Q e f o h t) :
    SurveyInput Q (AtClock Q e f o h t) e f o := by
  obtain ⟨M,m,me⟩ := p.axis_slide (.inl rfl)
  obtain ⟨_,mk⟩ := m.total e
  have inc := shifted_increment p (slide_relation m) me (.inl rfl) mk
  have mh := p.incidence.single p.moves inc two ▸ mk
  refine ⟨fun x y => (clock_edges p a c two s x y).mpr,p.origin,fun _ _ _ hit => p.symmetric hit,
    two_sections p,p.exchange,at_moves p a c h t,at_probes p a h t,M,h,t,m,me,mh,s.diagonal,?_⟩
  intro x b rx mb z
  have plus := shifted_increment p (slide_relation m) me rx mb
  exact (observed_at (at_origin p a c s) x z).trans (at_factor p a (p.unit_form plus) h t z)

theorem NearRun.classify (g : NearTest Q K e f o) (r : NearRun Q K e f o M h t) :
    Agree K (AtClock Q e f o h t) := by
  have p := g.spine
  have post := at_probes p g.anchor h t
  have orig := r.origin g
  obtain ⟨m,me,_,_,rule⟩ := r
  intro x y z
  obtain ⟨b,rb,k,_⟩ := pair_value p x y
  obtain ⟨_,moved⟩ := m.total b
  have inc := shifted_increment p (slide_relation m) me rb moved
  exact (project_label p g.2.2.1 k).trans (((observed_at orig b z).symm.trans
    ((rule _ _ rb moved z).trans (at_factor p g.anchor (p.unit_form inc) h t z).symm)).trans
      (project_label p post k).symm)

theorem survey_class (g : SurveyInput Q K e f o) :
    ∃ h t, Plus Q e f e e h ∧ PositiveTrack Q e f o h t ∧ Agree K (AtClock Q e f o h t) := by
  have b := g.near
  obtain ⟨_,_,_,r⟩ := b.2.2.2
  exact ⟨_,_,shifted_increment b.spine (slide_relation r.1) r.2.1 (.inl rfl) r.2.2.1,
    r.positive b,r.classify b⟩

#print axioms at_transport
#print axioms at_moves
#print axioms at_survey
#print axioms NearRun.classify
#print axioms survey_class
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
