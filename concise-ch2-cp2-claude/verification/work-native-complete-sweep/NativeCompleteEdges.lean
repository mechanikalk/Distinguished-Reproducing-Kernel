import NativeCompleteEnvelope

/-! Identity probes move any hit to the first axis. The slide there reaches zero at every positive length. -/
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


theorem NearTest.unit_row (g : NearTest Q K e f o) : ConstantRow K o e := by
  obtain ⟨_,_,_,r⟩ := g.2.2.2
  have pos := r.positive g
  obtain ⟨_,me,_,_,rule⟩ := r
  have p := g.spine
  have stay := panel_left p (p.unit_left (show Radial Q e e from .inl rfl))
  exact (near_observed p.origin g.2.2.1).mp
    ((rule o e (zero_axis p.origin) me e).mpr (pos.loops stay stay))

theorem NearTest.zero_iff (g : NearTest Q K e f o) (x y : X) : Q x y ↔ K x y o := by
  have p := g.spine
  obtain ⟨M,h,t,r⟩ := g.2.2.2
  have pos := r.positive g
  obtain ⟨m,me,_,_,rule⟩ := r
  refine ⟨fun hit => ?_,fun label => g.2.1 x y ⟨o,e,label,g.unit_row⟩⟩
  obtain ⟨a,ra,pair,_⟩ := pair_value p x y
  have same := (probe_equal p pair (p.unit_pair ra)).mpr rfl
  have ae : Q a e := by
    obtain ⟨_,rfl,q⟩ := (same Eq (identity_dilation Q)).mp ⟨y,rfl,hit⟩
    exact q
  have move := (slide_hit p g.anchor m me ra).mp ae
  have obs := (rule a o ra move o).mpr (pos.zero p)
  exact (g.2.2.1 x y a e same o).mpr (obs.2 e g.unit_row)

theorem NearTest.edges (g : NearTest Q K e f o) : Equivalent Q (KernelEdges K) := by
  intro x y
  exact ⟨fun hit => ⟨o,e,(g.zero_iff x y).mp hit,g.unit_row⟩,g.2.1 x y⟩

#print axioms NearTest.unit_row
#print axioms NearTest.zero_iff
#print axioms NearTest.edges
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
