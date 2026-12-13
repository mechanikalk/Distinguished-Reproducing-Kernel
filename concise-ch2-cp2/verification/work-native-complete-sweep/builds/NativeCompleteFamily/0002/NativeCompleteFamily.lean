import NativeCompleteReturn

/-! Vary the length of a common run without changing the geometry. A row factor is computed from incidence alone. -/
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

def AtClock (Q : X → X → Prop) (e f o h t x y z : X) :=
  ∃ b, RowFactor Q e f o x y b ∧ PanelTrack Q e f o b h z t

theorem at_factor (p : Spine Q e f o) (a : Anchor Q e)
    (factor : Projective.form Q e true x y b) (h t z : X) :
    AtClock Q e f o h t x y z ↔ PanelTrack Q e f o b h z t := by
  refine ⟨?_,fun r => ⟨_,(row_factor p a x y _).mpr factor,r⟩⟩
  rintro ⟨v,hv,r⟩
  obtain ⟨_,_,_,one⟩ := form_value p true x y
  exact (one _ ((row_factor p a _ _ _).mp hv)).trans (one _ factor).symm ▸ r

theorem at_probes (p : Spine Q e f o) (a : Anchor Q e) (h t : X) :
    PreservesProbes Q (AtClock Q e f o h t) := by
  intro x y u v same z
  have row (x y b : X) := row_factor p a x y b
  exact exists_congr fun b => and_congr ((row x y b).trans
    ((first_probes p x y u v same b).trans (row u v b).symm)) Iff.rfl

theorem at_unit (p : Spine Q e f o) (a : Anchor Q e) (c : Abelian Q e f)
    (s : PositiveTrack Q e f o h t) (g : Projective.form Q e true x y e) (z : X) :
    AtClock Q e f o h t x y z ↔ z=e := by
  have stay := panel_left p (p.unit_left (show Radial Q e e from .inl rfl))
  exact (at_factor p a g h t z).trans
    ⟨PanelTrack.unit_factor p c,fun eq => eq.symm ▸ s.loops stay stay⟩

theorem at_origin (p : Spine Q e f o) (a : Anchor Q e) (c : Abelian Q e f)
    (s : PositiveTrack Q e f o h t) (z : X) :
    ConstantRow (AtClock Q e f o h t) o z ↔ z=e :=
  ⟨fun l => (at_unit p a c s (p.origin_form o) z).mp (l o),
    fun eq y => (at_unit p a c s (p.origin_form y) z).mpr eq⟩

theorem at_diagonal (p : Spine Q e f o) (a : Anchor Q e) (c : Abelian Q e f)
    (two : Plus Q e f e e h) (s : PositiveTrack Q e f o h t) (z : X) :
    AtClock Q e f o h t e e z ↔ z=t :=
  (at_factor p a (p.unit_form two) h t z).trans
    ⟨PanelTrack.same_factors p c,fun eq => eq.symm ▸ s.diagonal⟩

#print axioms AtClock
#print axioms at_factor
#print axioms at_probes
#print axioms at_unit
#print axioms at_origin
#print axioms at_diagonal
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
