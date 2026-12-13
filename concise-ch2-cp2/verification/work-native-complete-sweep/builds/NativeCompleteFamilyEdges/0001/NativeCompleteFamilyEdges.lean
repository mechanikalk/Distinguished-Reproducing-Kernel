import NativeCompleteFamily

/-! All positive members have the same incidence and constant-row mark. No choice of a terminal value enters the calculation. -/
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

variable (p : Spine Q e f o) (a : Anchor Q e) (c : Abelian Q e f)
    (two : Plus Q e f e e h) (s : PositiveTrack Q e f o h t)
include p a c two s

theorem at_zero (x y : X) : AtClock Q e f o h t x y o ↔ Q x y := by
  obtain ⟨b,rb,factor,_⟩ := form_value p true x y
  refine (at_factor p a factor _ _ _).trans (Iff.trans ?_ (contact_level p a factor).symm)
  refine ⟨fun r => ?_,fun eq => eq.symm ▸ s.zero p⟩
  rcases p.split rb with hb|nb
  · exact p.pin hb
  have live : ¬ Origin Q o := r (fun x _ => ¬ Origin Q x) p.unit
    (fun _ _ _ _ nx l _ => p.product_nonzero nx nb ((panel_product p c).mp l))
  exact (live p.origin).elim

theorem at_constant (x z : X) :
    ConstantRow (AtClock Q e f o h t) x z ↔ x=o ∧ z=e := by
  constructor
  · intro k
    have eq := (at_unit p a c s (form_origin p x) z).mp (k o)
    refine ⟨p.pin (fun y hit => ?_),eq⟩
    obtain ⟨b,_,factor,_⟩ := form_value p true x y
    have same := (at_factor p a factor h t z).mp (k y)
    have zero := (at_factor p a factor h t o).mp ((at_zero p a c two s x y).mpr hit)
    exact p.unit (((same.unique p a c two zero).symm.trans eq) ▸ p.origin)
  rintro ⟨rfl,rfl⟩
  exact (at_origin p a c s _).mpr rfl

theorem clock_edges : Equivalent Q (KernelEdges (AtClock Q e f o h t)) := by
  intro x y
  refine ⟨fun g => ⟨o,e,(at_zero p a c two s x y).mpr g,(at_origin p a c s e).mpr rfl⟩,?_⟩
  rintro ⟨z,v,l,k⟩
  exact (at_zero p a c two s x y).mp (((at_constant p a c two s z v).mp k).1 ▸ l)

#print axioms at_zero
#print axioms at_constant
#print axioms clock_edges
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
