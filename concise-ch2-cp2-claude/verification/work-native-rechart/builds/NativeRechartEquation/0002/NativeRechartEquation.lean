import NativeRechartOrigin

/-! The inverse point equation is forced by the translated row and conversely characterizes it. One factor commutes with its own translated value before global commutativity. -/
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
variable {e f g i j k x y z w o a b c r s t u v l : X}

open Projective (quadrance spread metric)
variable {U V W : X → X → Prop} {n q : X}
variable {A B K L : X → X → X → Prop} {S : X → X → Prop}

variable {M N D : X → X → Prop}

variable (p : Spine Q e f o)
include p

theorem unit_add_commutes (h : Plus Q e f e c a) (r : Radial Q e c)
    (ac : Times Q e f a c t) : Times Q e f c a t := by
  obtain ⟨_,cc⟩ := p.product r r
  obtain ⟨_,ca⟩ := p.product r h.1
  exact p.incidence.single p.moves (p.left_dist h (p.unit_right r) cc ca)
    (p.right_dist h (p.unit_left r) cc ac) ▸ ca

theorem value_scaled (v : ChartValue Q e o x y u) (h : Projective.form Q e true x y a) :
    ProjectiveScale Q e a u x := by
  have n := value_regular p v h
  obtain ⟨_,q,k⟩ := h
  have l := (p.incidence.projective_plus p.moves _ _ _).mp k
  obtain ⟨b,rb,r,_⟩ := pair_value p u y
  have ba := value_product p v r q l
  obtain ⟨_,ab⟩ := p.product l.1 rb
  obtain ⟨_,ac⟩ := p.product l.1 q.1
  have eq := p.cancel_right n (p.associate ab ba ac) (unit_add_commutes p l q.1 ac)
  obtain ⟨_,_,g,t,s⟩ := v
  obtain rfl := pair_unique p ((read_pair p _ _ _).mp g) r
  exact (scale_balance p (eq ▸ ab) l n u x).mp ⟨_,t,s⟩

theorem chart_equation (anc : Anchor Q e) (x y u : X) :
    RowChart Q e f o x y u ↔ ChartValue Q e o x y u := by
  refine ⟨fun t => (t.finite p anc).2,fun v => ?_⟩
  obtain ⟨_,_,h,_⟩ := form_value p true x y
  exact shift_scaled p anc h (value_regular p v h) (value_scaled p v h)

theorem chart_pole_iff (anc : Anchor Q e) (x y : X) :
    (¬ ∃ u, FiniteChart Q e f o x y u) ↔ Q x y := by
  obtain ⟨a,ra,h,_⟩ := form_value p true x y
  refine ⟨fun n => ?_,fun t ⟨_,c⟩ => c.1.away p t⟩
  rcases p.split ra with hz|na
  · exact (contact_level p anc h).mpr (p.pin hz)
  obtain ⟨_,u⟩ := (row_domain p anc _ _).mpr
    (fun l => na (((contact_level p anc h).mp l).symm ▸ p.origin))
  exact (n ⟨_,u.finite p anc⟩).elim

#print axioms unit_add_commutes
#print axioms value_scaled
#print axioms chart_equation
#print axioms chart_pole_iff
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
