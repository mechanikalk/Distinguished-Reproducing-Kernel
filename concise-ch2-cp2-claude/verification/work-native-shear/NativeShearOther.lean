import NativeShearDirect

/-! Derive the second comparison from the same scale test after a half-turn. -/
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

def OtherScale (Q : X → X → Prop) (e x y z : X) :=
  ∃ v, HalfTurn Q x v ∧ Follow Q e v y z

theorem turn_pair (p : Spine Q e f o) (m : HalfTurn Q x v)
    (g : Projective.pairing Q e x y a) (k : Projective.pairing Q e v y b) :
    Plus Q e f a b o := by
  have h := half_turn p
  obtain ⟨_,r,s⟩ := h.2.1
  have fix : HalfTurn Q o o := p.pin r ▸ s
  obtain ⟨_,t⟩ := h.1.total e
  obtain ⟨_,u⟩ := p.product (p.parallel_axis h.1 fix (.inl rfl) t) g.1
  obtain rfl := pair_unique p (pair_left p h.1 fix t m g u) k
  exact p.right_dist (turn_value p h t) (p.unit_left g.1) u (p.times_zero_left g.1)

theorem add_opposite (p : Spine Q e f o) (h : Plus Q e f a b o) :
    Projective.plus Q e e b z ↔ Projective.minus Q e e a z := by
  have m := Seed.moves p.incidence p.moves
  have add := p.incidence.projective_plus p.moves
  have neg := m.commute p.origin h
  have re : Radial Q e e := .inl rfl
  obtain ⟨d,ed⟩ := m.sum_exists p.origin re ((add _ _ _).mpr h).2.1
  obtain ⟨_,da⟩ := m.sum_exists p.origin ed.1 ((add _ _ _).mpr h).1
  have eq := p.plus_assoc ed neg da (m.plus_zero re p.origin)
  have step : Plus Q e f a d e := m.commute p.origin (eq ▸ da)
  exact (add e b z).trans (Iff.trans
    ⟨fun (v : Plus Q e f e b z) => m.single p.origin ed v ▸ step,fun (v : Plus Q e f a z e) => m.cancel p.origin step v ▸ ed⟩
      (add a z e).symm)

theorem other_iff (p : Spine Q e f o) :
    OtherScale Q e x y z ↔ Projective.form Q e false x y z := by
  constructor
  · rintro ⟨v,h,s⟩
    obtain ⟨b,k,l⟩ := follow_form p s
    obtain ⟨a,_,g,_⟩ := pair_value p x y
    exact ⟨a,g,(add_opposite p (turn_pair p h g k)).mp l⟩
  rintro ⟨a,g,l⟩
  obtain ⟨v,h⟩ := (half_turn p).1.total x
  obtain ⟨b,_,k,_⟩ := pair_value p v y
  exact ⟨v,h,form_follow p ⟨b,k,(add_opposite p (turn_pair p h g k)).mpr l⟩⟩

#print axioms OtherScale
#print axioms turn_pair
#print axioms add_opposite
#print axioms other_iff
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
