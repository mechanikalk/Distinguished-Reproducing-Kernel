import NativeStateSymmetryDual

/-! Incidence after a half-turn in the first argument detects the unit pairing. -/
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
variable {U V W : X → X → Prop} {n h q : X}
variable {A B K L : X → X → X → Prop} {S : X → X → Prop}

variable {M N D : X → X → Prop}


theorem pole_left (p : Spine Q e f o) (a : Anchor Q e) (neg : HalfTurn Q x z) (y : X) :
    Q z y ↔ Projective.pairing Q e x y e := by
  have t := half_turn p
  obtain ⟨_,ho,fix⟩ := t.2.1
  have oo : HalfTurn Q o o := p.pin ho ▸ fix
  obtain ⟨_,du⟩ := t.1.total e
  have ru := p.parallel_axis t.1 oo (.inl rfl) du
  obtain ⟨_,rr,g,_⟩ := pair_value p x y
  obtain ⟨_,m⟩ := p.product ru rr
  have rev := pair_left p t.1 oo du neg g m
  have sum := p.right_dist (turn_value p t du) (p.unit_left rr) m (p.times_zero_left rr)
  have ops := Seed.moves p.incidence p.moves
  refine ((pair_hit p rev).trans (anchor_edge p.incidence p.moves a (product_axis m))).trans ?_
  constructor
  · rintro ⟨_,hz,ev⟩
    have eq := ops.cancel p.origin (ops.commute p.origin sum)
      (ops.commute p.origin (p.pin hz ▸ ev))
    exact eq ▸ g
  · intro h
    exact ⟨o,p.origin,pair_unique p g h ▸ sum⟩

theorem pole_cross (p : Spine Q e f o) (a : Anchor Q e) (x y : X) :
    (∃ z, HalfTurn Q x z ∧ Q z y) ↔ Projective.pairing Q e x y e := by
  constructor
  · rintro ⟨_,neg,hit⟩
    exact (pole_left p a neg y).mp hit
  · intro g
    obtain ⟨z,neg⟩ := (half_turn p).1.total x
    exact ⟨z,neg,(pole_left p a neg y).mpr g⟩

theorem pole_pair (p : Spine Q e f o) (a : Anchor Q e) (x : X) :
    ContactUnit Q x ↔ Projective.pairing Q e x x e := by
  refine Iff.trans ?_ (pole_cross p a x x)
  constructor
  · rintro ⟨_,z,t,d,h⟩
    exact ⟨z,⟨_,t,d⟩,p.symmetric h⟩
  · rintro ⟨z,⟨_,t,d⟩,h⟩
    exact ⟨_,z,t,d,p.symmetric h⟩

#print axioms pole_left
#print axioms pole_cross
#print axioms pole_pair
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
