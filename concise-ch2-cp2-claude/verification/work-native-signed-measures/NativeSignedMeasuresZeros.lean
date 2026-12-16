import NativeStateSymmetryDual

/-! Zeros of the negative form and spread detect unit pairing. The spread test uses only a reading on its own domain. -/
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

theorem pole_form (p : Spine Q e f o) (v : Projective.form Q e false x y z) :
    Origin Q z ↔ Projective.pairing Q e x y e := by
  obtain ⟨b,h,t⟩ := v
  have add := (p.incidence.projective_plus p.moves b z e).mp t
  have ops := Seed.moves p.incidence p.moves
  constructor
  · intro hz
    exact (ops.single p.origin add (ops.plus_zero h.1 hz)).symm ▸ h
  · intro k
    obtain rfl := pair_unique p h k
    exact (ops.cancel p.origin add (ops.plus_zero h.1 p.origin)).symm ▸ p.origin

theorem pole_spread (p : Spine Q e f o) (a : Anchor Q e)
    (v : Projective.spread Q e false x y t) : Origin Q t ↔ Projective.pairing Q e x y e := by
  obtain ⟨_,_,_,r,inv,b,h,_,star,_,prod,out,_⟩ := v
  have mul := p.incidence.projective_times p.moves
  have i := (mul _ _ _).mp inv
  have j := (mul _ _ _).mp prod
  have l := (mul _ _ _).mp out
  have k := (conjugate_iff p a).mp ((projective_star_iff p).mp star)
  have nr : ¬ Origin Q r := by
    intro hr
    obtain rfl := p.pin hr
    exact p.unit ((p.incidence.rays.single i (p.times_zero_right (product_axes i).1)).symm ▸ p.origin)
  apply Iff.trans _ (pole_form p h)
  constructor
  · intro ht
    rcases p.split k.radial with hb|nb
    · exact hb
    exact (p.product_nonzero (p.product_nonzero nb (k.live p nb) j) nr l ht).elim
  · intro hb
    obtain rfl := p.pin hb
    obtain rfl := p.incidence.rays.single j (p.times_zero_left k.1)
    exact (p.incidence.rays.single l (p.times_zero_left (product_axes i).2)).symm ▸ p.origin

#print axioms pole_form
#print axioms pole_spread
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
