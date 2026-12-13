import NativeTableResponseWalk

/-! The shifted composition of two radial motions acts by an ordered factor on the line. -/
set_option genInjectivity false
set_option maxHeartbeats 4000000
set_option maxRecDepth 16000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction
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
variable {e f g i j k x y z w o a b c d r s t u v l : X}

open Projective (quadrance spread metric)
variable {U V W : X → X → Prop} {n h q : X}
variable {A B K L : X → X → X → Prop} {S : X → X → Prop}

variable {M N D : X → X → Prop}
variable (p : Spine Q e f o)
include p

theorem advance_iff (u : Dilation Q U) (v : Dilation Q V) (ux : U e x) (vk : V e k)
    (xk : Times Q e f x k a) (ea : Plus Q e f e a h) (rr : Radial Q e r) :
    Advance Q e U V r s ↔ Times Q e f h r s := by
  have add := p.incidence.projective_plus p.moves
  have entry {w b} (rw : V r w) (wb : U w b) : Times Q e f a r b := by
    have kr := p.incidence.product p.moves v vk rr rw
    exact p.associate xk kr (p.incidence.product p.moves u ux (product_axis kr) wb)
  constructor
  · rintro ⟨rs,w,b,rw,wb,t⟩
    have ab := entry rw wb
    obtain ⟨_,g⟩ := p.product ea.1 rr
    have sum := p.right_dist ea (p.unit_left rr) ab g
    exact p.incidence.single p.moves sum ((add _ _ _).mp ⟨rr,product_axis ab,rs,t⟩) ▸ g
  · intro g
    obtain ⟨w,rw⟩ := v.total r
    obtain ⟨b,wb⟩ := u.total w
    have sum := p.right_dist ea (p.unit_left rr) (entry rw wb) g
    exact ⟨product_axis g,w,b,rw,wb,((add _ _ _).mpr sum).2.2.2⟩

#print axioms advance_iff
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction
