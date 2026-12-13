import NativeRechartDual

/-! At an incident probe the pairing contribution of a deflection cancels the original offset. -/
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

theorem scale_pairing_left (p : Spine Q e f o) (h : ProjectiveScale Q e a x u)
    (g : Projective.pairing Q e x y b) (m : Times Q e f a b c) :
    Projective.pairing Q e u y c := by
  rcases (point_scale p _ _ _).mpr h with ⟨rfl,rfl⟩|⟨_,l,lo,la,lx⟩
  · exact p.incidence.rays.single (p.times_zero_left g.1) m ▸ origin_pair p y
  exact pair_left p l lo la lx g m

theorem relay_residual (p : Spine Q e f o) (a : Anchor Q e) (r : Relay Q e x y w z)
    (g : Projective.form Q e true x y k) (q : Q x t) (s : IntrinsicSum Q y v t)
    (b₀ : Projective.pairing Q e w v b) (m : Times Q e f k b c) :
    Projective.pairing Q e z t c := by
  obtain ⟨_,_,d,j,sc⟩ := r
  obtain ⟨_,_,_,only⟩ := form_value p true x y
  obtain rfl := (only _ (follow_form p j)).trans (only _ g).symm
  obtain ⟨_,_,wy,px,plus⟩ := (deflect_iff p).mp d
  obtain ⟨_,rt,xt,_⟩ := pair_value p x t
  obtain ⟨_,ho,neg⟩ := (anchor_edge p.incidence p.moves a rt).mp ((pair_hit p xt).mp q)
  obtain rfl := p.pin ho
  have moves := Seed.moves p.incidence p.moves
  obtain ⟨_,mul⟩ := p.product wy.1 rt
  have lneg := p.left_dist neg (p.unit_right wy.1) mul (p.times_zero_right wy.1)
  obtain ⟨_,sum⟩ := moves.sum_exists p.origin wy.1 b₀.1
  have wt := add_second p s wy b₀ sum
  have lt := scale_pairing_left p px xt mul
  have rest := undo_sum p (moves.commute p.origin sum) lneg
  exact scale_pairing_left p sc (add_first p plus wt lt rest) m

theorem relay_origin (p : Spine Q e f o) (r : Relay Q e o y w z) : SameRow Q w z := by
  obtain ⟨_,_,d,j,sc⟩ := r
  obtain ⟨_,_,_,only⟩ := form_value p true o y
  obtain rfl := (only _ (follow_form p j)).trans (only _ (p.origin_form y)).symm
  obtain ⟨_,_,_,px,plus⟩ := (deflect_iff p).mp d
  obtain rfl := padded_scale p px
  intro t
  obtain ⟨_,rb,wt,_⟩ := pair_value p w t
  have uw := add_first p plus wt (origin_pair p t)
      ((Seed.moves p.incidence p.moves).plus_zero rb p.origin)
  exact (pair_hit p wt).trans (pair_hit p (scale_pairing_left p sc uw (p.unit_left rb))).symm

#print axioms scale_pairing_left
#print axioms relay_residual
#print axioms relay_origin
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
