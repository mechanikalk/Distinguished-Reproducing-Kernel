import BGeReturn

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d i j k l m n p q r s t u v x y z : X}
variable {K L : X → X → X → Prop}
variable {F G H I : X → X → Prop} {A B E J N : X} {C H' I' : X → Prop} {h g : X} {R' S' T' : X → X → X → Prop} {a₁ b₁ c₁ d₁ k₁ m₁ n₁ r₁ x₁ y₁ z₁ : X}
variable {R S T U V W Y Z : X → X → Prop}

/-- The projective count can cover the prime at scale s only if
    enough cells remain after the l marked hits are removed. -/
theorem bgb_far (w : rw_marked Q e o f M D P)
    (hm : rc_count Q e o m) (hl : rc_count Q e o l)
    (hd : rc_count Q e o d) (hs : rc_count Q e o s)
    (dN : IntrinsicSum Q d l N) (sN : am_mul Q e o s N x) (px : Within Q e o p x)
    (lL : Within Q e o l a) (ml : IntrinsicSum Q m a t) (sq : am_mul Q e o s t q) (qp : Smaller Q e o q p) :
    Within Q e o m d := by
  obtain ⟨u,mu⟩ := (an_group w).reversible.toProbeSum.total m l
  refine be_skip w mu dN
    ((bds_bound w (.inl (count_add w hm hl mu)) (count_add w hd hl dN)).resolve_left ?_)
  rintro ⟨b,hb,_,Nb⟩
  have Nt := within_trans w ⟨b,hb,Nb⟩ (bds_harmonic_add w (bo_inside w) lL mu ml)
  exact read_no_back w qp (within_trans w px (be_mono w hs Nt sN sq))

/-- Decreasing the count multiplier preserves the same signed box
    for a whole reading, including when either multiplier is zero. -/
theorem bgb_shrink (w : rw_marked Q e o f M D P)
    (hm : rc_count Q e o m) (hn : rc_count Q e o n) (hx : Whole Q e o x)
    (xx : am_mul Q e o m x a) (yy : am_mul Q e o n x b)
    (mn : Within Q e o m n) (box : Box Q e o b r) : Box Q e o a r := by
  rcases hx with hx|⟨u,hu,ux⟩
  · have ab := bmo_mul w hm hx mn (bo_inside w) xx yy
    exact ⟨a,count_mul w hm hx xx,within_trans w ab (bk_upper w box),.inl am_refl⟩
  obtain ⟨v,hv,mu⟩ := cd_mul w hm hu
  obtain ⟨z,_,nu⟩ := cd_mul w hn hu
  have va := ag_distrib w ux mu xx (am_zero_right w (cd_axis w hm))
  have zb := ag_distrib w ux nu yy (am_zero_right w (cd_axis w hn))
  have vz := bmo_mul w hm hu mn (bo_inside w) mu nu
  exact ⟨v,hv,within_trans w vz (bk_upper w (be_neg w (an_swap w zb) box)),.inr va⟩

#print axioms bgb_far
#print axioms bgb_shrink
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
