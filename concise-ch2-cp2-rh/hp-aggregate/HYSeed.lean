import HYOrbit

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b h x y u v : X}
variable {α : Type} {I : α → Prop} {F : (α → X → Prop) → X → Prop}
variable {R : (α → X) → (α → X) → Prop}
variable {N U V W : (X × (α → X)) × (X × (α → X))}
variable {S : X → Prop} {G : (X → X → Prop) → X → Prop}

/-- Reverse both readings and their common multiplier. -/
theorem hy_reverse_mul (w : rw_marked Q e o f M D P)
    (ab : am_star Q e o a b) (xu : am_star Q e o x u) (yv : am_star Q e o y v)
    (ax : am_mul Q e o a x y) : am_mul Q e o b u v := by
  obtain ⟨_,bu,_⟩ := am_total w (am_star_axis w (am_star_rev w ab)) u
  exact am_move w bu am_refl am_refl
    (am_star_congr w (ac_star_product w ab xu ax bu) yv am_refl)

/-- Use the same component against both observers. The choice of
    representative at this eigenvalue cannot change the second reading. -/
theorem hy_term_scale (w : rw_marked Q e o f M D P) (idx : IndexSum Q o I F)
    (seed : HOSpace Q e o F R N) (ru : HTValid Q e U) (rv : HTValid Q e V)
    (ab : am_star Q e o a b) (tests : HYTests Q e o F R N S a U V)
    (sh : S h) (one : HYTerm Q e o F R N U h x) (two : HYTerm Q e o F R N V h y) :
    am_mul Q e o b x y := by
  obtain ⟨Y,Z,B,ev,part,bu⟩ := one
  have ry := ho_valid ev.1.1.1
  obtain ⟨_,uy⟩ := ht_pair_total w idx ru ry
  obtain ⟨_,vy⟩ := ht_pair_total w idx rv ry
  obtain ⟨_,yu⟩ := ht_pair_total w idx ry ru
  obtain ⟨_,yv⟩ := ht_pair_total w idx ry rv
  obtain ⟨_,bv⟩ := ht_pair_total w idx part.1 rv
  have test := hy_reverse_mul w ab (ht_pair_star w idx uy yu) (ht_pair_star w idx vy yv)
    (tests h sh Y Z ev _ _ uy vy)
  obtain ⟨_,scale⟩ := part.2.1
  have step := packet_commute w (scale U ru _ _ yu bu) test (scale V rv _ _ yv bv)
  exact am_move w step am_refl am_refl (hy_term w idx seed ⟨Y,Z,B,ev,part,bv⟩ two)

/-- Carry a common factor through an enumeration including the empty case. -/
theorem hy_sum_scale (w : rw_marked Q e o f M D P) {L T : X → X → Prop}
    (sum : IndexSum Q o S G) (rb : Aligned Q e b)
    (step : ∀ h, S h → ∀ x y, L h x → T h y → am_mul Q e o b x y)
    (one : G L u) (two : G T v) : am_mul Q e o b u v := by
  refine sum (fun S G => (∀ h, S h → ∀ x y, L h x → T h y → am_mul Q e o b x y) →
    ∀ u v, G L u → G T v → am_mul Q e o b u v) ?_ ?_ step u v one two
  · rintro _ _ _ rfl rfl
    exact am_zero_right w rb
  rintro S G h ih _ all u v ⟨_,_,old,left,add⟩ ⟨_,_,prev,right,join⟩
  have lower := ih (fun g sg => all g (.inl sg)) _ _ old prev
  have next := all h (.inr rfl) _ _ left right
  obtain ⟨_,bu,_⟩ := am_total w rb u
  exact am_move w bu am_refl am_refl ((an_group w).single (ag_distrib w add lower next bu) join)

/-- When the sum is the seed, agreement on all listed modes gives
    the same proportionality on the seed itself. -/
theorem hy_seed (w : rw_marked Q e o f M D P) (idx : IndexSum Q o I F)
    (sum : IndexSum Q o S G) (whole : HYSum Q e o F R N G W)
    (same : HKSame Q e o I W N) (seed : HOSpace Q e o F R N)
    (ru : HOSpace Q e o F R U) (rv : HOSpace Q e o F R V)
    (ra : Aligned Q e a) (tests : HYTests Q e o F R N S a U V) :
    HMRead Q e o F a U V N := by
  intro x y un vn
  obtain ⟨b,rb,ab,ba,_⟩ := am_star_total w ra
  obtain ⟨⟨u,one⟩,first⟩ := whole.2 U (ho_valid ru)
  obtain ⟨⟨v,two⟩,second⟩ := whole.2 V (ho_valid rv)
  have step := hy_sum_scale (L:=HYTerm Q e o F R N U) (T:=HYTerm Q e o F R N V) w sum rb
    (fun _ sh _ _ low high => hy_term_scale w idx seed (ho_valid ru) (ho_valid rv)
      ab tests sh low high) one two
  obtain ⟨_,wu⟩ := ht_pair_total w idx (ho_valid whole.1.1) (ho_valid ru)
  obtain ⟨_,wv⟩ := ht_pair_total w idx (ho_valid whole.1.1) (ho_valid rv)
  obtain ⟨_,nu⟩ := ht_pair_total w idx (ho_valid seed) (ho_valid ru)
  obtain ⟨_,nv⟩ := ht_pair_total w idx (ho_valid seed) (ho_valid rv)
  have left := am_trans (am_rev (first _ u wu one)) (hk_pair_change w idx same wu nu)
  have right := am_trans (am_rev (second _ v wv two)) (hk_pair_change w idx same wv nv)
  exact hy_reverse_mul w ba (ht_pair_star w idx nu un) (ht_pair_star w idx nv vn)
    (am_move w step am_refl left right)

#print axioms hy_reverse_mul
#print axioms hy_term_scale
#print axioms hy_sum_scale
#print axioms hy_seed
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
