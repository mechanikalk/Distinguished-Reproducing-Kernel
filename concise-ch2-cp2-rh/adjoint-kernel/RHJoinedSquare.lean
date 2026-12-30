import RHJoinedAdjoint

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f s t a b c d h i j k m n p q r u v x y z : X}

variable {S : X → Prop} {K L : X → X → X → Prop} {g l : X}
variable {A B C E F G H I J N R T U V W Y Z : X}

/-- Compute the even reading at any cell from its pairing p.
    Both signs use the same p, including the exceptional reciprocal. -/
theorem joined_even (w : rw_marked Q e o f M D P) (kval : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lval : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (two : IntrinsicSum Q e e t) (three : IntrinsicSum Q t e n) (six : IntrinsicSum Q n n h)
    (read : EvenCell Q e o K L x y c)
    (xy : ap_value Q e o x y p) (pp : am_mul Q e o p p u) :
    ∃ r, am_mul Q e o h u r ∧ IntrinsicSum Q t r c := by
  obtain ⟨_,_,_,kr,ls,inv,add⟩ := read
  obtain ⟨_,entry,shift⟩ := (kval _ _ _).mp kr
  obtain ⟨_,_,ep,ar⟩ := hs_shift_move w shift (ap_unique w entry xy) am_refl
  obtain ⟨_,_,_,entry',neg,other,recip⟩ := (lval _ _ _).mp ls
  have same := ac_recip_unique w (hs_inverse_flip w recip) inv am_refl
  obtain ⟨_,_,ei,bs⟩ := hs_shift_move w other am_refl same
  have pi := (ag_rows w (ap_unique w entry' xy) am_refl am_refl).mp neg
  exact joint_even w ep (ro_back w ei (an_swap w pi)) ⟨_,ar⟩ ⟨_,bs⟩ add pp two three six

/-- On the scalar axis C(x,y) = 2 + 6 ⟨x²,y²⟩. -/
theorem joined_square (w : rw_marked Q e o f M D P) (kval : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lval : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (two : IntrinsicSum Q e e t) (three : IntrinsicSum Q t e n) (six : IntrinsicSum Q n n h)
    (xx : am_mul Q e o x x A) (yy : am_mul Q e o y y B)
    (read : EvenCell Q e o K L x y c) (ab : ap_value Q e o A B u) :
    ∃ r, am_mul Q e o h u r ∧ IntrinsicSum Q t r c := by
  obtain ⟨b,rb,_,by',_⟩ := am_star_total w (ad_axis w yy)
  obtain ⟨v,bb,_⟩ := am_total w rb b
  obtain ⟨p,xb,_⟩ := am_total w (ad_axis w xx) b
  obtain ⟨_,pp,_⟩ := am_total w (am_closed w xb rb) p
  have vv := ac_star_product w by' by' bb yy
  have cmp := hs_pair_product w vv (aq_quad w xb xb xx bb pp)
  exact joined_even w kval lval two three six read (hs_pair_product w by' xb)
    (am_move w pp am_refl am_refl (ap_unique w cmp ab))

/-- The two diagonal values exceed the two crossed values by exactly
    the squared length of the difference. No coordinate choices. -/
theorem joined_length (w : rw_marked Q e o f M D P)
    (xx : ap_value Q e o x x a) (yy : ap_value Q e o y y b)
    (xy : ap_value Q e o x y c) (yx : ap_value Q e o y x g)
    (yd : IntrinsicSum Q y d x) (dd : ap_value Q e o d d q)
    (diag : IntrinsicSum Q a b s) (cross : IntrinsicSum Q g c t) :
    IntrinsicSum Q t q s := by
  have add := (an_group w).reversible.toProbeSum.total
  obtain ⟨u,dy,_⟩ := ap_total w d y
  obtain ⟨_,bu⟩ := add b u
  have bc := (ag_rows w am_refl am_refl (ap_unique w (ap_add w yy dy yd bu) xy)).mp bu
  obtain ⟨v,uq⟩ := add u q
  have dx := ah_add_right w dy dd yd uq
  obtain ⟨_,gv⟩ := add g v
  have ga := (ag_rows w am_refl am_refl (ap_unique w (ap_add w yx dx yd gv) xx)).mp gv
  obtain ⟨_,gb⟩ := add g b
  have ut := defect_assoc w gb bc cross
  have vs := an_swap w (az_rotate w (an_swap w ga) gb diag)
  exact defect_assoc w ut uq vs

#print axioms joined_even
#print axioms joined_square
#print axioms joined_length
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
