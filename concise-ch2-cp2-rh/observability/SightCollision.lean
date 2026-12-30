import RHSixList
import RHNodes

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop} {e o f : X}
variable {K L : X → X → X → Prop}

/-- The two sixth roots u,v are adjoints with u+v=1. Their differences
    a=u-v and b=v-u are distinct adjoints. The shifts 1+a and 1+b
    double the original roots, so both cubes equal the negative of 2³. -/
theorem sight_opposite_shifts (w : rw_marked Q e o f M D P) :
    ∃ a b t h k, am_star Q e o a b ∧ IntrinsicSum Q a b o ∧ ¬ SameRow Q a b ∧
      IntrinsicSum Q e e t ∧ hs_cube Q e o t h ∧ IntrinsicSum Q h k o ∧
      ac_shift Q e o a k ∧ ac_shift Q e o b k := by
  have g := an_group w
  obtain ⟨u,v,p⟩ := sixth_pair w
  obtain ⟨r,neg⟩ := g.reversible.onto e o
  have cu := sixth_cube w p neg
  have cv := sixth_cube w (sixth_reverse w p) neg
  have nu : ¬ SameRow Q u o := fun z => am_one_live w ((am_zero w p.2.2).mpr (.inl z))
  obtain ⟨_,us,prod⟩ := sixth_norm w (z := u) ⟨r,cu,sign_unit w neg⟩
  have sv := am_star_move w us am_refl ((am_cancel w nu prod p.2.2).mpr am_refl)
  obtain ⟨a,va⟩ := g.reversible.onto v u
  obtain ⟨b,ab⟩ := g.reversible.onto a o
  have ub := ro_back w va ab
  have ra := az_diff_axis w p.1 (ad_axis w p.2.2) va
  obtain ⟨c,_,ac,_⟩ := am_star_total w ra
  obtain ⟨_,uc⟩ := g.reversible.toProbeSum.total u c
  have star := am_star_move w ac am_refl
    (g.cancel uc ub (am_star_congr w (ap_star_add w (am_star_rev w sv) ac va uc) sv am_refl))
  obtain ⟨U,uu⟩ := g.reversible.toProbeSum.total u u
  obtain ⟨V,vv⟩ := g.reversible.toProbeSum.total v v
  have ea := defect_assoc w p.2.1 va uu
  have eb := defect_assoc w (an_swap w p.2.1) ub vv
  have ne : ¬ SameRow Q a b := by
    intro eq
    have vu := ri_half_unique w vv uu (g.single eb ((ag_rows w am_refl eq am_refl).mp ea))
    have bad := an_order_two w (am_move w p.2.2 am_refl vu am_refl)
    have live := sixth_not_unit w p
    exact live.1 (am_rev (bad.resolve_right live.2))
  obtain ⟨t,rt,two,_⟩ := ah_sum w am_unit am_unit
  obtain ⟨h,ch,rh⟩ := denominator_cube w rt
  obtain ⟨k,hk⟩ := g.reversible.onto h o
  have hr := aq_comm w (sign_mul w neg hk) rh
  obtain ⟨i,ui,ik⟩ := hs_cube_product w ch cu ((ri_double w two).mpr uu) hr
  obtain ⟨j,vj,jk⟩ := hs_cube_product w ch cv ((ri_double w two).mpr vv) hr
  exact ⟨a,b,t,h,k,star,ab,ne,two,ch,hk,⟨U,i,ea,ui,ik⟩,V,j,eb,vj,jk⟩

/-- Realize the distinct pairings at (d,d*) and (d*,d) on the same
    selected tables. Both readings agree in the two orders. The second
    reading is a genuine inverse and the two pairings multiply to three. -/
theorem sight_collision (w : rw_marked Q e o f M D P)
    (kval : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lval : ∀ x y z, L x y z ↔ ac_partner Q e o x y z) :
    ∃ d y a b k l, am_star Q e o d y ∧ ap_value Q e o d y a ∧ ap_value Q e o y d b ∧
      ¬ SameRow Q a b ∧ K d y k ∧ L d y l ∧ K y d k ∧ L y d l ∧
      am_star Q e o a b ∧ am_mul Q e o d d a ∧ IntrinsicSum Q a b o ∧
      ac_recip Q e o k l ∧ am_mul Q e o k l e ∧
      ∃ t n h, IntrinsicSum Q e e t ∧ IntrinsicSum Q t e n ∧
        am_mul Q e o a b n ∧ hs_cube Q e o t h ∧ IntrinsicSum Q h k o := by
  obtain ⟨a,b,t,h,k,star,ab,ne,two,ch,hk,sa,sb⟩ := sight_opposite_shifts w
  obtain ⟨d,rd,dd⟩ := rr_root w (am_star_axis w star)
  obtain ⟨y,_,dy,_⟩ := am_star_total w rd
  have xy := hs_pair_product w dy dd
  have yx := ap_swap w xy star
  have nk : ¬ SameRow Q k o := fun z =>
    ri_two_live w two ((hs_cube_zero w ch).mp ((rc_add_zero w z).mp hk))
  obtain ⟨_,hh,ht⟩ := ch
  have rh := am_closed w ht (am_closed w hh (ad_axis w hh))
  obtain ⟨l,_,_,_,kl,_⟩ := am_inverse w (az_diff_axis w rh (am_null w) hk) nk
  have kx := (kval d y k).mpr ⟨a,xy,sa⟩
  have lx := (lval d y l).mpr ⟨a,b,k,xy,ab,sb,.inr kl⟩
  have ky := (kval y d k).mpr ⟨b,yx,sb⟩
  have ly := (lval y d l).mpr ⟨b,a,k,yx,an_swap w ab,sa,.inr kl⟩
  have hit : hs_match K L d y y d := ⟨⟨k,kx,ky⟩,l,lx,ly⟩
  obtain ⟨n,three⟩ := (an_group w).reversible.toProbeSum.total t e
  have cases' := hs_match_ambiguity w two three xy yx (hs_match_tables kval lval hit)
  exact ⟨d,y,a,b,k,l,dy,xy,yx,ne,kx,lx,ky,ly,star,dd,ab,.inr kl,kl,
    t,n,h,two,three,(cases'.resolve_left ne).2,⟨_,hh,ht⟩,hk⟩

#print axioms sight_opposite_shifts
#print axioms sight_collision
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
