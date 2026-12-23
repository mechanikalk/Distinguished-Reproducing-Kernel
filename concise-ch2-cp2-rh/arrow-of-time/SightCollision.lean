import ArrowGeometry

/-! The exceptional pair and its common outputs. Proofs from 9fc26aff1. -/

set_option autoImplicit false
set_option genInjectivity false
set_option maxHeartbeats 12000000
set_option maxRecDepth 14000

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

-- RHSixPowers.lean
section
variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d i j k l m n p q r s t u v x y z : X}
variable {K L : X → X → X → Prop} {g h : X}
variable {sign : Bool} {A B C E F G U V W Z : X × X}
variable {R S : (X × X) → (X × X) → Prop} {T : X → X → Prop}

theorem sixth_not_unit (w : rw_marked Q e o f M D P) (pair : SixthPair Q e o u v) :
    ¬ SameRow Q u e ∧ ¬ IntrinsicSum Q e u o := by
  have g := an_group w
  have zero := g.reversible.toProbeSum.zero (ra_origin w)
  have ru := ad_axis w pair.2.2
  constructor
  · intro ue
    have vo := g.cancel pair.2.1 (zero u).2 (am_rev ue)
    exact am_one_live w ((am_zero w pair.2.2).mpr (.inr vo))
  intro eu
  have vu := (am_cancel w (fun hu => am_one_live w ((am_zero w pair.2.2).mpr (.inl hu)))
    pair.2.2 (sign_unit w eu)).mpr am_refl
  have eq := (ag_rows w am_refl vu am_refl).mp pair.2.1
  obtain ⟨d,ee⟩ := g.reversible.toProbeSum.total e e
  have dd := raq_neg_add w eu eu ee eq
  exact roc_live w (rc_succ (count_one w) ee) dd am_refl

end

-- observability/SightCollision.lean
section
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

end

-- observability/SightCubic.lean
section
variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a n k h x y d u v c b j l : X}
variable {K L : X → X → X → Prop}

/-- k is the compact label and h the denominator of the partner.
    The centered values satisfy h+d=y and y+d=k. The product x of
    the shifted inputs gives x³=kh, and y²=x³+b with b=d². -/
def SightBalance (Q : X → X → Prop) (e o a n k h : X) : Prop :=
  ∃ u v x y d c b j, IntrinsicSum Q e a u ∧ IntrinsicSum Q e n v ∧
    hs_cube Q e o u k ∧ hs_cube Q e o v h ∧ am_mul Q e o u v x ∧
    (∀ r, am_mul Q e o a n r → IntrinsicSum Q e r x) ∧
    IntrinsicSum Q h d y ∧ IntrinsicSum Q y d k ∧
    am_mul Q e o k h c ∧ hs_cube Q e o x c ∧
    am_mul Q e o d d b ∧ am_mul Q e o y y j ∧ IntrinsicSum Q c b j ∧
    (SameRow Q b o ↔ SameRow Q k h) ∧ (SameRow Q b o → SameRow Q y k)

/-- Compare the same product ky by expanding y=h+d and k=y+d.
    Cancellation gives kh+d²=y² for every choice of the products. -/
theorem sight_square (w : rw_marked Q e o f M D P) (rk : Aligned Q e k)
    (ry : Aligned Q e y) (hd : IntrinsicSum Q h d y) (yd : IntrinsicSum Q y d k)
    (kh : am_mul Q e o k h c) (dd : am_mul Q e o d d b) (yy : am_mul Q e o y y j) :
    IntrinsicSum Q c b j := by
  obtain ⟨_,kd,_⟩ := am_total w rk d
  obtain ⟨_,ky,_⟩ := am_total w rk y
  obtain ⟨_,dy,_⟩ := am_total w (ad_axis w dd) y
  have left := ag_distrib w hd kh kd ky
  have right := ad_right w (an_group w) yd yy dy ky
  have middle := ad_right w (an_group w) yd (aq_comm w dy ry) dd kd
  exact az_difference w (an_swap w left) (an_swap w right) middle

/-- This comparison uses the arithmetic on the selected axis. It
    supplies the midpoint and the squared difference from the labels. -/
theorem sight_balance (w : rw_marked Q e o f M D P) (neg : IntrinsicSum Q a n o)
    (ak : ac_shift Q e o a k) (nh : ac_shift Q e o n h) :
    SightBalance Q e o a n k h := by
  obtain ⟨u,i,eu,uu,uk⟩ := ak
  obtain ⟨v,p,ev,vv,vh⟩ := nh
  have g := an_group w
  have zero := g.reversible.toProbeSum.zero (ra_origin w)
  have ru := ad_axis w uu
  have rk := am_closed w uk (am_closed w uu ru)
  have rh := am_closed w vh (am_closed w vv (ad_axis w vv))
  obtain ⟨x,uv,_⟩ := am_total w ru v
  obtain ⟨c,kh,_⟩ := am_total w rk h
  have cube := hs_cube_product w ⟨i,uu,uk⟩ ⟨p,vv,vh⟩ uv kh
  have prod : ∀ r, am_mul Q e o a n r → IntrinsicSum Q e r x := by
    intro r an
    obtain ⟨_,un,_⟩ := am_total w ru n
    have nr := ad_right w g eu am_one_left an un
    have rest := ag_distrib w ev (am_one_right w ru) un uv
    exact defect_assoc w (defect_assoc w eu neg (zero e).2) nr rest
  obtain ⟨s,rs,add,_⟩ := ah_sum w rh rk
  obtain ⟨t,rt,two,_⟩ := ah_sum w am_unit am_unit
  obtain ⟨y,yt⟩ := ap_divide w rt rs (ri_two_live w two)
  have ry := ad_axis w yt
  have twice := (ri_double w two).mp (aq_comm w yt rt)
  obtain ⟨d,hd⟩ := g.reversible.onto h y
  have yd := az_difference w twice add hd
  obtain ⟨b,dd,_⟩ := am_total w (az_diff_axis w rh ry hd) d
  obtain ⟨j,yy,_⟩ := am_total w ry y
  have dz : SameRow Q b o → SameRow Q d o := fun bo =>
    ((am_zero w dd).mp bo).elim (fun eq => eq) (fun eq => eq)
  refine ⟨u,v,x,y,d,c,b,j,eu,ev,⟨i,uu,uk⟩,⟨p,vv,vh⟩,uv,prod,hd,yd,kh,cube,dd,yy,
    sight_square w rk ry hd yd kh dd yy,⟨?_,?_⟩,fun bo => (rc_add_zero w (dz bo)).mp yd⟩
  · intro bo
    exact am_rev (am_trans ((rc_add_zero w (dz bo)).mp hd) ((rc_add_zero w (dz bo)).mp yd))
  intro eq
  have hh := (ag_rows w am_refl eq am_refl).mp add
  have hy := ri_half_unique w hh twice am_refl
  exact (am_zero w dd).mpr (.inl (g.cancel hd (zero h).2 (am_rev hy)))

/-- Work before taking the reciprocal so this also covers a zero
    denominator. Keep both labels of the original cell. -/
theorem sight_cubic (w : rw_marked Q e o f M D P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lc : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (xy : ap_value Q e o x y a) (xk : K x y k) (xl : L x y l) :
    ∃ n h, IntrinsicSum Q a n o ∧ ac_recip Q e o h l ∧ SightBalance Q e o a n k h := by
  obtain ⟨_,z,sk⟩ := (kc _ _ _).mp xk
  obtain ⟨_,n,h,r,neg,nh,inv⟩ := (lc _ _ _).mp xl
  have an := (ag_rows w (ap_unique w r xy) am_refl am_refl).mp neg
  exact ⟨n,h,an,inv,sight_balance w an (hs_shift_move w sk (ap_unique w z xy) am_refl) nh⟩

end

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
