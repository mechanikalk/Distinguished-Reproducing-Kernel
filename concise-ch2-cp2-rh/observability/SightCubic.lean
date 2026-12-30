import SightCollision

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin)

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

#print axioms SightBalance
#print axioms sight_square
#print axioms sight_balance
#print axioms sight_cubic
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
