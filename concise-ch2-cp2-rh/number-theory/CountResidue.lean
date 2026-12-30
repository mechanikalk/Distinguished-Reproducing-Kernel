import RHGCD
import RHRound
import RHDescent

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d i j k l m n p q r s t u v x y z : X}

/-- The division graph x = d q + r, with the strict bound witnessed by
    a nonzero count completing r to d. -/
def CountDivision (Q : X → X → Prop) (e o d x q r : X) : Prop :=
  rc_count Q e o q ∧ rc_count Q e o r ∧ Smaller Q e o r d ∧
    ∃ p, am_mul Q e o d q p ∧ IntrinsicSum Q p r x

/-- Congruence shares a remainder, with independent quotient witnesses. -/
def CongruentCount (Q : X → X → Prop) (e o d x y : X) : Prop :=
  ∃ q t r, CountDivision Q e o d x q r ∧ CountDivision Q e o d y t r

theorem residue_exists (w : rw_marked Q e o f M D P) (hx : rc_count Q e o x)
    (hd : rc_count Q e o d) (nd : ¬ SameRow Q d o) :
    ∃ q r, CountDivision Q e o d x q r := by
  obtain ⟨q,p,r,b,hq,dq,pr,hr,hb,rb,nb⟩ := count_remainder w hx hd nd
  exact ⟨q,r,hq,hr,⟨b,hb,nb,rb⟩,p,dq,pr⟩

theorem residue_count (w : rw_marked Q e o f M D P) (hd : rc_count Q e o d)
    (h : CountDivision Q e o d x q r) : rc_count Q e o x := by
  obtain ⟨hq,hr,_,p,dq,pr⟩ := h
  exact count_add w (count_mul w hd hq dq) hr pr

theorem residue_counts (w : rw_marked Q e o f M D P) (hd : rc_count Q e o d)
    (h : CongruentCount Q e o d x y) : rc_count Q e o x ∧ rc_count Q e o y := by
  obtain ⟨_,_,_,hx,hy⟩ := h
  exact ⟨residue_count w hd hx,residue_count w hd hy⟩

/-- If the second quotient is larger by at least one step, the first
    remainder already contains an entire modulus, contradicting its bound. -/
theorem residue_ordered (w : rw_marked Q e o f M D P) (hd : rc_count Q e o d)
    (left : CountDivision Q e o d x q r) (right : CountDivision Q e o d x t s)
    (hk : rc_count Q e o k) (qk : IntrinsicSum Q q k t) :
    SameRow Q q t ∧ SameRow Q r s := by
  obtain ⟨_,_,⟨b,hb,nb,rb⟩,p,dq,pr⟩ := left
  obtain ⟨_,hs,_,n,dt,ns⟩ := right
  have g := an_group w
  rcases rc_cases hk with ko|⟨l,hl,lk⟩
  · have qt := (rc_add_zero w ko).mp qk
    have pn := am_congr w dq dt am_refl qt
    exact ⟨qt,g.cancel ((ag_rows w pn am_refl am_refl).mp pr) ns am_refl⟩
  have plus := g.reversible.toProbeSum.total
  have rd := ad_axis w dq
  obtain ⟨u,dl,_⟩ := am_total w rd l
  obtain ⟨v,dk,_⟩ := am_total w rd k
  have du := ag_distrib w (an_swap w lk) (am_one_right w rd) dl dk
  obtain ⟨a,vs⟩ := plus v s
  have ar := g.cancel (az_rotate w (ag_distrib w qk dq dk dt) vs ns) pr am_refl
  obtain ⟨m,us⟩ := plus u s
  have dm := az_rotate w du us ((ag_rows w am_refl am_refl ar).mp vs)
  obtain ⟨z,mb⟩ := plus m b
  have zo := g.cancel (az_rotate w dm mb rb)
    (g.reversible.toProbeSum.zero (ra_origin w) d).2 am_refl
  have hm := count_add w (count_mul w hd hl dl) hs us
  exact (nb (ro_proper w (roc_nonnegative w hm) (roc_nonnegative w hb)
    ((ag_rows w am_refl am_refl zo).mp mb)).2).elim

/-- Both outputs of division are unique as rows, including on carriers
    with more than one name for the same row. -/
theorem residue_unique (w : rw_marked Q e o f M D P) (hd : rc_count Q e o d)
    (left : CountDivision Q e o d x q r) (right : CountDivision Q e o d x t s) :
    SameRow Q q t ∧ SameRow Q r s := by
  rcases rc_distance w left.1 right.1 with ⟨k,hk,qk|tk⟩
  · exact residue_ordered w hd left right hk qk
  obtain ⟨tq,sr⟩ := residue_ordered w hd right left hk tk
  exact ⟨am_rev tq,am_rev sr⟩

theorem residue_move (w : rw_marked Q e o f M D P)
    (h : CountDivision Q e o d x q r) (rs : SameRow Q r s) :
    CountDivision Q e o d x q s := by
  obtain ⟨hq,hr,⟨b,hb,nb,rb⟩,p,dq,pr⟩ := h
  exact ⟨hq,count_move w hr rs,⟨b,hb,nb,(ag_rows w rs am_refl am_refl).mp rb⟩,
    p,dq,(ag_rows w am_refl rs am_refl).mp pr⟩

theorem residue_refl (w : rw_marked Q e o f M D P) (hx : rc_count Q e o x)
    (hd : rc_count Q e o d) (nd : ¬ SameRow Q d o) : CongruentCount Q e o d x x := by
  obtain ⟨q,r,h⟩ := residue_exists w hx hd nd
  exact ⟨q,q,r,h,h⟩

theorem residue_symm (h : CongruentCount Q e o d x y) : CongruentCount Q e o d y x := by
  obtain ⟨q,t,r,a,b⟩ := h
  exact ⟨t,q,r,b,a⟩

theorem residue_trans (w : rw_marked Q e o f M D P) (hd : rc_count Q e o d)
    (xy : CongruentCount Q e o d x y) (yz : CongruentCount Q e o d y z) :
    CongruentCount Q e o d x z := by
  obtain ⟨q,t,r,hx,hy⟩ := xy
  obtain ⟨u,v,s,hy',hz⟩ := yz
  exact ⟨q,v,s,residue_move w hx (residue_unique w hd hy hy').2,hz⟩

/-- Adding d k shifts the quotient by k and keeps the same remainder. -/
theorem residue_add_multiple (w : rw_marked Q e o f M D P) (hx : rc_count Q e o x)
    (hd : rc_count Q e o d) (nd : ¬ SameRow Q d o) (hk : rc_count Q e o k)
    (dk : am_mul Q e o d k p) (xp : IntrinsicSum Q x p y) :
    CongruentCount Q e o d x y := by
  obtain ⟨q,r,h⟩ := residue_exists w hx hd nd
  obtain ⟨u,dq,ur⟩ := h.2.2.2
  obtain ⟨t,qk⟩ := (an_group w).reversible.toProbeSum.total q k
  obtain ⟨v,dt,_⟩ := am_total w (ad_axis w dk) t
  have rv := az_rotate w (an_swap w ur) (ag_distrib w qk dq dk dt) xp
  exact ⟨q,t,r,h,count_add w h.1 hk qk,h.2.1,h.2.2.1,v,dt,an_swap w rv⟩

theorem residue_add_right (w : rw_marked Q e o f M D P) (hd : rc_count Q e o d)
    (nd : ¬ SameRow Q d o) (xy : CongruentCount Q e o d x y)
    (hz : rc_count Q e o z) (xz : IntrinsicSum Q x z a) (yz : IntrinsicSum Q y z b) :
    CongruentCount Q e o d a b := by
  obtain ⟨q,t,r,⟨hq,hr,_,p,dq,pr⟩,ht,_,_,n,dt,nr⟩ := xy
  obtain ⟨v,rz⟩ := (an_group w).reversible.toProbeSum.total r z
  have hv := count_add w hr hz rz
  have va := residue_add_multiple w hv hd nd hq dq (an_swap w (az_rotate w pr rz xz))
  have vb := residue_add_multiple w hv hd nd ht dt (an_swap w (az_rotate w nr rz yz))
  exact residue_trans w hd (residue_symm va) vb

theorem residue_add (w : rw_marked Q e o f M D P) (hd : rc_count Q e o d)
    (nd : ¬ SameRow Q d o) (xy : CongruentCount Q e o d x y)
    (uv : CongruentCount Q e o d u v) (xu : IntrinsicSum Q x u a) (yv : IntrinsicSum Q y v b) :
    CongruentCount Q e o d a b := by
  obtain ⟨z,yu⟩ := (an_group w).reversible.toProbeSum.total y u
  exact residue_trans w hd (residue_add_right w hd nd xy (residue_counts w hd uv).1 xu yu)
    (residue_add_right w hd nd uv (residue_counts w hd xy).2 (an_swap w yu) (an_swap w yv))

theorem residue_mul_right (w : rw_marked Q e o f M D P) (hd : rc_count Q e o d)
    (nd : ¬ SameRow Q d o) (xy : CongruentCount Q e o d x y)
    (hz : rc_count Q e o z) (xz : am_mul Q e o x z a) (yz : am_mul Q e o y z b) :
    CongruentCount Q e o d a b := by
  obtain ⟨q,t,r,⟨hq,hr,_,p,dq,pr⟩,ht,_,_,n,dt,nr⟩ := xy
  obtain ⟨v,rz,_⟩ := am_total w (am_star_axis w (rc_self w hr)) z
  have hv := count_mul w hr hz rz
  obtain ⟨i,qz,_⟩ := am_total w (am_star_axis w (rc_self w hq)) z
  obtain ⟨j,tz,_⟩ := am_total w (am_star_axis w (rc_self w ht)) z
  obtain ⟨k,di,_⟩ := am_total w (ad_axis w dq) i
  obtain ⟨l,dj,_⟩ := am_total w (ad_axis w dt) j
  have kv := ad_right w (an_group w) pr (am_compose w dq qz di) rz xz
  have lv := ad_right w (an_group w) nr (am_compose w dt tz dj) rz yz
  exact residue_trans w hd
    (residue_symm (residue_add_multiple w hv hd nd (count_mul w hq hz qz) di (an_swap w kv)))
    (residue_add_multiple w hv hd nd (count_mul w ht hz tz) dj (an_swap w lv))

theorem residue_mul (w : rw_marked Q e o f M D P) (hd : rc_count Q e o d)
    (nd : ¬ SameRow Q d o) (xy : CongruentCount Q e o d x y)
    (uv : CongruentCount Q e o d u v) (xu : am_mul Q e o x u a) (yv : am_mul Q e o y v b) :
    CongruentCount Q e o d a b := by
  obtain ⟨cu,cv⟩ := residue_counts w hd uv
  obtain ⟨z,yu,_⟩ := am_total w (ad_axis w yv) u
  exact residue_trans w hd (residue_mul_right w hd nd xy cu xu yu)
    (residue_mul_right w hd nd uv (residue_counts w hd xy).2
      (aq_comm w yu (am_star_axis w (rc_self w cu)))
      (aq_comm w yv (am_star_axis w (rc_self w cv))))

#print axioms CountDivision
#print axioms CongruentCount
#print axioms residue_exists
#print axioms residue_count
#print axioms residue_counts
#print axioms residue_ordered
#print axioms residue_unique
#print axioms residue_move
#print axioms residue_refl
#print axioms residue_symm
#print axioms residue_trans
#print axioms residue_add_multiple
#print axioms residue_add_right
#print axioms residue_add
#print axioms residue_mul_right
#print axioms residue_mul
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
