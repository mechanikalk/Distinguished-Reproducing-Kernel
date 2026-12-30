import OPAheadUpper

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d g h i j k l m n p q r s t u v x y z : X}

/-- Transfer the norm at zero with prescribed divisor one. The input
    bound, prime cutoff and scale can be chosen independently. Enlarging
    the scale to twice its successor allows every recovered count R. -/
theorem op_ahead_far {R : X} (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e d) (hb : rc_count Q e o b)
    (hm : rc_count Q e o m) (hR : rc_count Q e o R) :
    ∃ x a n p q v z, rc_count Q e o x ∧ CountDvd Q e o d x ∧ Smaller Q e o b x ∧
      am_mul Q e o x x a ∧ IntrinsicSum Q a e n ∧ CountPrime Q e o p ∧
      Smaller Q e o x p ∧ rc_count Q e o q ∧ Smaller Q e o e q ∧ Smaller Q e o m q ∧
      am_mul Q e o p q n ∧ am_mul Q e o R x v ∧ Smaller Q e o v p ∧
      am_mul Q e o R q z ∧ Within Q e o z x ∧ (¬ CountPrime Q e o n) ∧
      ∀ i, CountPrime Q e o i → CountDvd Q e o i n → Smaller Q e o m i := by
  have plus := (an_group w).reversible.toProbeSum.total
  have one := count_one w
  have hd := rc_succ one two
  obtain ⟨j,bm⟩ := plus b m
  obtain ⟨k,je⟩ := plus j e
  have hj := count_add w hb hm bm
  have hk := rc_succ hj je
  have bk := within_trans w (show Within Q e o b j from ⟨m,hm,bm⟩) ⟨e,one,je⟩
  have mk := within_trans w (show Within Q e o m j from ⟨b,hb,an_swap w bm⟩) ⟨e,one,je⟩
  obtain ⟨t,re⟩ := plus R e
  have ht := rc_succ hR re
  obtain ⟨s,hs,dt⟩ := cd_mul w hd ht
  have ns := aq_live w dt (roc_live w one two) (roc_live w hR re)
  have rs := within_trans w (show Within Q e o R t from ⟨e,one,re⟩)
    (show Within Q e o t s from ⟨t,ht,(ri_double w two).mp dt⟩)
  obtain ⟨x,a,n,p,q,u,y,l,hx,dx,kx,_,_,xx,ae,hp,xp,hq,pq,sx,up,sq,yx,
    _,el,kl,no,_,_,_,tests⟩ := op_exact_transfer w two
      (show rc_count Q e o o from rc_null am_refl) (cd_zero w hd am_refl)
      am_zero_left ((an_group w).reversible.toProbeSum.zero (ra_origin w) e).1
      one (cd_self w one) hk hs ns ⟨t,ht,dt⟩
  have ql := am_congr w el am_one_left am_refl am_refl
  have kq : Smaller Q e o k q := by
    obtain ⟨i,hi,ni,ki⟩ := kl
    exact ⟨i,hi,ni,(ag_rows w am_refl am_refl ql).mpr ki⟩
  obtain ⟨v,hv,rx⟩ := cd_mul w hR hx
  obtain ⟨z,_,rq⟩ := cd_mul w hR hq
  have vu := op_within_mul w hx rs (aq_comm w rx (cd_axis w hx)) (aq_comm w sx (cd_axis w hx))
  have zy := op_within_mul w hq rs (aq_comm w rq (cd_axis w hq)) (aq_comm w sq (cd_axis w hq))
  refine ⟨x,a,n,p,q,v,z,hx,dx,op_limit_strict w hb hx bk kx,xx,ae,hp,xp,hq,
    op_limit_strict w one hq ⟨j,hj,an_swap w je⟩ kq,op_limit_strict w hm hq mk kq,
    pq,rx,op_limit_strict w hv hp.1 vu up,rq,within_trans w zy yx,no,?_⟩
  intro i hi hit
  apply (op_bound w hi.1 hm).resolve_left
  intro im
  obtain ⟨g,hg,ig⟩ := (tests i hi.1 (within_trans w im mk)).2.1.mp hit
  exact hi.2.2.1 (factor_one w hi.1 hg ig).1

#print axioms op_ahead_far
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
