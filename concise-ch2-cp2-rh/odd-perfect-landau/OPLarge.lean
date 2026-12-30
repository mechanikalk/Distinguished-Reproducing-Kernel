import OPMirror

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

/-- If a prime factor is beyond the input, its complement lies within
    the input. The prime occurs only once and no other such prime occurs. -/
theorem op_large (w : rw_marked Q e o f M D P)
    (hx : rc_count Q e o x) (nx : ¬ SameRow Q x o)
    (xx : am_mul Q e o x x a) (ae : IntrinsicSum Q a e b)
    (hp : CountPrime Q e o p) (xp : Smaller Q e o x p)
    (hq : rc_count Q e o q) (pq : am_mul Q e o p q b) :
    Within Q e o q x ∧ (¬ CountDvd Q e o p q) ∧
    (∀ r, CountPrime Q e o r → Smaller Q e o x r → CountDvd Q e o r b → SameRow Q r p) ∧
    (CountPrime Q e o b ↔ SameRow Q q e) := by
  have ha := count_mul w hx hx xx
  have nb := roc_live w ha ae
  have nq : ¬ SameRow Q q o := fun qo => nb ((am_zero w pq).mpr (.inr qo))
  have qx := (op_small w hx nx xx ae hp.1 hq pq).resolve_left (read_no_back w xp)
  have miss : ∀ r, rc_count Q e o r → Smaller Q e o x r → ¬ CountDvd Q e o r q :=
    fun _ hr xr rq => read_no_back w xr (within_trans w (divisor_within w hr nq rq) qx)
  refine ⟨qx,miss p hp.1 xp,?_,?_,?_⟩
  · intro r hr xr rb
    obtain ⟨k,hk,rk⟩ := (count_euclid w hr hp.1 hq pq rb).resolve_right (miss r hr.1 xr)
    have ke := (hp.2.2.2 r k hr.1 hk rk).resolve_left hr.2.2.1
    exact am_rev (am_congr w rk (am_one_right w (cd_axis w hr.1)) am_refl ke)
  · intro prime
    exact (prime.2.2.2 p q hp.1 hq pq).resolve_left hp.2.2.1
  intro qe
  have bp := am_congr w pq (am_one_right w (cd_axis w hp.1)) am_refl qe
  exact ⟨rc_succ ha ae,nb,fun be => hp.2.2.1 (am_trans (am_rev bp) be),
    fun r v hr hv rv => hp.2.2.2 r v hr hv (am_move w rv am_refl am_refl bp)⟩

/-- First choose a prime above the bound on all small input norms.
    Reduce its root and choose the even orientation. The chosen input
    must still exceed the original bound. -/
theorem op_far (w : rw_marked Q e o f M D P) (two : IntrinsicSum Q e e d)
    (hm : rc_count Q e o m) :
    ∃ x a b p q, rc_count Q e o x ∧ Smaller Q e o m x ∧ CountDvd Q e o d x ∧
      am_mul Q e o x x a ∧ IntrinsicSum Q a e b ∧
      CountPrime Q e o p ∧ Smaller Q e o x p ∧ rc_count Q e o q ∧ am_mul Q e o p q b ∧
      Within Q e o q x ∧ (¬ CountDvd Q e o p q) ∧
      (∀ r, CountPrime Q e o r → Smaller Q e o x r → CountDvd Q e o r b → SameRow Q r p) ∧
      (CountPrime Q e o b ↔ SameRow Q q e) := by
  obtain ⟨t,ht,mm⟩ := cd_mul w hm hm
  have plus := (an_group w).reversible.toProbeSum.total
  obtain ⟨j,te⟩ := plus t e
  obtain ⟨l,je⟩ := plus j e
  have td := az_rotate w te two je
  obtain ⟨y,g,h,hy,_,yy,ge,⟨p,hp,ph⟩,avoid⟩ := op_avoid w (rc_succ (rc_succ ht te) je)
  have outside : ¬ Within Q e o p l := fun pl => avoid p hp pl ph
  have odd : ¬ CountDvd Q e o d p := by
    rintro ⟨v,hv,dv⟩
    have pd := count_prime_even w hp two hv (ad_right w (an_group w) two am_one_left am_one_left dv)
    exact outside ⟨t,ht,(ag_rows w (am_rev pd) am_refl am_refl).mp (an_swap w td)⟩
  obtain ⟨x,a,b,hx,nx,dx,xp,xx,ae,q,hq,pq⟩ := op_even_root w two hp odd ⟨y,g,h,hy,yy,ge,ph⟩
  have mx : Smaller Q e o m x := by
    apply (op_bound w hx hm).resolve_left
    intro xm
    obtain ⟨v,_,mv⟩ := cd_mul w hm hx
    have self : Within Q e o t t := ⟨o,rc_null am_refl,(rc_add_zero w am_refl).mpr am_refl⟩
    have at' := op_target_bound w hx xm xx mv
      (op_target_bound w hm xm (aq_comm w mv (cd_axis w hx)) mm self)
    have bj := (op_shift w (an_swap w ae) (an_swap w te)).mpr at'
    have pb := divisor_within w hp.1 (roc_live w (count_mul w hx hx xx) ae)
      (show CountDvd Q e o p b from ⟨q,hq,pq⟩)
    exact outside (within_trans w pb (within_trans w bj ⟨e,count_one w,je⟩))
  exact ⟨x,a,b,p,q,hx,mx,dx,xx,ae,hp,xp,hq,pq,op_large w hx nx xx ae hp xp hq pq⟩

#print axioms op_large
#print axioms op_far
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
