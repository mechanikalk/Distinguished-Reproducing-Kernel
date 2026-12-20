import OPFirstGCD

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

/-- The first common prime exhausts the earlier norm precisely
    when that entire norm divides the target. -/
theorem op_first_full (w : rw_marked Q e o f M D P)
    (hp : CountPrime Q e o p) (gcd : CountGCD Q e o b r p)
    (hq : rc_count Q e o q) (pq : am_mul Q e o p q r) :
    CountDvd Q e o r b ↔ SameRow Q q e := by
  have hr := count_mul w hp.1 hq pq
  constructor
  · intro rb
    have rp := count_greatest w gcd hr rb (cd_self w hr)
    have pr := cd_antisymm w gcd.2.2.1 rp
    exact (am_cancel w hp.2.1 pq (am_one_right w (cd_axis w hp.1))).mpr (am_rev pr)
  intro qe
  have rp := am_congr w pq (am_one_right w (cd_axis w hp.1)) am_refl qe
  exact cd_move w gcd.2.1 (am_rev rp) am_refl

/-- A composite target beyond any cutoff has its first shared prime
    strictly between the cutoff and its own input, measured by the
    earlier coordinate. Every prime of the target occurs earlier. -/
theorem op_first_far (w : rw_marked Q e o f M D P) (two : IntrinsicSum Q e e d)
    (hm : rc_count Q e o m) :
    ∃ x a b y c r p q, rc_count Q e o x ∧ CountDvd Q e o d x ∧
      am_mul Q e o x x a ∧ IntrinsicSum Q a e b ∧ (¬ CountPrime Q e o b) ∧
      (∀ l, CountPrime Q e o l → CountDvd Q e o l b → Within Q e o l x) ∧
      rc_count Q e o y ∧ CountDvd Q e o d y ∧ Smaller Q e o m y ∧ Smaller Q e o y x ∧
      am_mul Q e o y y c ∧ IntrinsicSum Q c e r ∧
      (∀ t u v, rc_count Q e o t → CountDvd Q e o d t → Smaller Q e o t y →
        am_mul Q e o t t u → IntrinsicSum Q u e v → CountCoprime Q e o b v) ∧
      CountPrime Q e o p ∧ Smaller Q e o y p ∧ CountGCD Q e o b r p ∧
      rc_count Q e o q ∧ am_mul Q e o p q r ∧ Within Q e o q y ∧ CountCoprime Q e o b q ∧
      (CountDvd Q e o r b ↔ SameRow Q q e) ∧ (CountPrime Q e o r ↔ SameRow Q q e) := by
  obtain ⟨h,hh,mm⟩ := cd_mul w hm hm
  obtain ⟨j,he⟩ := (an_group w).reversible.toProbeSum.total h e
  obtain ⟨x,a,b,hx,_,dx,xx,ae,comp,⟨l,hl,lb⟩,all⟩ := op_avoid_all w two (rc_succ hh he)
  have hb := rc_succ (count_mul w hx hx xx) ae
  obtain ⟨y,c,r,p,hy,dy,_,yy,ce,hp,pb,pr,first⟩ := op_first w two hb hx dx xx ae hl lb lb
  obtain ⟨ny,yp,gcd,cop⟩ := op_first_gcd w two hb hy dy yy ce hp pb pr first
  have yx := (op_bound w hx hy).resolve_left
    (fun xy => read_no_back w yp (within_trans w (all p hp pb).2 xy))
  have my : Smaller Q e o m y := by
    apply (op_bound w hy hm).resolve_left
    intro ym
    obtain ⟨v,_,mv⟩ := cd_mul w hm hy
    have self : Within Q e o h h := ⟨o,rc_null am_refl,(rc_add_zero w am_refl).mpr am_refl⟩
    have ch := op_target_bound w hy ym yy mv
      (op_target_bound w hm ym (aq_comm w mv (cd_axis w hy)) mm self)
    have rj := (op_shift w (an_swap w ce) (an_swap w he)).mpr ch
    have within := divisor_within w hp.1 (roc_live w (count_mul w hy hy yy) ce) pr
    exact read_no_back w (all p hp pb).1 (within_trans w within rj)
  obtain ⟨q,hq,pq⟩ := pr
  obtain ⟨qy,_,_,iff'⟩ := op_large w hy ny yy ce hp yp hq pq
  exact ⟨x,a,b,y,c,r,p,q,hx,dx,xx,ae,comp,fun t ht tb => (all t ht tb).2,hy,dy,my,yx,
    yy,ce,first,hp,yp,gcd,hq,pq,qy,cop q hq pq,op_first_full w hp gcd hq pq,iff'⟩

#print axioms op_first_full
#print axioms op_first_far
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
