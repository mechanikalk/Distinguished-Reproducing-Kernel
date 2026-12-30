import OPShiftPrime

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


/-- Select a positive shift on a prescribed stride with both
    comparisons on the same factorization. -/
theorem op_shift_select {F B : X} (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e d) (ha : rc_count Q e o a) (na : ¬ SameRow Q a o)
    (aa : am_mul Q e o a a s) (ae : IntrinsicSum Q s e b)
    (hg : rc_count Q e o g) (ng : ¬ SameRow Q g o) (dg : am_mul Q e o d g F)
    (bb : am_mul Q e o b b B) (safe : CountDvd Q e o B g ∨ CountCoprime Q e o b F)
    (hr : rc_count Q e o r) (nr : ¬ SameRow Q r o) (dr : CountDvd Q e o d r) :
    ∃ h x u n p q y z, rc_count Q e o h ∧ (¬ SameRow Q h o) ∧
      CountDvd Q e o F h ∧ IntrinsicSum Q a h x ∧ rc_count Q e o x ∧
      am_mul Q e o x x u ∧ IntrinsicSum Q u e n ∧ CountPrime Q e o p ∧
      Smaller Q e o x p ∧ rc_count Q e o q ∧ am_mul Q e o p q n ∧
      am_mul Q e o r x y ∧ Smaller Q e o y p ∧ am_mul Q e o r q z ∧
      Within Q e o z x ∧ (CountPrime Q e o n ↔ SameRow Q q e) := by
  have plus := (an_group w).reversible.toProbeSum.total
  obtain ⟨t,three⟩ := plus d e
  obtain ⟨l,four⟩ := plus t e
  obtain ⟨U,m,k,af,ru,hk,nk,all⟩ :=
    op_shift_prime w two three four ha na aa ae hg ng dg bb safe hr nr dr
  obtain ⟨v,j,h,x,u,n,p,mk,band,fj,ah,xx,ue,hp,⟨q,hq,pq⟩,vp⟩ :=
    all k hk ⟨o,rc_null am_refl,(rc_add_zero w am_refl).mpr am_refl⟩
  have hF := count_mul w (rc_succ (count_one w) two) hg dg
  have nF := aq_live w dg (roc_live w (count_one w) two) ng
  have hh := count_mul w hF band.1 fj
  have hx := count_add w ha hh ah
  have nx : ¬ SameRow Q x o := fun xo => na (ro_proper w (roc_nonnegative w ha)
    (roc_nonnegative w hh) ((ag_rows w am_refl am_refl xo).mp ah)).1
  obtain ⟨W,_,uk⟩ := cd_mul w (count_add w ha hF af) hk
  obtain ⟨y,z,rx,yp,rq,zx,_⟩ := op_log_read w hr (op_reassociate w ru uk mk)
    ⟨o,rc_null am_refl,(rc_add_zero w am_refl).mpr am_refl⟩ hp vp hx nx
    (op_shift_limit w hF ha hk nk af uk band.2.2 fj ah) xx ue hq pq
  have xp := op_limit_strict w hx hp.1 (op_isolate_gap w hr nr hx rx) yp
  exact ⟨h,x,u,n,p,q,y,z,hh,aq_live w fj nF band.2.1,⟨j,band.1,fj⟩,ah,hx,xx,ue,hp,xp,
    hq,pq,rx,yp,rq,zx,(op_large w hx nx xx ue hp xp hq pq).2.2.2⟩

#print axioms op_shift_select
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
