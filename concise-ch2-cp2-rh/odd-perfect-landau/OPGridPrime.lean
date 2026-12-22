import OPGridUniform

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

variable {f' : X}

/-- A fixed even step and a fixed even multiplier now work in
    every sufficiently long scan. The prime exceeds the prescribed
    multiple of the last input, including when it occurs earlier. -/
theorem op_grid_prime (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e d) (three : IntrinsicSum Q d e t)
    (four : IntrinsicSum Q t e l)
    (hg : rc_count Q e o g) (ng : ¬ SameRow Q g o) (dg : am_mul Q e o d g f')
    (hr : rc_count Q e o r) (nr : ¬ SameRow Q r o) (dr : CountDvd Q e o d r) :
    ∃ z, rc_count Q e o z ∧ (¬ SameRow Q z o) ∧
    ∀ k, rc_count Q e o k → Within Q e o z k →
      ∃ j x a n p u v, rc_count Q e o j ∧ (¬ SameRow Q j o) ∧ Within Q e o j k ∧
        am_mul Q e o f' j x ∧ am_mul Q e o x x a ∧ IntrinsicSum Q a e n ∧
        CountPrime Q e o p ∧ CountDvd Q e o p n ∧ am_mul Q e o f' k u ∧
        am_mul Q e o r u v ∧ Smaller Q e o v p := by
  have hd := rc_succ (count_one w) two
  have ht := rc_succ hd three
  have hl := rc_succ ht four
  obtain ⟨m,hm,rf⟩ := cd_mul w hr (count_mul w hd hg dg)
  obtain ⟨q,hq,lm⟩ := cd_mul w hl hm
  obtain ⟨s,hs,tr⟩ := cd_mul w ht hq
  obtain ⟨b,hb,ts⟩ := cd_mul w ht hs
  obtain ⟨h,bh⟩ := (an_group w).reversible.toProbeSum.total b e
  obtain ⟨z,hz,nz,all⟩ := op_grid_uniform w two three four (rc_succ hb bh)
  refine ⟨z,hz,nz,?_⟩
  intro k hk low
  have nk : ¬ SameRow Q k o := by
    intro ko
    obtain ⟨i,hi,zi⟩ := low
    exact nz (ro_proper w (roc_nonnegative w hz) (roc_nonnegative w hi)
      ((ag_rows w am_refl am_refl ko).mp zi)).1
  obtain ⟨i,hi,dk⟩ := cd_mul w hd hk
  obtain ⟨B,fact⟩ := op_fact_exists w hi
  obtain ⟨a,u,v,p,ha,ab,hu,cube,du,pv⟩ := all k i B hk low dk fact
  obtain ⟨j,x,A,n,P',U,V,hj,nj,jk,_,fj,xx,ae,hp,pn,fk,ru,vp⟩ :=
    op_grid_peak w two three four hg ng dg hr nr dr rf lm tr ts bh hk nk dk fact ha ab hu cube du pv
  exact ⟨j,x,A,n,P',U,V,hj,nj,jk,fj,xx,ae,hp,pn,fk,ru,vp⟩

#print axioms op_grid_prime
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
