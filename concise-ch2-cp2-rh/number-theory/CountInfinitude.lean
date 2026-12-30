import CountPrimes

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f n : X}

/-- Starting at the unit, multiply by each successive count. Every nonzero
    count up to the current bound divides the resulting nonzero count. -/
theorem count_common_multiple (w : rw_marked Q e o f M D P) (hn : rc_count Q e o n) :
    ∃ m, rc_count Q e o m ∧ (¬ SameRow Q m o) ∧
      ∀ d, rc_count Q e o d → (¬ SameRow Q d o) → Within Q e o d n → CountDvd Q e o d m := by
  refine rc_induct hn (fun a => ∃ m, rc_count Q e o m ∧ (¬ SameRow Q m o) ∧
    ∀ d, rc_count Q e o d → (¬ SameRow Q d o) → Within Q e o d a → CountDvd Q e o d m) ?_ ?_
  · intro a ao
    refine ⟨e,count_one w,am_one_live w,?_⟩
    rintro d hd nd ⟨v,hv,dv⟩
    have sum := (ag_rows w am_refl am_refl ao).mp dv
    exact (nd (ro_proper w (roc_nonnegative w hd) (roc_nonnegative w hv) sum).1).elim
  rintro a b ha ⟨m,hm,nm,prev⟩ ab
  have hb := rc_succ ha ab
  obtain ⟨t,ht,bm⟩ := cd_mul w hb hm
  refine ⟨t,ht,fun eq => ((am_zero w bm).mp eq).elim (roc_live w ha ab) nm,?_⟩
  rintro d hd nd ⟨v,hv,dv⟩
  rcases rc_cases hv with vo|⟨c,hc,cv⟩
  · have db := (rc_add_zero w vo).mp dv
    exact ⟨m,hm,am_move w bm (am_rev db) am_refl am_refl⟩
  obtain ⟨y,dc⟩ := (an_group w).reversible.toProbeSum.total d c
  have ya := rc_injective w ((rc_add_step w cv dc).mp dv) ab am_refl
  have bound : Within Q e o d a := ⟨c,hc,(ag_rows w am_refl am_refl ya).mp dc⟩
  exact cd_trans w (prev d hd nd bound) ⟨b,hb,aq_comm w bm (cd_axis w hm)⟩

/-- A prime factor of the next count cannot lie below or at the bound:
    it would then divide two successive counts and hence the unit. -/
theorem count_primes_unbounded (w : rw_marked Q e o f M D P) (hn : rc_count Q e o n) :
    ∃ p, CountPrime Q e o p ∧ Smaller Q e o n p := by
  obtain ⟨m,hm,nm,all⟩ := count_common_multiple w hn
  have g := an_group w
  obtain ⟨x,mx⟩ := g.reversible.toProbeSum.total m e
  have zero := (g.reversible.toProbeSum.zero (ra_origin w) e).1
  have ux : ¬ SameRow Q x e := fun xe => nm (rc_injective w mx zero xe)
  obtain ⟨p,hp,px⟩ := count_prime_factor w (rc_succ hm mx) (roc_live w hm mx) ux
  have above : ¬ Within Q e o p n := by
    intro bound
    have pm := all p hp.1 hp.2.1 bound
    obtain ⟨k,hk,pk⟩ := cd_diff w hp.1 (count_one w) pm px mx
    exact hp.2.2.1 (factor_one w hp.1 hk pk).1
  refine ⟨p,hp,?_⟩
  rcases rc_distance w hn hp.1 with ⟨c,hc,nc|pc⟩
  · refine ⟨c,hc,?_,nc⟩
    intro co
    have np := (rc_add_zero w co).mp nc
    exact above ⟨o,rc_null am_refl,(rc_add_zero w am_refl).mpr (am_rev np)⟩
  exact (above ⟨c,hc,pc⟩).elim

#print axioms count_common_multiple
#print axioms count_primes_unbounded
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
