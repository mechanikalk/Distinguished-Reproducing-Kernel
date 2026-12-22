import AbcFanStep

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

variable {F : X}

/-- The number of lifts is the same factor by which j+1 grows.
    No choice is made after the initial point about the index. -/
theorem abc_fan_power (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e d) (four : am_mul Q e o d d F)
    (dt : rpow_at Q e o d t p) :
    ∀ k l, rc_count Q e o k → (¬ SameRow Q k o) → IntrinsicSum Q k e l →
      ∃ j i, rc_count Q e o j ∧ (¬ SameRow Q j o) ∧ IntrinsicSum Q j e i ∧
        am_mul Q e o p l i ∧ AbcFanRun Q e o d F p k j := by
  refine rpow_induct dt (fun _ q =>
    ∀ k l, rc_count Q e o k → (¬ SameRow Q k o) → IntrinsicSum Q k e l →
      ∃ j i, rc_count Q e o j ∧ (¬ SameRow Q j o) ∧ IntrinsicSum Q j e i ∧
        am_mul Q e o q l i ∧ AbcFanRun Q e o d F q k j) ?_ ?_
  · intro _ q _ qe k l hk nk kl
    exact ⟨k,l,hk,nk,kl,am_move w am_one_left (am_rev qe) am_refl am_refl,
      abc_fan_unit w qe hk⟩
  intro _ _ x q dx prev step prod k l hk _ kl
  have hx := abc_power_count w (rc_succ (count_one w) two) dx
  have hl := rc_succ hk kl
  obtain ⟨K,lk⟩ := (an_group w).reversible.toProbeSum.total l k
  obtain ⟨L,ll⟩ := (an_group w).reversible.toProbeSum.total l l
  obtain ⟨j,i,hj,nj,ji,xL,next⟩ := prev K L (count_add w hl hk lk)
    (abc_add_live w hl hk (roc_live w hk kl) lk) (abc_fan_next w kl lk ll)
  exact ⟨j,i,hj,nj,ji,am_compose w (aq_comm w prod (cd_axis w hx)) ((ri_double w two).mpr ll) xL,
    abc_fan_step w two four kl lk (rpow_succ dx step prod) hx prod next⟩

/-- The same decompositions still fail at any higher index. -/
theorem abc_fan_promote (w : rw_marked Q e o f M D P)
    (hj : rc_count Q e o j) (kj : Within Q e o k j)
    (cover : AbcFanCover Q e o d k l m u v) : AbcFanCover Q e o d j l m u v := by
  refine ⟨abc_quiet_lower w hj kj cover.1,?_⟩
  intro y uy
  obtain ⟨x,⟨hx,pick,sq,a,b,s,hit,hs,os,ms⟩,ux,xv,xy⟩ := cover.2 y uy
  exact ⟨x,⟨hx,abc_quiet_lower w hj kj pick,sq,a,b,s,abc_first_small_promote w kj hit,hs,os,ms⟩,
    ux,xv,xy⟩

#print axioms abc_fan_power
#print axioms abc_fan_promote
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
