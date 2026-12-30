import AbcFoldTail

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f z t d T j l D' h J I : X}

/-- Moving a factor d out of the base of the comparison gives
    the coefficient d^(j+1). -/
theorem abc_fold_slack (w : rw_marked Q e o f M D P)
    (ht : rc_count Q e o t) (hd : rc_count Q e o d)
    (dt : am_mul Q e o d t T) (jl : IntrinsicSum Q j e l)
    (dl : rpow_at Q e o d l D') (bound : AbcEstimate Q e o z T j e) :
    AbcEstimate Q e o z t j D' :=
  abc_estimate_scale w hd ht (count_one w) jl dt dl am_one_left bound

/-- At index 2j+1 the comparison reads z·(z^j)² ≤ I·(t^(j+1))².
    A height above I therefore forces the unit comparison at j. -/
theorem abc_fold_slack_tail (w : rw_marked Q e o f M D P)
    (hz : rc_count Q e o z) (nz : ¬ SameRow Q z o)
    (ht : rc_count Q e o t) (hI : rc_count Q e o I)
    (h' : IntrinsicSum Q j j h) (jh : IntrinsicSum Q h e J)
    (I_z : Smaller Q e o I z) (bound : AbcEstimate Q e o z t J I) :
    AbcEstimate Q e o z t j e := by
  rintro a b c ⟨zj,⟨l,jl,tl⟩,eb⟩
  have tc := rpow_move w tl am_refl am_refl (am_congr w am_one_left eb am_refl am_refl)
  have ha := abc_power_count w hz zj
  have hc := abc_power_count w ht tc
  refine (abc_order w ha hc).resolve_right ?_
  intro ca
  obtain ⟨u,hu,aa⟩ := cd_mul w ha ha
  obtain ⟨q,hq,cc⟩ := cd_mul w hc hc
  obtain ⟨s,_,zu⟩ := cd_mul w hz hu
  obtain ⟨v,_,Iq⟩ := cd_mul w hI hq
  obtain ⟨L,ll⟩ := (an_group w).reversible.toProbeSum.total l l
  have lj := an_swap w ((rc_add_step w jl h').mpr jh)
  have JL := (rc_add_step w jl lj).mp ll
  have zJ := rpow_succ (rpow_add w zj zj h' aa) jh zu
  have tL := rpow_add w tc tc ll cc
  have sv := bound s q v ⟨zJ,⟨L,JL,tL⟩,Iq⟩
  exact abc_square_excludes w hI ha (abc_power_live w hz nz zj) I_z ca aa cc zu Iq hc sv

#print axioms abc_fold_slack
#print axioms abc_fold_slack_tail
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
