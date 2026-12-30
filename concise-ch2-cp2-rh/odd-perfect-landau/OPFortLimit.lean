import OPFortLimitSum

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

/-- The second term is positive for every nonunit dividing prime
    power, so fifteen times its square is strictly below 2n. -/
theorem op_fort_limit {F N S R T : X} (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e d) (three : IntrinsicSum Q d e t) (four : IntrinsicSum Q t e l)
    (five : IntrinsicSum Q l e F) (tt : am_mul Q e o t t N) (seven : IntrinsicSum Q t l S)
    (fourteen : IntrinsicSum Q S S R) (fifteen : IntrinsicSum Q R e T)
    (read : DivisorRead Q e o n c s) (odd : ¬ CountDvd Q e o d n)
    (perfect : IntrinsicSum Q n n s) (hp : CountPrime Q e o p)
    (pow : rpow_at Q e o p k a) (nk : ¬ SameRow Q k o) (an : CountDvd Q e o a n)
    (aa : am_mul Q e o a a h) (th : am_mul Q e o T h y) : Smaller Q e o y s := by
  have ht := rc_succ (rc_succ (count_one w) two) three
  have hS := count_add w ht (rc_succ ht four) seven
  have hR := count_add w hS hS fourteen
  have hT := rc_succ hR fifteen
  obtain ⟨ha,na⟩ := tally_input w ((multiplicity_power w hp pow p).1 am_refl)
  obtain ⟨i,hi,ie⟩ := (rc_cases (rpow_count pow)).resolve_left nk
  obtain ⟨x,_,prev,_⟩ := rpow_total w (cd_axis w hp.1) hi
  obtain ⟨hx,nx⟩ := tally_input w ((multiplicity_power w hp prev p).1 am_refl)
  obtain ⟨z,ax⟩ := (an_group w).reversible.toProbeSum.total a x
  obtain ⟨v,hv,az⟩ := cd_mul w ha (count_add w ha hx ax)
  obtain ⟨u,_,tv⟩ := cd_mul w hT hv
  have us := op_fort_pair w two three four five tt seven fourteen fifteen
    read odd perfect hp pow nk an ((rpow_step w prev ie).mp pow) ax az tv
  have low := op_growth_three_scale w ha na ⟨x,hx,nx,ax⟩ aa az
  have yu := op_growth_three_scale w hT (roc_live w hR fifteen) low th tv
  have hy := count_mul w hT (count_mul w ha ha aa) th
  exact (op_bound w (count_read_counts w read.2).2.2 hy).resolve_left fun sy =>
    read_no_back w yu (within_trans w us sy)

#print axioms op_fort_limit
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
