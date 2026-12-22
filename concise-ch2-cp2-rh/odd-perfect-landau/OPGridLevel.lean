import OPGridFact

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

/-- Three copies of the factorial bound give 12pv ≤ 15k.
    Adding p ≤ k leaves room for one more row in each class. -/
theorem op_grid_level {L : X} (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e d) (three : IntrinsicSum Q d e t)
    (four : IntrinsicSum Q t e l) (five : IntrinsicSum Q l e h)
    (twelve : am_mul Q e o t l s) (sixteen : am_mul Q e o l l b)
    (hk : rc_count Q e o k) (scale : am_mul Q e o b k L)
    (hp : CountPrime Q e o p) (low : Within Q e o h p) (pk : Within Q e o p k)
    (fac : OPFact Q e o k a) (tv : CountMultiplicity Q e o p a v)
    (sv : am_mul Q e o s v u) (uc : IntrinsicSum Q u e c)
    (pc : am_mul Q e o p c x) : Within Q e o x L := by
  have ht := rc_succ (rc_succ (count_one w) two) three
  have hl := rc_succ ht four
  have hh := rc_succ hl five
  have hv := tally_output w (hit_weight w p) tv
  obtain ⟨i,hi,pv⟩ := cd_mul w hp.1 hv
  obtain ⟨j,_,li⟩ := cd_mul w hl hi
  obtain ⟨y,_,hy⟩ := cd_mul w hh hk
  have jy := op_grid_fact_five w two three four five hp hk fac tv low pv li hy
  obtain ⟨g,hg,th⟩ := cd_mul w ht hh
  have st := ag_distrib w five twelve (am_one_right w (cd_axis w ht)) th
  have sl := ad_right w (an_group w) four twelve am_one_left sixteen
  have gb := (rc_add_step w four st).mp sl
  obtain ⟨z,_,gk⟩ := cd_mul w hg hk
  have hu := count_mul w (count_mul w ht hl twelve) hv sv
  obtain ⟨r,_,pu⟩ := cd_mul w hp.1 hu
  have si := op_reassociate w sv (aq_comm w pv (cd_axis w hv)) (aq_comm w pu (cd_axis w hu))
  have rz := op_within_mul w ht jy (op_reassociate w twelve li si) (op_reassociate w th hy gk)
  exact op_limit_add w rz pk (ag_distrib w uc pu (am_one_right w (cd_axis w hp.1)) pc)
    (ad_right w (an_group w) gb gk am_one_left scale)

#print axioms op_grid_level
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
