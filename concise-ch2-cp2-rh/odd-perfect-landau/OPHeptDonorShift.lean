import OPHeptDonor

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
variable {F S T J : X}

/-- The shift 4·7 + 2 also reads 4·6 + 6.
    Hence two and three both divide it. -/
theorem op_hept_shift_factors (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e d) (three : IntrinsicSum Q d e t)
    (four : IntrinsicSum Q t e l) (six : IntrinsicSum Q t t S) (seven : IntrinsicSum Q t l T)
    (lb : am_mul Q e o l T b) (bd : IntrinsicSum Q b d k) :
    CountDvd Q e o d k ∧ CountDvd Q e o t k := by
  have hd := rc_succ (count_one w) two
  have ht := rc_succ hd three
  have hl := rc_succ ht four
  have prime := op_seven_prime w two three four seven
  have ds := (ri_double w two).mpr six
  have ts : CountDvd Q e o t S := ⟨d,hd,aq_comm w ds (cd_axis w ht)⟩
  obtain ⟨i,_,ls⟩ := cd_mul w hl (count_add w ht ht six)
  have il := ag_distrib w (bezout_translate w four six seven) ls (am_one_right w (cd_axis w hl)) lb
  have ld := bezout_translate w (an_swap w three) four six
  have is' := az_rotate w il ld bd
  have dl : CountDvd Q e o d l := ⟨d,hd,op_four w two three four⟩
  exact ⟨cd_add w (cd_trans w dl ⟨T,prime.1,lb⟩) (cd_self w hd) bd,
    cd_add w (cd_trans w ts ⟨l,hl,aq_comm w ls (cd_axis w (count_add w ht ht six))⟩) ts is'⟩

/-- From 7 ≤ q and q+1 ≤ r, five copies of r exceed q+30. -/
theorem op_hept_shift_bound (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e d) (three : IntrinsicSum Q d e t)
    (four : IntrinsicSum Q t e l) (five : IntrinsicSum Q t d F) (seven : IntrinsicSum Q t l T)
    (hr : CountPrime Q e o r) (hq : CountPrime Q e o q)
    (low : Within Q e o T q) (qe : IntrinsicSum Q q e p) (pr : Within Q e o p r)
    (lb : am_mul Q e o l T b) (bd : IntrinsicSum Q b d k)
    (qk : IntrinsicSum Q q k g) (fr : am_mul Q e o F r c) : Smaller Q e o g c := by
  have plus := (an_group w).reversible.toProbeSum.total
  have one := count_one w
  have hd := rc_succ one two
  have hl := rc_succ (rc_succ hd three) four
  have prime := op_seven_prime w two three four seven
  have qr := within_trans w (show Within Q e o q p from ⟨e,one,qe⟩) pr
  obtain ⟨x,te⟩ := plus T e
  have xr := within_trans w ((op_shift w (an_swap w te) (an_swap w qe)).mpr low) pr
  obtain ⟨y,_,lx⟩ := cd_mul w hl (rc_succ prime.1 te)
  obtain ⟨z,_,lr⟩ := cd_mul w hl hr.1
  have bl := ag_distrib w te lb (am_one_right w (cd_axis w hl)) lx
  have kd := bezout_translate w (az_rotate w three two four) bd bl
  obtain ⟨a,qy⟩ := plus q y
  have ga : Smaller Q e o g a :=
    ⟨d,hd,roc_live w one two,bezout_translate w kd qk qy⟩
  have le := bezout_translate w two four five
  have rz := ad_right w (an_group w) (an_swap w le) am_one_left lr fr
  have ac := op_limit_add w qr (op_within_mul w hl xr lx lr) qy rz
  exact (op_bound w (count_mul w (rc_succ hl le) hr.1 fr)
    (count_add w hq.1 (count_add w (count_mul w hl prime.1 lb) hd bd) qk)).resolve_left
    (fun cg => read_no_back w ga (within_trans w ac cg))

#print axioms op_hept_shift_factors
#print axioms op_hept_shift_bound
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
