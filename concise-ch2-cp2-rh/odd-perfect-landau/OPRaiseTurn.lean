import OPRaiseNine

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f f' a b c d g h i j k l m n p q r s t u v x y z : X}


/-- For a prime F = 2E+1 with E prime, an odd return at F also
    returns after E steps. Outside the unit class the shorter
    reading contains F and the original length is a multiple of E. -/
theorem op_raise_turn {E F D' S J : X} (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e d) (hE : CountPrime Q e o E) (hF : CountPrime Q e o F)
    (de : IntrinsicSum Q D' e E) (ee : IntrinsicSum Q E E S) (sf : IntrinsicSum Q S e F)
    (hq : CountPrime Q e o q) (qt : ¬ SameRow Q q F)
    (full : rpow_at Q e o q J y) (scan : DivisorRead Q e o y i z)
    (dj : CountDvd Q e o d J) (tz : CountDvd Q e o F z) (jm : IntrinsicSum Q J e m)
    (small : rpow_at Q e o q D' x) (short : DivisorRead Q e o x h b) :
    (CongruentCount Q e o F q e ∧ CountDvd Q e o F m) ∨
      (CountDvd Q e o E m ∧ CountDvd Q e o F b) := by
  have one := count_one w
  have hd := rc_succ one two
  obtain ⟨s,_,qy⟩ := cd_mul w hq.1 (count_read_counts w scan.2).1
  have hit := op_power_hit w hq hF full scan qy jm
  obtain ⟨a,ha,ae⟩ := (rc_cases hq.1).resolve_left hq.2.1
  rcases cd_decide w hF.1 ha with ⟨v,hv,tv⟩|miss
  · have unit := residue_symm (residue_add_multiple w one hF.1 hF.2.1 hv tv (an_swap w ae))
    exact .inl ⟨unit,(hit.2 unit).mp tz⟩
  have nonunit : ¬ CongruentCount Q e o F q e :=
    fun unit => miss (residue_gap_dvd w hF.1 ha (an_swap w ae) (residue_symm unit))
  obtain ⟨u,hu,qx⟩ := cd_mul w hq.1 (count_read_counts w short.2).1
  obtain ⟨v,_,uu⟩ := cd_mul w hu hu
  have qE := rpow_succ small de qx
  have qS := rpow_add w qE qE ee uu
  have ve := op_prime_return w hF sf hq.1 (op_distinct_free w hq hF qt) qS
  obtain ⟨g,um,ge⟩ := op_period_swap w hF.1 hF.2.1 qE
    (rpow_succ full jm qy) (hit.1.mpr (.inr tz))
  have cop := op_residue_tail_coprime w two (rpow_one w (cd_axis w hd)) dj jm
  have ue := op_period_consecutive w hF hu (rpow_succ (rpow_one w (cd_axis w hu)) two uu)
    um ve ge cop
  have fb := ((op_power_hit w hq hF small short qx de).1.mp ue).resolve_left nonunit
  refine .inr ⟨?_,fb⟩
  apply (cd_decide w hE.1 (rc_succ (rpow_count full) jm)).resolve_right
  intro free
  have cop' := op_image_coprime w hE.1 ((count_image_prime w hE.1 hE.2.1).mp hE) free
  exact nonunit (op_period_consecutive w hF hq.1 (rpow_succ full jm qy) qE
    (hit.1.mpr (.inr tz)) ue cop')

#print axioms op_raise_turn
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
