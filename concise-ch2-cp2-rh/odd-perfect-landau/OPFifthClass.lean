import OPFifthTurn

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


/-- When a returns to one, the grouped reading returns to five.
    A common prime of a−1 and the reading must be five. -/
theorem op_fifth_unit {F H : X} (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e d) (three : IntrinsicSum Q d e t)
    (four : IntrinsicSum Q t e l) (five : IntrinsicSum Q l e F)
    (hq : CountPrime Q e o q) (block : OPFifthBlock Q e o a H)
    (hit : CountDvd Q e o q H) (ae : CongruentCount Q e o q a e) : SameRow Q q F := by
  obtain ⟨c,i,r,k,aa,ac,ce,ir,ke⟩ := block
  have unit := residue_mul w hq.1 hq.2.1 ae ae aa am_one_left
  have id' := residue_add w hq.1 hq.2.1 ae unit ac two
  have rd := residue_add_right w hq.1 hq.2.1 unit (count_one w) ce two
  have kl := residue_mul w hq.1 hq.2.1 id' rd ir (op_four w two three four)
  have hf := op_five_prime w two three four five
  have qf := residue_dvd_transport w hq.1
    (residue_add_right w hq.1 hq.2.1 kl (count_one w) ke five) hit
  exact (hs_row_cases w q F).resolve_right fun ne =>
    op_distinct_free w hf hq (fun eq => ne (am_rev eq)) qf

/-- Every other prime of the reading sees a genuine cycle of
    length five. This does not require a to be prime. -/
theorem op_fifth_class {F H : X} (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e d) (three : IntrinsicSum Q d e t)
    (four : IntrinsicSum Q t e l) (five : IntrinsicSum Q l e F)
    (hq : CountPrime Q e o q) (hg : rc_count Q e o g) (ge : IntrinsicSum Q g e a)
    (block : OPFifthBlock Q e o a H) (hit : CountDvd Q e o q H)
    (diff : ¬ SameRow Q q F) : CongruentCount Q e o F q e := by
  have hf := op_five_prime w two three four five
  have ha := rc_succ hg ge
  have hH : rc_count Q e o H := by
    obtain ⟨c,i,r,k,aa,ac,ce,ir,ke⟩ := block
    have hc := count_mul w ha ha aa
    exact rc_succ (count_mul w (count_add w ha hc ac) (rc_succ hc ce) ir) ke
  obtain ⟨z,_,az,_⟩ := rpow_total w (cd_axis w ha) hf.1
  obtain ⟨u,_,gh⟩ := cd_mul w hg hH
  have ue := op_fifth_turn w two three four five hg ge block gh az
  obtain ⟨v,hv,qv⟩ := cd_trans w hit (show CountDvd Q e o H u from ⟨g,hg,aq_comm w gh (cd_axis w hH)⟩)
  have ze := residue_symm (residue_add_multiple w (count_one w) hq.1 hq.2.1 hv qv (an_swap w ue))
  have qa : ¬ CountDvd Q e o q a := by
    intro dvd
    obtain ⟨j,_,aj,_⟩ := rpow_total w (cd_axis w ha) (rc_succ (rc_succ (rc_succ (count_one w) two) three) four)
    obtain ⟨b,hb,qb⟩ := residue_dvd_transport w hq.1 ze
      (cd_trans w dvd ⟨j,op_period_power_count w ha aj,(rpow_step w aj five).mp az⟩)
    exact hq.2.2.1 (factor_one w hq.1 hb qb).1
  obtain ⟨j,hj,je⟩ := (rc_cases hq.1).resolve_left hq.2.1
  obtain ⟨b,_,ab,_⟩ := rpow_total w (cd_axis w ha) hj
  rcases cd_decide w hf.1 hj with ⟨s,hs,fs⟩|miss
  · exact residue_symm (residue_add_multiple w (count_one w) hf.1 hf.2.1 hs fs (an_swap w je))
  have cop : CountCoprime Q e o F j := by
    rintro r hr ⟨s,hs,rs⟩ rj
    rcases hf.2.2.2 r s hr hs rs with re|se
    · exact re
    have fr := am_congr w rs (am_one_right w (cd_axis w hr)) am_refl se
    exact (miss (cd_move w rj (am_rev fr) am_refl)).elim
  exact (diff (op_fifth_unit w two three four five hq block hit
    (op_period_consecutive w hq ha az ab ze (op_prime_return w hq je ha qa ab) cop))).elim

#print axioms op_fifth_unit
#print axioms op_fifth_class
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
