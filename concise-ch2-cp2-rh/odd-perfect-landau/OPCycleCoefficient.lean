import OPSquareLinear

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

/-- The preceding scan s gives 2(x−1) = r·s. Its own recurrence
    gives s ≡ 1 modulo r, including the initial scan at one. -/
theorem op_cycle_coefficient (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e d) (hr : CountPrime Q e o r) (rd : ¬ CountDvd Q e o r d)
    (pow : rpow_at Q e o r k a) (first : DivisorRead Q e o a h b)
    (hp : CountPrime Q e o p) (bp : SameRow Q b p)
    (hx : rc_count Q e o x) (nx : ¬ SameRow Q x o)
    (pe : IntrinsicSum Q p e q) (xx : IntrinsicSum Q x x q) :
    ∃ g s l, rc_count Q e o g ∧ CountDvd Q e o r g ∧ IntrinsicSum Q e g x ∧
      rc_count Q e o s ∧ CongruentCount Q e o r s e ∧ am_mul Q e o r s l ∧
      IntrinsicSum Q g g l := by
  have one := count_one w
  have hd := rc_succ one two
  have unit := (readings_unit w).1
  have free : ¬ CountDvd Q e o r e := by
    rintro ⟨z,hz,rz⟩
    exact hr.2.2.1 (factor_one w hr.1 hz rz).1
  have nk : ¬ SameRow Q k o := by
    intro ko
    have ae := rpow_congr w pow (rpow_zero (cd_axis w hr.1)) am_refl ko
    exact hp.2.2.1 (am_trans (am_rev bp) (divisor_read_unique w first unit ae).2)
  obtain ⟨l,hl,le⟩ := (rc_cases (rpow_count pow)).resolve_left nk
  obtain ⟨y,_,short,_⟩ := rpow_total w (cd_axis w hr.1) hl
  obtain ⟨hy,ny⟩ := tally_input w ((multiplicity_power w hr short r).1 am_refl)
  obtain ⟨i,s,prev,_,hs,_⟩ := divisor_read_exists w hy ny
  have se : CongruentCount Q e o r s e := by
    rcases rc_cases hl with lo|⟨j,hj,je⟩
    · have ye := rpow_congr w short (rpow_zero (cd_axis w hr.1)) am_refl lo
      exact residue_of_row w hr.1 hr.2.1 hs (divisor_read_unique w prev unit ye).2
    obtain ⟨u,_,prior,_⟩ := rpow_total w (cd_axis w hr.1) hj
    obtain ⟨hu,nu⟩ := tally_input w ((multiplicity_power w hr prior r).1 am_refl)
    obtain ⟨c,v,base,_,hv,_⟩ := divisor_read_exists w hu nu
    obtain ⟨m,rv,me⟩ := op_recurrence w hr short free (am_one_right w (cd_axis w hy))
      ((rpow_step w prior je).mp short) unit base prev
    exact residue_symm (residue_add_multiple w one hr.1 hr.2.1 hv rv (an_swap w me))
  have ha := (count_read_counts w first.2).1
  obtain ⟨z,rs,ze⟩ := op_recurrence w hr pow free (am_one_right w (cd_axis w ha))
    ((rpow_step w short le).mp pow) unit prev first
  have zp := (ag_rows w am_refl am_refl bp).mp ze
  have zd := az_rotate w zp two pe
  have dq := residue_add_multiple w hd hr.1 hr.2.1 hs rs (an_swap w zd)
  have dx := (ri_double w two).mpr xx
  have de := am_one_right w (cd_axis w hd)
  have xe := op_residue_cancel w hr hd rd hx one dx de (residue_symm dq)
  obtain ⟨g,hg,ge⟩ := (rc_cases hx).resolve_left nx
  have eg := an_swap w ge
  have rg := residue_gap_dvd w hr.1 hg eg (residue_symm xe)
  obtain ⟨t,_,dg⟩ := cd_mul w hd hg
  have tz := (an_group w).cancel (ag_distrib w eg de dg dx) (an_swap w zd) am_refl
  exact ⟨g,s,z,hg,rg,eg,hs,se,rs,(ri_double w two).mp (am_move w dg am_refl am_refl tz)⟩

#print axioms op_cycle_coefficient
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
