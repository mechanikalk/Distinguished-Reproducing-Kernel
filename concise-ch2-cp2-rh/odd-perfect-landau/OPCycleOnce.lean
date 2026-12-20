import OPPurePeriod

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

/-- The first scan in a cycle forces C to have a single
    factor of r in C−1. Read the preceding power to see that
    the cofactor in p−1 is not divisible by r. -/
theorem op_cycle_once (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e d) (hr : CountPrime Q e o r) (rd : ¬ CountDvd Q e o r d)
    (pow : rpow_at Q e o r k a) (first : DivisorRead Q e o a h b)
    (hp : CountPrime Q e o p) (bp : SameRow Q b p)
    (hx : rc_count Q e o x) (pe : IntrinsicSum Q p e q) (xx : IntrinsicSum Q x x q)
    (rr : am_mul Q e o r r t) :
    CongruentCount Q e o r x e ∧ ¬ CongruentCount Q e o t x e := by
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
  have miss := (op_chain_product w hr short free (am_one_right w (cd_axis w hy))
    prev unit prev).1
  have ha := (count_read_counts w first.2).1
  obtain ⟨z,rs,ze⟩ := op_recurrence w hr pow free (am_one_right w (cd_axis w ha))
    ((rpow_step w short le).mp pow) unit prev first
  have zp := (ag_rows w am_refl am_refl bp).mp ze
  have zd := az_rotate w zp two pe
  have dq := residue_add_multiple w hd hr.1 hr.2.1 hs rs (an_swap w zd)
  refine ⟨op_residue_cancel w hr hd rd hx one ((ri_double w two).mpr xx)
    (am_one_right w (cd_axis w hd)) (residue_symm dq),?_⟩
  intro back
  have tq := residue_add w (count_mul w hr.1 hr.1 rr) (aq_live w rr hr.2.1 hr.2.1)
    back back xx two
  exact miss (op_unscale w hr.2.1 hr.1 rr rs
    (residue_gap_dvd w (count_mul w hr.1 hr.1 rr) (count_mul w hr.1 hs rs)
      (an_swap w zd) (residue_symm tq)))

#print axioms op_cycle_once
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
