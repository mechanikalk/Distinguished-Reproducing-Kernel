import OPFifthForce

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


/-- Split the length into five equal even blocks. Both signs
    come from the same x=p^r with J=5r. -/
theorem op_fifth_half {F J L U Z : X} (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e d) (three : IntrinsicSum Q d e t)
    (four : IntrinsicSum Q t e l) (five : IntrinsicSum Q l e F)
    (hp : CountPrime Q e o p) (odd : ¬ CountDvd Q e o d p) (pl : CongruentCount Q e o l p e)
    (pow : rpow_at Q e o p k a) (first : DivisorRead Q e o a h b)
    (ke : IntrinsicSum Q k e L) (nJ : ¬ SameRow Q J o)
    (jj : IntrinsicSum Q J J L) (fj : CountDvd Q e o F J)
    (base : DivisorRead Q e o m i v) (om : ¬ CountDvd Q e o d m) (ov : ¬ CountDvd Q e o d v)
    (hU : rc_count Q e o U) (ub : am_mul Q e o U b Z) (mm : IntrinsicSum Q m m Z) :
    ∃ q, CountPrime Q e o q ∧ CountDvd Q e o q U ∧ (¬ SameRow Q q F) ∧ CongruentCount Q e o F q e := by
  have hd := rc_succ (count_one w) two
  have hl := rc_succ (rc_succ hd three) four
  obtain ⟨s,hs,se⟩ := (rc_cases hp.1).resolve_left hp.2.1
  have ns : ¬ SameRow Q s o := fun so => hp.2.2.1 (am_rev ((rc_add_zero w so).mp (an_swap w se)))
  have ls := residue_gap_dvd w hl hs (an_swap w se) (residue_symm pl)
  have fp := (op_shift w (an_swap w five) (an_swap w se)).mpr (divisor_within w hl ns ls)
  obtain ⟨r,hr,fr⟩ := fj
  have nr : ¬ SameRow Q r o := fun ro => nJ ((am_zero w fr).mpr (.inr ro))
  obtain ⟨x,_,px,_⟩ := rpow_total w (cd_axis w hp.1) hr
  have tally := (multiplicity_power w hp px p).1 am_refl
  obtain ⟨hx,nx⟩ := tally_input w tally
  have fx := within_trans w fp (divisor_within w hp.1 nx ((multiplicity_support w hp tally).mpr nr))
  have pd : CountPrime Q e o d := ⟨hd,roc_live w (count_one w) two,fun de => am_one_live w
    (rc_injective w two ((an_group w).reversible.toProbeSum.zero (ra_origin w) e).1 de),
    fun _ _ ha hb ab => factor_two w ha hb two ab⟩
  have dx : ¬ CountDvd Q e o d x := fun hit =>
    (multiplicity_support w pd ((multiplicity_power w hp px d).2
      (fun eq => odd (cd_move w (cd_self w hp.1) eq am_refl)))).mp hit am_refl
  obtain ⟨c,_,xx⟩ := cd_mul w hx hx
  obtain ⟨y,z,H,hy,hz,yz,block,left,right,apart⟩ := op_fifth_signs w two three four five hx dx fx xx
  obtain ⟨R,rr⟩ := (an_group w).reversible.toProbeSum.total r r
  have hR := count_add w hr hr rr
  obtain ⟨u,_,fu⟩ := cd_mul w (rc_succ hl five) hR
  have rf := aq_comm w (am_move w fu am_refl am_refl
    ((an_group w).single (ag_distrib w rr fr fr fu) jj)) (cd_axis w hR)
  obtain ⟨j,hj,je⟩ := (rc_cases hR).resolve_left fun Ro =>
    nr (ro_proper w (roc_nonnegative w hr) (roc_nonnegative w hr)
      ((ag_rows w am_refl am_refl Ro).mp rr)).1
  obtain ⟨g,_,pg,_⟩ := rpow_total w (cd_axis w hp.1) hj
  obtain ⟨t',v',part,_⟩ := divisor_read_exists w (op_period_power_count w hp.1 pg) (op_pow_live w hp.2.1 pg)
  obtain ⟨q,hq,qu,_,ne,qe⟩ := op_fifth_force w two three four five hp odd pg part je
    ((rpow_step w pg je).mp (rpow_add w px px rr xx)) pow first ke rf block base om ov hU ub mm
    hy hz yz left right apart
  exact ⟨q,hq,qu,ne,qe⟩

#print axioms op_fifth_half
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
