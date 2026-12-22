import OPRepeatMixedThird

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

/-- If the square reading is a higher power of r then r cannot
    return to one modulo z. Otherwise both factors reach z+1,
    whereas z(z+1)+1 is strictly below (z+1)². -/
theorem op_third_miss (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e d) (hr : CountPrime Q e o r)
    (hz : CountPrime Q e o z) (zz : am_mul Q e o z z y)
    (read : DivisorRead Q e o y i b) (ra : rpow_at Q e o r a b)
    (diff : ¬ SameRow Q b r) : ¬ CongruentCount Q e o z r e := by
  intro re
  have square := rpow_succ (rpow_one w (cd_axis w hz.1)) two zz
  obtain ⟨s,u,ze,zs,ue⟩ := op_square_terms w two hz square read am_refl
  have hs := rc_succ hz.1 ze
  have na : ¬ SameRow Q a o := by
    intro ao
    have be := (rpow_zero_iff w (cd_axis w hr.1) ao).mp ra
    exact aq_live w zs hz.2.1 (roc_live w hz.1 ze) (rc_injective w ue
      ((an_group w).reversible.toProbeSum.zero (ra_origin w) e).1 be)
  obtain ⟨j,hj,je⟩ := (rc_cases (rpow_count ra)).resolve_left na
  have nj : ¬ SameRow Q j o := fun jo => diff (rpow_congr w ra
    (rpow_one w (cd_axis w hr.1)) am_refl (am_rev ((rc_add_zero w jo).mp (an_swap w je))))
  obtain ⟨p,_,rj,_⟩ := rpow_total w (cd_axis w hr.1) hj
  obtain ⟨hp,np⟩ := tally_input w ((multiplicity_power w hr rj r).1 am_refl)
  have rp := (multiplicity_support w hr ((multiplicity_power w hr rj r).1 am_refl)).mpr nj
  obtain ⟨k,hk,ke⟩ := (rc_cases hr.1).resolve_left hr.2.1
  have nk : ¬ SameRow Q k o := fun ko =>
    hr.2.2.1 (am_rev ((rc_add_zero w ko).mp (an_swap w ke)))
  have zk := residue_gap_dvd w hz.1 hk (an_swap w ke) (residue_symm re)
  have sr := (op_shift w (an_swap w ze) (an_swap w ke)).mpr (divisor_within w hz.1 nk zk)
  obtain ⟨v,_,ss⟩ := cd_mul w hs hs
  have vb := op_mul_limits w hr.1 hs sr (within_trans w sr (divisor_within w hr.1 np rp))
    ss ((rpow_step w rj je).mp ra)
  have us := ad_right w (an_group w) ze zs am_one_left ss
  exact read_no_back w ⟨z,hz.1,hz.2.1,bezout_translate w (an_swap w ze) ue us⟩ vb

/-- When r exceeds nine, the a-th power of three cannot exceed z.
    Its square is the a-th power of nine, strictly below the reading. -/
theorem op_third_size (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e d) (ht : rc_count Q e o t)
    (tt : am_mul Q e o t t n) (hr : CountPrime Q e o r) (big : Smaller Q e o n r)
    (hz : CountPrime Q e o z) (zz : am_mul Q e o z z y)
    (read : DivisorRead Q e o y i b) (ra : rpow_at Q e o r a b)
    (na : ¬ SameRow Q a o) (ta : rpow_at Q e o t a h) : Within Q e o h z := by
  have hh' := op_period_power_count w ht ta
  obtain ⟨m,_,hh⟩ := cd_mul w hh' hh'
  have nm := (rpow_product w tt ta ta).mpr hh
  have mb := (op_repeated_grow w (count_mul w ht ht tt) hr big nm ra).2 na
  have square := rpow_succ (rpow_one w (cd_axis w hz.1)) two zz
  have sq := rpow_succ (rpow_one w (cd_axis w hh')) two hh
  exact (op_bound w hh' hz.1).resolve_right (fun zh =>
    read_no_back w mb ((op_repeated_scan w hz square read).2 h m hh' zh sq))

#print axioms op_third_miss
#print axioms op_third_size
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
