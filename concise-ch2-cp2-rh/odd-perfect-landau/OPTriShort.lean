import OPTriLength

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

/-- At prime length t and q congruent to one modulo t, the
    reading contains exactly one t. If only t and r are available,
    the other factor is a positive power of r. -/
theorem op_tri_short (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e d) (ht : CountPrime Q e o t)
    (ot : ¬ CountDvd Q e o d t) (le : IntrinsicSum Q l e t)
    (hr : CountPrime Q e o r) (ne : ¬ SameRow Q r t)
    (hq : CountPrime Q e o q) (unit : CongruentCount Q e o t q e)
    (pow : rpow_at Q e o q l y) (scan : DivisorRead Q e o y c b)
    (tm : rpow_at Q e o t m g) (rk : rpow_at Q e o r k a)
    (ga : am_mul Q e o g a u) (bu : CountDvd Q e o b u) :
    ∃ i z, rpow_at Q e o r i z ∧ (¬ SameRow Q i o) ∧
      am_mul Q e o t z b ∧ CountDvd Q e o r b ∧ (¬ CountDvd Q e o t z) := by
  have bt := op_power_residue w hq pow scan ht.1 ht.2.1 unit le
  obtain ⟨z,hz,tz⟩ := residue_dvd_transport w ht.1 (residue_symm bt) (cd_self w ht.1)
  obtain ⟨hy,_,hb⟩ := count_read_counts w scan.2
  obtain ⟨v,hv,ve⟩ := (rc_cases hq.1).resolve_left hq.2.1
  have nv : ¬ SameRow Q v o := fun vo =>
    hq.2.2.1 (am_rev ((rc_add_zero w vo).mp (an_swap w ve)))
  have tv := residue_gap_dvd w ht.1 hv (an_swap w ve) (residue_symm unit)
  obtain ⟨x,_,qy⟩ := cd_mul w hq.1 hy
  obtain ⟨s,_,vb⟩ := cd_mul w hv hb
  have es := an_swap w (op_geometric w hq pow scan ve qy vb)
  have qt := rpow_succ pow le qy
  have miss : ¬ CountDvd Q e o t z := by
    rintro ⟨i,hi,ti⟩
    obtain ⟨n,_,tt⟩ := cd_mul w ht.1 ht.1
    have square := rpow_succ (rpow_one w (cd_axis w ht.1)) two tt
    obtain ⟨j,hj,nj⟩ := op_tri_return w two ht ot square hv nv tv (an_swap w ve)
      qt vb es ⟨i,hi,am_compose w tt ti tz⟩
    obtain ⟨h,_,tj⟩ := cd_mul w ht.1 hj
    have he := (am_cancel w ht.2.1 (op_reassociate w tt tj nj)
      (am_one_right w (cd_axis w ht.1))).mpr am_refl
    exact ht.2.2.1 (factor_one w ht.1 hj (am_move w tj am_refl am_refl he)).1
  have zb : CountDvd Q e o z b := ⟨t,ht.1,aq_comm w tz (cd_axis w hz)⟩
  have ta : ¬ CountDvd Q e o t a := fun hit =>
    (multiplicity_support w ht ((multiplicity_power w hr rk t).2 ne)).mp hit am_refl
  have za := (op_base_hits w ht tm (op_period_power_count w hr.1 rk) ta ga hz).mp
    ⟨cd_trans w zb bu,miss⟩
  obtain ⟨i,ri⟩ := op_local_factor w hr rk hz za
  have ni : ¬ SameRow Q i o := by
    intro io
    have ze := (rpow_zero_iff w (cd_axis w hr.1) io).mp ri
    have eq := am_congr w tz (am_one_right w (cd_axis w ht.1)) am_refl ze
    exact ht.2.2.1 (op_donor_three_bound w ht hv nv tv (an_swap w ve) qt ht.2.1 vb es
      ⟨o,rc_null am_refl,(rc_add_zero w am_refl).mpr eq⟩)
  have rz := (multiplicity_support w hr ((multiplicity_power w hr ri r).1 am_refl)).mpr ni
  exact ⟨i,z,ri,ni,tz,cd_trans w rz zb,miss⟩

#print axioms op_tri_short
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
