import ThermalRadialOrder

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f r s c m h n F z l : X}

/-- The denominator of the excess is above the peak count but below
    the successor of three times the squared form plus four. This
    comparison needs no cofinality of the counts in the scalars. -/
theorem thermal_excess_range (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e s)
    (four : am_mul Q e o r r c)
    (cm : rc_count Q e o m) (nm : ¬ SameRow Q m o)
    (em : IntrinsicSum Q e m h) (hh : am_mul Q e o h h n)
    (mf : am_mul Q e o m F n) (sf : am_mul Q e o s F z) (zc : IntrinsicSum Q z c l) :
    ro_less Q e o m l ∧ ∃ j, rc_count Q e o j ∧ ro_less Q e o l j := by
  have pm : ro_positive Q e o m := ⟨roc_nonnegative w cm,nm⟩
  have ph := ro_rise w (ro_unit w).1 pm em
  have mh := roc_next w (an_swap w em)
  obtain ⟨_,hm,_⟩ := am_total w (ad_axis w hh) m
  have hf := (ro_dilate w pm (aq_comm w hm (ad_axis w mf)) mf).mpr
    ((ro_dilate w ph hm hh).mp mh)
  have pf := (ro_pos_iff w).mpr (ro_trans w ((ro_pos_iff w).mp ph) hf)
  have rf := am_star_axis w (ro_self w pf.1)
  have pr := ro_rise w (ro_unit w).1 (ro_unit w) two
  have ps := ro_rise w pr.1 (ro_unit w) three
  have fz := (ro_dilate w pf (am_one_right w rf) (aq_comm w sf rf)).mp
    (ro_trans w (roc_next w two) (roc_next w three))
  have zl : ro_less Q e o z l := ⟨c,ro_times w pr pr four,zc⟩
  refine ⟨ro_trans w (ro_trans w mh hf) (ro_trans w fz zl),?_⟩
  obtain ⟨a,ca,ae⟩ := (rc_cases cm).resolve_left nm
  have fn := thermal_le_scale w pf.1 ⟨a,roc_nonnegative w ca,an_swap w ae⟩
    (am_one_right w rf) (aq_comm w mf rf)
  obtain ⟨b,sn,_⟩ := am_total w (ad_axis w sf) n
  obtain ⟨k,bc⟩ := (an_group w).reversible.toProbeSum.total b c
  obtain ⟨j,ke⟩ := (an_group w).reversible.toProbeSum.total k e
  have lk := thermal_le_add w (thermal_le_scale w ps.1 fn sf sn)
    (thermal_le_same w am_refl) zc bc
  have ch := rc_succ cm (an_swap w em)
  have cr := rc_succ (count_one w) two
  have cb := count_mul w (rc_succ cr three) (count_mul w ch ch hh) sn
  exact ⟨j,rc_succ (count_add w cb (count_mul w cr cr four) bc) ke,
    thermal_le_lt w lk (roc_next w ke)⟩

#print axioms thermal_excess_range
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
