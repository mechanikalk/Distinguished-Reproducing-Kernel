import ThermalInsideProduct

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {K L : X → X → X → Prop}
variable {e o f r s c m h n F z l : X}

/-- Every reading at least one and below some returning radius gives
    a strictly larger excess denominator below another returning radius.
    Product closure supplies the two enlargements h ≤ 2m and l ≤ 7F.
    No count bound on the input reading is required. -/
theorem thermal_return_scale (w : rw_marked Q e o f M D P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e s)
    (four : am_mul Q e o r r c)
    {U' : X → Prop} (loop : PairPass Q e o K L U' U')
    (em' : RadialLe Q e o e m) (inside : InsideRadii Q e o U' m)
    (em : IntrinsicSum Q e m h) (hh : am_mul Q e o h h n)
    (mf : am_mul Q e o m F n) (sf : am_mul Q e o s F z) (zc : IntrinsicSum Q z c l) :
    ro_less Q e o m l ∧ InsideRadii Q e o U' l := by
  have pm := (ro_pos_iff w).mpr (thermal_strict_weak w ((ro_pos_iff w).mp (ro_unit w)) em')
  have ph := ro_rise w (ro_unit w).1 pm em
  have mh := roc_next w (an_swap w em)
  obtain ⟨_,hm,_⟩ := am_total w (ad_axis w hh) m
  have hf := (ro_dilate w pm (aq_comm w hm (ad_axis w mf)) mf).mpr
    ((ro_dilate w ph hm hh).mp mh)
  have ef := thermal_le_lt w em' (ro_trans w mh hf)
  have pf := (ro_pos_iff w).mpr (ro_trans w ((ro_pos_iff w).mp (ro_unit w)) ef)
  have rf := am_star_axis w (ro_self w pf.1)
  have pr := ro_rise w (ro_unit w).1 (ro_unit w) two
  have pc := ro_times w pr pr four
  have fz := (ro_dilate w pf (am_one_right w rf) (aq_comm w sf rf)).mp
    (ro_trans w (roc_next w two) (roc_next w three))
  have zl : ro_less Q e o z l := ⟨c,pc,zc⟩
  refine ⟨ro_trans w (ro_trans w mh hf) (ro_trans w fz zl),?_⟩
  have hit := inside
  obtain ⟨x,_,ux,_⟩ := hit
  have cr := rc_succ (count_one w) two
  obtain ⟨_,rm,_⟩ := am_total w (ad_axis w four) m
  have hle := thermal_le_add w em' (thermal_le_same w am_refl) em ((ri_double w two).mp rm)
  have ih := thermal_inside_le w hle
    (thermal_inside_product w kc loop (thermal_inside_count w kc loop ux cr) inside pr.1 rm)
  have fn := thermal_le_scale w pf.1 em' (am_one_right w rf) (aq_comm w mf rf)
  have iF := thermal_inside_le w fn (thermal_inside_product w kc loop ih ih ph.1 hh)
  obtain ⟨k,sc⟩ := (an_group w).reversible.toProbeSum.total s c
  have ck := count_add w (rc_succ cr three) (count_mul w cr cr four) sc
  obtain ⟨_,kf,_⟩ := am_total w (am_star_axis w (rc_self w ck)) F
  obtain ⟨_,cf,_⟩ := am_total w (am_star_axis w (ro_self w pc.1)) F
  have cv := thermal_le_scale w pc.1 (thermal_weak ef) (am_one_right w (ad_axis w cf)) cf
  have bound := thermal_le_add w (thermal_le_same w am_refl) cv zc
    (ad_right w (an_group w) sc sf cf kf)
  exact thermal_inside_le w bound (thermal_inside_product w kc loop
    (thermal_inside_count w kc loop ux ck) iF (roc_nonnegative w ck) kf)

#print axioms thermal_return_scale
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
