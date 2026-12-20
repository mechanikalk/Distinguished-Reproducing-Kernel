import ThermalMeanRecurrence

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
variable {e o f a b c d h i j k l m n p q r s t u v x y z : X}

variable {g A B C E F G H I J N R S T U V W Y Z : X}

variable {L₁ L₂ X₁ X₂ A₁ A₂ B₁ B₂ C₁ C₂ G₁ G₂ U₁ U₂ Z₁ Z₂ : X}

/-- Comparing consecutive slopes requires only two translations
    and two positive dilations of the common recurrence. -/
theorem thermal_slope_between (w : rw_marked Q e o f M D P)
    (pm : ro_positive Q e o m) (ms : IntrinsicSum Q m e s) (st : IntrinsicSum Q s e t)
    (mp : am_mul Q e o m d p) (tq : am_mul Q e o t a q)
    (pz : IntrinsicSum Q p z q) (dd : IntrinsicSum Q d d u) (aa : IntrinsicSum Q a a v) :
    (ro_less Q e o u z → ro_less Q e o d a ∧ ro_less Q e o v z) ∧
    (ro_less Q e o z u → ro_less Q e o a d ∧ ro_less Q e o z v) := by
  have laws := an_group w
  obtain ⟨r,two⟩ := laws.reversible.toProbeSum.total e e
  have mr := az_rotate w ms two st
  have pt := ro_rise w (ro_rise w pm.1 (ro_unit w) ms).1 (ro_unit w) st
  obtain ⟨b,td,_⟩ := am_total w (ad_axis w tq) d
  obtain ⟨c,ma,_⟩ := am_total w (ad_axis w mp) a
  have pu := ad_right w laws mr mp ((ri_double w two).mpr dd) td
  have cv := ad_right w laws mr ma ((ri_double w two).mpr aa) tq
  constructor
  · intro uz
    have da := (ro_dilate w pt td tq).mpr ((thermal_translate w pu pz).mp uz)
    have pc := (ro_dilate w pm mp ma).mp da
    obtain ⟨b',pv⟩ := laws.reversible.toProbeSum.total p v
    exact ⟨da,(thermal_translate w pv pz).mpr
      ((thermal_translate w (an_swap w pv) (an_swap w cv)).mp pc)⟩
  intro zu
  have ad := (ro_dilate w pt tq td).mpr ((thermal_translate w pz pu).mp zu)
  have cp := (ro_dilate w pm ma mp).mp ad
  obtain ⟨b',pv⟩ := laws.reversible.toProbeSum.total p v
  exact ⟨ad,(thermal_translate w pz pv).mpr
    ((thermal_translate w (an_swap w cv) (an_swap w pv)).mp cp)⟩

theorem thermal_slope_turn (w : rw_marked Q e o f M D P)
    (eh : IntrinsicSum Q e h x) (hh : am_mul Q e o h h g)
    (pm : ro_positive Q e o m) (ms : IntrinsicSum Q m e s)
    (md : MeanStep Q e o x m d) (sa : MeanStep Q e o x s a)
    (my : rpow_at Q e o x m y) (gy : am_mul Q e o g y z)
    (dd : IntrinsicSum Q d d u) (aa : IntrinsicSum Q a a v) :
    (ro_less Q e o u z → ro_less Q e o d a ∧ ro_less Q e o v z) ∧
    (ro_less Q e o z u → ro_less Q e o a d ∧ ro_less Q e o z v) := by
  obtain ⟨t,st⟩ := (an_group w).reversible.toProbeSum.total s e
  have rm := am_star_axis w (ro_self w pm.1)
  have rt := an_sum_axis w (an_sum_axis w rm am_unit ms) am_unit st
  obtain ⟨p,mp,_⟩ := am_total w rm d
  obtain ⟨q,tq,_⟩ := am_total w rt a
  have pz := thermal_mean_recurrence w eh hh pm ms md sa my gy mp st tq
  exact thermal_slope_between w pm ms st mp tq pz dd aa

#print axioms thermal_slope_between
#print axioms thermal_slope_turn
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
