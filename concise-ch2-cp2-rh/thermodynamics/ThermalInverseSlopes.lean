import ThermalMeanOrderPair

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

/-- The first positive gaps are squares. Reversing the sign
    of the numerator leaves the square unchanged. -/
theorem thermal_mean_first_inverse (w : rw_marked Q e o f M D P)
    (up : IntrinsicSum Q u p e) (pp : am_mul Q e o p p g)
    (ed : MeanStep Q e o u e d) : IntrinsicSum Q d d g := by
  obtain ⟨k,ek⟩ := (an_group w).reversible.onto e u
  have rp := ad_axis w pp
  have ru := az_diff_axis w rp am_unit (an_swap w up)
  have rk := az_diff_axis w am_unit ru ek
  have eo : IntrinsicSum Q e o e := (rc_add_zero w am_refl).mpr am_refl
  have pk := az_difference w up eo ek
  obtain ⟨i,kp,_⟩ := am_total w rk p
  obtain ⟨j,kk,_⟩ := am_total w rk k
  have ij := ag_distrib w pk kp kk (am_zero_right w rk)
  have ig := an_swap w (ag_distrib w pk pp (aq_comm w kp rp) (am_zero_right w rp))
  exact thermal_mean_first w ek (am_move w kk am_refl am_refl (an_unique w ij ig)) ed

/-- The first slope at a reciprocal lies strictly below the first
    slope at the original argument. -/
theorem thermal_inverse_slopes (w : rw_marked Q e o f M D P)
    (et : ro_less Q e o e t) (ue : ro_less Q e o u e) (ut : am_mul Q e o u t e)
    (ed : MeanStep Q e o u e d) (ea : MeanStep Q e o t e a) : ro_less Q e o d a := by
  obtain ⟨h,ph,eh⟩ := et
  obtain ⟨p,pp,up⟩ := ue
  have rh := am_star_axis w (ro_self w ph.1)
  have rp := am_star_axis w (ro_self w pp.1)
  have hp : am_mul Q e o h u p := by
    obtain ⟨i,ui,_⟩ := am_total w (ad_axis w ut) h
    have ip := (an_group w).cancel (ag_distrib w eh (am_one_right w (ad_axis w ut)) ui ut) up am_refl
    exact aq_comm w (am_move w ui am_refl am_refl ip) rh
  have lt := (ro_dilate w ph hp (am_one_right w rh)).mp ⟨p,pp,up⟩
  obtain ⟨b,hp',_⟩ := am_total w rh p
  obtain ⟨c,pc,_⟩ := am_total w rp p
  obtain ⟨g,hg,_⟩ := am_total w rh h
  have cg := ro_trans w ((ro_dilate w pp pc (aq_comm w hp' rp)).mp lt)
    ((ro_dilate w ph hp' hg).mp lt)
  obtain ⟨r,two⟩ := (an_group w).reversible.toProbeSum.total e e
  have pr := ro_rise w (ro_unit w).1 (ro_unit w) two
  exact (ro_dilate w pr ((ri_double w two).mpr (thermal_mean_first_inverse w up pc ed))
    ((ri_double w two).mpr (thermal_mean_first w eh hg ea))).mpr cg

#print axioms thermal_mean_first_inverse
#print axioms thermal_inverse_slopes
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
