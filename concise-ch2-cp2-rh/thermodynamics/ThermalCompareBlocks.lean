import ThermalInverseSlopes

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

/-- A block at the reciprocal and a block of the same positive
    length at the original argument. The starting counts may differ. -/
theorem thermal_compare_blocks (w : rw_marked Q e o f M D P)
    (pt : ro_positive Q e o t) (pu : ro_positive Q e o u)
    (et : ro_less Q e o e t) (ue : ro_less Q e o u e) (ut : am_mul Q e o u t e)
    (pj : ro_positive Q e o j) (pk : ro_positive Q e o k)
    (cn : rc_count Q e o n) (pn : ro_positive Q e o n)
    (jn : IntrinsicSum Q j n m) (kn : IntrinsicSum Q k n l)
    (ja : CountMean Q e o t j a) (mb : CountMean Q e o t m b)
    (kc : CountMean Q e o u k c) (ld : CountMean Q e o u l d)
    (av : IntrinsicSum Q a v b) (cz : IntrinsicSum Q c z d) :
    ro_less Q e o z v := by
  have nt : ¬ SameRow Q t e := fun te => ro_strict w et (am_rev te)
  have nu := ro_strict w ue
  have rt := am_star_axis w (ro_self w pt.1)
  have ru := ad_axis w ut
  have cj : rc_count Q e o j := by
    obtain ⟨_,_,pow,_⟩ := ja
    exact rpow_count pow
  have ck : rc_count Q e o k := by
    obtain ⟨_,_,pow,_⟩ := kc
    exact rpow_count pow
  obtain ⟨h,_,eh⟩ := thermal_mean_step w rt (count_one w) (ro_unit w)
  obtain ⟨i,_,ei⟩ := thermal_mean_step w ru (count_one w) (ro_unit w)
  obtain ⟨f₁,_,jf⟩ := thermal_mean_step w rt cj pj
  obtain ⟨f₂,_,mf⟩ := thermal_mean_step w rt (count_add w cj cn jn) (ro_rise w pj.1 pn jn)
  obtain ⟨g₁,_,kg⟩ := thermal_mean_step w ru ck pk
  obtain ⟨g₂,_,lg⟩ := thermal_mean_step w ru (count_add w ck cn kn) (ro_rise w pk.1 pn kn)
  have ih' := thermal_inverse_slopes w et ue ut ei eh
  have gi := (thermal_slope_unit w pu nu ck pk ei kg).2 ue
  have hf := (thermal_slope_unit w pt nt cj pj eh jf).1 et
  have gf := thermal_le_lt w gi (thermal_strict_weak w ih' hf)
  have rn := am_star_axis w (ro_self w pn.1)
  obtain ⟨p,np,_⟩ := am_total w rn f₁
  obtain ⟨q,nq,_⟩ := am_total w rn f₂
  obtain ⟨r,nr,_⟩ := am_total w rn g₁
  obtain ⟨s,ns,_⟩ := am_total w rn g₂
  have pv := ((thermal_mean_block w pt nt cj pj ja jf cn jn mb mf av np nq).1 et).2.1
  have zr := ((thermal_mean_block w pu nu ck pk kc kg cn kn ld lg cz nr ns).2 ue).2
  exact thermal_le_lt w zr (thermal_strict_weak w ((ro_dilate w pn nr np).mp gf) pv)

/-- Even the two starting means have a strictly positive sum,
    since t-1 exceeds 1-u and both means rise with count. -/
theorem thermal_compare_starts (w : rw_marked Q e o f M D P)
    (pt : ro_positive Q e o t) (pu : ro_positive Q e o u)
    (et : ro_less Q e o e t) (ue : ro_less Q e o u e) (ut : am_mul Q e o u t e)
    (pj : ro_positive Q e o j) (pl : ro_positive Q e o l)
    (ja : CountMean Q e o t j a) (ld : CountMean Q e o u l d)
    (ad : IntrinsicSum Q a d z) : ro_positive Q e o z := by
  have nt : ¬ SameRow Q t e := fun te => ro_strict w et (am_rev te)
  obtain ⟨h,ph,eh⟩ := et
  obtain ⟨b,eb⟩ := (an_group w).reversible.onto e u
  obtain ⟨p,up,_⟩ := am_total w (ad_axis w ut) h
  have ep := ag_distrib w eh (am_one_right w (ad_axis w ut)) up ut
  have eo : IntrinsicSum Q e o e := (rc_add_zero w am_refl).mpr am_refl
  have pb := az_difference w ep eo eb
  have rh := am_star_axis w (ro_self w ph.1)
  have lt := (ro_dilate w ph (aq_comm w up rh) (am_one_right w rh)).mp ue
  obtain ⟨v,hb⟩ := (an_group w).reversible.toProbeSum.total h b
  have ov := (thermal_translate w (an_swap w pb) (an_swap w hb)).mp lt
  have ha := thermal_mean_floor w pt nt eh pj ja
  have bd := thermal_mean_floor w pu (ro_strict w ue) eb pl ld
  exact (ro_pos_iff w).mpr (thermal_strict_weak w ov (thermal_le_add w ha bd hb ad))

#print axioms thermal_compare_blocks
#print axioms thermal_compare_starts
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
