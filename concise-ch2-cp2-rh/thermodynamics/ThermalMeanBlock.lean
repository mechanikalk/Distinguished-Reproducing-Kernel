import ThermalSlopeGap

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

/-- A finite block of consecutive differences. Above one its sum
    is at least the length times the initial slope and strictly below
    the length times the following slope. Below one the initial slope
    gives the upper comparison. -/
theorem thermal_mean_block (w : rw_marked Q e o f M D P)
    (px : ro_positive Q e o x) (nx : ¬ SameRow Q x e)
    (cm : rc_count Q e o m) (pm : ro_positive Q e o m)
    (ma : CountMean Q e o x m a) (md : MeanStep Q e o x m d)
    (cn : rc_count Q e o n) (ml : IntrinsicSum Q m n l)
    (lb : CountMean Q e o x l b) (lu : MeanStep Q e o x l u)
    (av : IntrinsicSum Q a v b) (np : am_mul Q e o n d p) (nq : am_mul Q e o n u q) :
    (ro_less Q e o e x → RadialLe Q e o d u ∧ RadialLe Q e o p v ∧
      RadialLe Q e o v q ∧ (¬ SameRow Q n o → ro_less Q e o v q)) ∧
    (ro_less Q e o x e → RadialLe Q e o u d ∧ RadialLe Q e o v p) := by
  have law := an_group w
  have rx := am_star_axis w (ro_self w px.1)
  obtain ⟨h,eh⟩ := law.reversible.onto e x
  have rh := az_diff_axis w am_unit rx eh
  obtain ⟨g,hh,_⟩ := am_total w rh h
  have nh : ¬ SameRow Q h o := fun zero => nx (am_rev ((rc_add_zero w zero).mp eh))
  have sh := ro_difference w (ro_self w (ro_unit w).1) (ro_self w px.1) eh
  have pg : ro_positive Q e o g := ⟨ro_diag w (hs_pair_product w sh hh),
    fun zero => ((am_zero w hh).mp zero).elim nh nh⟩
  have weak : ∀ {i j}, ro_less Q e o i j → RadialLe Q e o i j := by
    rintro _ _ ⟨z,pz,iz⟩
    exact ⟨z,pz.1,iz⟩
  refine rc_induct cn (fun i => ∀ s B U V P' Y, IntrinsicSum Q m i s →
    CountMean Q e o x s B → MeanStep Q e o x s U → IntrinsicSum Q a V B →
    am_mul Q e o i d P' → am_mul Q e o i U Y →
    (ro_less Q e o e x → RadialLe Q e o d U ∧ RadialLe Q e o P' V ∧
      RadialLe Q e o V Y ∧ (¬ SameRow Q i o → ro_less Q e o V Y)) ∧
    (ro_less Q e o x e → RadialLe Q e o U d ∧ RadialLe Q e o V P')) ?_ ?_
      l b u v p q ml lb lu av np nq
  · intro i io s B U V P' Y mi sb su aV ip iy
    have ms := (rc_add_zero w io).mp mi
    have du := thermal_mean_step_same w pm ms md su
    have ab := thermal_mean_same w pm ms ma sb
    have vo := law.cancel aV ((rc_add_zero w am_refl).mpr ab) am_refl
    have pv := am_trans ((am_zero w ip).mpr (.inl io)) (am_rev vo)
    have vy := am_trans vo (am_rev ((am_zero w iy).mpr (.inl io)))
    exact ⟨fun _ => ⟨thermal_le_same w du,thermal_le_same w pv,thermal_le_same w vy,
      fun ni => False.elim (ni io)⟩,fun _ => ⟨thermal_le_same w (am_rev du),
      thermal_le_same w (am_rev pv)⟩⟩
  intro i j ci ih ij s B U V P' Y mj sb su aV jp jy
  obtain ⟨t,mi⟩ := law.reversible.toProbeSum.total m i
  have ts := thermal_regroup w mi ij mj
  have ct := count_add w cm ci mi
  have pt := ro_rise w (roc_nonnegative w ci) pm (an_swap w mi)
  obtain ⟨c,_,tc⟩ := thermal_count_mean w rx ct pt
  obtain ⟨v',ac⟩ := law.reversible.onto a c
  obtain ⟨z,cz⟩ := law.reversible.onto c B
  have tz : MeanStep Q e o x t z := ⟨s,c,B,ts,tc,sb,cz⟩
  have vz := an_swap w (az_difference w cz aV ac)
  have ri := am_star_axis w (rc_self w ci)
  obtain ⟨p',ip,_⟩ := am_total w ri d
  obtain ⟨q',iq,_⟩ := am_total w ri z
  obtain ⟨Z,jz,_⟩ := am_total w (ad_axis w jy) z
  have pd := ad_right w law ij ip am_one_left jp
  have qz := ad_right w law ij iq am_one_left jz
  have prev := ih t c z v' p' q' mi tc tz ac ip iq
  have turn := thermal_slope_adjacent w px eh hh pg ct pt ts tz su
  constructor
  · intro ex
    obtain ⟨dz,pv,vq,_⟩ := prev.1 ex
    have zu := turn.1 ex
    have pj := ro_rise w (roc_nonnegative w ci) (ro_unit w) ij
    have zy := (ro_dilate w pj jz jy).mp zu
    have vy := thermal_le_lt w (thermal_le_add w vq (thermal_le_same w am_refl) vz qz) zy
    exact ⟨thermal_le_trans w dz (weak zu),thermal_le_add w pv dz pd vz,weak vy,fun _ => vy⟩
  intro xe
  obtain ⟨zd,vp⟩ := prev.2 xe
  exact ⟨thermal_le_trans w (weak (turn.2 xe)) zd,thermal_le_add w vp zd vz pd⟩

#print axioms thermal_mean_block
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
