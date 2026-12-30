import ThermalSlopeTurn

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

/-- The sign of the change is forced at every recovered count.
    Compare twice the slope to the current power times the first square. -/
theorem thermal_slope_gap (w : rw_marked Q e o f M D P)
    (px : ro_positive Q e o x) (eh : IntrinsicSum Q e h x)
    (hh : am_mul Q e o h h g) (pg : ro_positive Q e o g)
    (my : rpow_at Q e o x m y) (pm : ro_positive Q e o m)
    (md : MeanStep Q e o x m d) (dd : IntrinsicSum Q d d u)
    (gy : am_mul Q e o g y z) :
    (ro_less Q e o e x → ro_less Q e o u z) ∧
    (ro_less Q e o x e → ro_less Q e o z u) := by
  refine rpow_induct my (fun i a => ro_positive Q e o i →
    ∀ d u z, MeanStep Q e o x i d → IntrinsicSum Q d d u → am_mul Q e o g a z →
      (ro_less Q e o e x → ro_less Q e o u z) ∧
      (ro_less Q e o x e → ro_less Q e o z u)) ?_ ?_ pm d u z md dd gy
  · exact fun _ _ io _ pp => False.elim (pp.2 io)
  intro i s a b ia ih is' xb ps f' v Z sf ff gb
  have rx := ia.1
  have rg := ad_axis w gb
  rcases ro_cases w i with io | ni
  · have se := am_rev ((rc_add_zero w io).mp (an_swap w is'))
    have bx := rpow_congr w ((rpow_step w ia is').mpr xb) (rpow_one w rx) am_refl se
    obtain ⟨f₁,_,ef⟩ := thermal_mean_step w rx (count_one w) (ro_unit w)
    have same := thermal_mean_step_same w ps se sf ef
    have vg := (an_group w).single ((ag_rows w same same am_refl).mp ff)
      (thermal_mean_first w eh hh ef)
    have gx := am_move w gb am_refl bx am_refl
    have ge := am_move w (am_one_right w rg) am_refl am_refl (am_rev vg)
    exact ⟨(ro_dilate w pg ge gx).mp,(ro_dilate w pg gx ge).mp⟩
  have pi' : ro_positive Q e o i := ⟨roc_nonnegative w (rpow_count ia),ni⟩
  obtain ⟨d',_,id'⟩ := thermal_mean_step w rx (rpow_count ia) pi'
  obtain ⟨u',du⟩ := (an_group w).reversible.toProbeSum.total d' d'
  obtain ⟨z',ga,_⟩ := am_total w rg a
  have prev := ih pi' d' u' z' id' du ga
  have turn := thermal_slope_turn w eh hh pi' is' id' sf ia ga du ff
  have pz := ro_times w pg (rpow_positive w px ia) ga
  have xz := raq_cross w ga xb gb
  have ze := am_one_right w (ad_axis w (aq_comm w xz (am_closed w ga (rpow_axis w ia))))
  have zx := aq_comm w xz (am_closed w ga (rpow_axis w ia))
  exact ⟨fun ex => ro_trans w (turn.1 (prev.1 ex)).2 ((ro_dilate w pz ze zx).mp ex),
    fun xe => ro_trans w ((ro_dilate w pz zx ze).mp xe) (turn.2 (prev.2 xe)).2⟩

theorem thermal_slope_adjacent (w : rw_marked Q e o f M D P)
    (px : ro_positive Q e o x) (eh : IntrinsicSum Q e h x)
    (hh : am_mul Q e o h h g) (pg : ro_positive Q e o g)
    (cm : rc_count Q e o m) (pm : ro_positive Q e o m) (ms : IntrinsicSum Q m e s)
    (md : MeanStep Q e o x m d) (sa : MeanStep Q e o x s a) :
    (ro_less Q e o e x → ro_less Q e o d a) ∧
    (ro_less Q e o x e → ro_less Q e o a d) := by
  obtain ⟨y,_,my,_⟩ := rpow_total w (am_star_axis w (ro_self w px.1)) cm
  obtain ⟨z,gy,_⟩ := am_total w (am_star_axis w (ro_self w pg.1)) y
  obtain ⟨u,dd⟩ := (an_group w).reversible.toProbeSum.total d d
  obtain ⟨v,aa⟩ := (an_group w).reversible.toProbeSum.total a a
  have turn := thermal_slope_turn w eh hh pm ms md sa my gy dd aa
  have gap := thermal_slope_gap w px eh hh pg my pm md dd gy
  exact ⟨fun ex => (turn.1 (gap.1 ex)).1,fun xe => (turn.2 (gap.2 xe)).1⟩

#print axioms thermal_slope_gap
#print axioms thermal_slope_adjacent
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
