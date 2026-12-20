import ThermalBand
import ThermalDifference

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

/-- Repeat the measured interval of one cell at exactly the count
    that produced the power. Both endpoints are recovered products. -/
theorem thermal_repeated_band (w : rw_marked Q e o f M D P)
    (cell : RadialCell Q e o h q r) (pow : rpow_at Q e o h k H) :
    ∃ l u, am_mul Q e o k q l ∧ am_mul Q e o k r u ∧ RadialBand Q e o H l u := by
  refine rpow_induct pow (fun i x => ∃ l u, am_mul Q e o i q l ∧
    am_mul Q e o i r u ∧ RadialBand Q e o x l u) ?_ ?_
  · intro i x io xe
    have eo : IntrinsicSum Q e o e := (rc_add_zero w am_refl).mpr am_refl
    have unit : RadialCell Q e o x o o := (thermal_cell_iff w).mpr
      ⟨(ag_rows w am_refl am_refl (am_rev xe)).mp eo,ro_zero,e,
        am_move w am_one_left (am_rev xe) am_refl am_refl,an_swap w eo⟩
    exact ⟨o,o,am_move w am_zero_left (am_rev io) am_refl am_refl,
      am_move w am_zero_left (am_rev io) am_refl am_refl,thermal_band_point w unit⟩
  rintro i j x y ix ⟨a,b,ia,ib,band⟩ ij hx
  have rj := am_star_axis w (rc_self w (rc_succ (rpow_count ix) ij))
  obtain ⟨l,jl,_⟩ := am_total w rj q
  obtain ⟨u,ju,_⟩ := am_total w rj r
  exact ⟨l,u,jl,ju,thermal_band_join (thermal_band_point w cell) band hx
    (ad_right w (an_group w) (an_swap w ij) am_one_left ia jl)
    (ad_right w (an_group w) (an_swap w ij) am_one_left ib ju)⟩

/-- The two endpoints of the cell differ by one count for the
    question of whether any count multiple exceeds the unit. -/
theorem thermal_quadrance_step (w : rw_marked Q e o f M D P)
    (cell : RadialCell Q e o h q r) (cn : rc_count Q e o n)
    (nr : am_mul Q e o n r j) (en : ro_less Q e o e j) :
    ∃ i b, rc_count Q e o i ∧ am_mul Q e o i q b ∧ ro_less Q e o e b := by
  obtain ⟨ph,_,_,er,hq,_⟩ := thermal_cell_read w cell
  obtain ⟨i,ni⟩ := (an_group w).reversible.toProbeSum.total n e
  have ci := rc_succ cn ni
  obtain ⟨b,ib,_⟩ := am_total w (am_star_axis w (rc_self w ci)) q
  obtain ⟨v,ir,_⟩ := am_total w (ad_axis w ib) r
  have jr := ad_right w (an_group w) ni nr am_one_left ir
  have hv := raq_cross w ib hq ir
  exact ⟨i,b,ci,ib,(ro_dilate w ph (am_one_right w (ad_axis w hq)) hv).mpr
    ((thermal_translate w (an_swap w er) (an_swap w jr)).mp en)⟩

#print axioms thermal_repeated_band
#print axioms thermal_quadrance_step
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
