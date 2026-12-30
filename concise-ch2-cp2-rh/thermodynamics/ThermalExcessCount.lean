import ThermalScale

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State

variable {X : Type} {Q M D₀ P : X → X → Prop}
variable {e o f r s B x E y H Z a D J : X}

/-- Clear the measured ratio D Z = J in the excess above the half unit.
    The resulting test uses the counts alone and accepts exactly one row.
    The factor H can be tested without choosing a square root. -/
theorem thermal_excess_count (w : rw_marked Q e o f M D₀ P)
    (two : IntrinsicSum Q e e r)
    (half : am_mul Q e o r B e) (bx : IntrinsicSum Q B x E)
    (rx : am_mul Q e o r x y) (hz : am_mul Q e o H Z a)
    (sa : am_mul Q e o s a y) (pd : ro_positive Q e o D) (dj : am_mul Q e o D Z J) :
    ∀ V, (∃ f' u v t, am_mul Q e o r V f' ∧ am_mul Q e o D f' u ∧
      am_mul Q e o H J v ∧ am_mul Q e o s v t ∧ IntrinsicSum Q D t u) ↔ SameRow Q V E := by
  have pr := ro_rise w (ro_unit w).1 (ro_unit w) two
  obtain ⟨F,re,_⟩ := am_total w (ad_axis w rx) E
  obtain ⟨U,df,_⟩ := am_total w (ad_axis w dj) F
  obtain ⟨v,hj,_⟩ := am_total w (ad_axis w hz) J
  obtain ⟨t,sv,_⟩ := am_total w (ad_axis w sa) v
  have da := raq_cross w hz dj hj
  have dy := raq_cross w sa da sv
  have dt := ag_distrib w (ag_distrib w bx half rx re)
    (am_one_right w (ad_axis w dj)) dy df
  intro V
  constructor
  · rintro ⟨f',u,v',t',rv,du,hv,st,add⟩
    have tt := am_congr w st sv am_refl (am_congr w hv hj am_refl am_refl)
    have uu := (an_group w).single ((ag_rows w am_refl tt am_refl).mp add) dt
    exact (am_cancel w pr.2 rv re).mpr ((am_cancel w pd.2 du df).mpr uu)
  intro ve
  exact ⟨F,U,v,t,am_move w re am_refl (am_rev ve) am_refl,df,hj,sv,dt⟩

#print axioms thermal_excess_count
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
