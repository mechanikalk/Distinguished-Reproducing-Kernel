import ThermalOutputFrame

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

/-- Reproduction of the unit and monotonicity of taking cell images
    give inclusion at every depth, before using any retention theorem. -/
theorem thermal_output_keep (w : rw_marked Q e o f M D P) (ee : Q e e)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    {U' : X → Prop} (run : OutputAfter Q e o K L n U') :
    (∀ z, SameRow Q e z → U' z) ∧ (∀ z, U' z → CellOutputs Q e o K L U' z) := by
  refine run (fun _ V' => (∀ z, SameRow Q e z → V' z) ∧
    ∀ z, V' z → CellOutputs Q e o K L V' z) ?_ ?_
  · exact fun _ _ => ⟨fun _ h => h,(thermal_output_seed w ee kc lp).1⟩
  rintro i j V' ⟨start,keep⟩ _
  exact ⟨fun z hz => keep z (start z hz),thermal_output_map Q e o K L keep⟩

/-- Each largest radius supplies a fresh common diagonal. The old
    rows have no role in bounding the new cells. -/
theorem thermal_output_peak (w : rw_marked Q e o f M D P) (ee : Q e e)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    {U' : X → Prop} (peak : RadiusPeak Q e o U' x r) :
    ∃ d s h, K x x d ∧ (∃ u, MatchedRows Q e o K L U' u ∧ L u u d) ∧
      IntrinsicSum Q e r h ∧ hs_cube Q e o h d ∧ am_mul Q e o d d s ∧
      RadiusPeak Q e o (CellOutputs Q e o K L U') d s ∧ ro_less Q e o r s ∧
      ∀ z, U' z → ¬ SameRow Q d z := by
  obtain ⟨d,xd,pd⟩ := (compact_entries w kc).2.2 x
  obtain ⟨h,hx,c,hh,hc⟩ := (hs_compact w).mp ((kc _ _ _).mp xd)
  have er := (shell_equations (m:=o) w peak.2.1).1.mp hx
  obtain ⟨s,_,ds,rs,_⟩ := thermal_radius_step w peak.2.1 er hh hc
  obtain ⟨p,dp,_⟩ := am_total w (am_star_axis w (ro_self w pd.1)) d
  have dd := am_move w dp am_refl am_refl
    (ap_unique w (norm_pair_axis w ⟨d,ro_self w pd.1,dp⟩) ds)
  have cells := thermal_paired_cells w kc lp peak xd pd dd
  refine ⟨d,s,h,xd,thermal_matched_row w kc lp peak.1 xd,er,⟨c,hh,hc⟩,dd,
    ⟨.inl ⟨x,x,peak.1,peak.1,xd⟩,ds,?_⟩,rs,?_⟩
  · rintro a t (⟨u,v,su,sv,hit⟩|⟨u,v,su,sv,hit⟩|⟨u,v,_,_,uv,hit⟩) aa
    · exact (cells u v a t (.inl ⟨su,sv,hit⟩) aa).1
    · exact (cells u v a t (.inr ⟨su,sv,hit⟩) aa).1
    have ao := ((ac_partner_zero w ((lp _ _ _).mp hit)).1 ee).mpr uv
    have to := (ah_anisotropic w aa).mpr ao
    exact thermal_le_trans w (thermal_le_same w to)
      ⟨s,ro_diag w ds,an_swap w ((rc_add_zero w am_refl).mpr am_refl)⟩
  intro z sz dz
  exact ro_strict w (thermal_le_lt w (peak.2.2 z s sz (ap_compat w ds dz dz am_refl)) rs) am_refl

theorem thermal_output_maximum (w : rw_marked Q e o f M D P) (ee : Q e e)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    {U' : X → Prop} (run : OutputAfter Q e o K L n U') :
    ∃ x r, RadiusPeak Q e o U' x r := by
  refine run (fun _ V' => ∃ x r, RadiusPeak Q e o V' x r) ?_ ?_
  · intro i iz
    have unit := ap_scalar w am_unit
    refine ⟨e,e,am_refl,unit,?_⟩
    intro y t ey yy
    exact thermal_le_same w (ap_unique w yy (ap_compat w unit ey ey am_refl))
  rintro _ _ _ ⟨_,_,top⟩ _
  obtain ⟨d,s,_,_,_,_,_,_,peak,_⟩ := thermal_output_peak w ee kc lp top
  exact ⟨d,s,peak⟩

#print axioms thermal_output_keep
#print axioms thermal_output_peak
#print axioms thermal_output_maximum
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
