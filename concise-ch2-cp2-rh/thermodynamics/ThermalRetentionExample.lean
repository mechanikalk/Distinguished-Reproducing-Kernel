import ThermalRetentionGrowth
import RHPolarSelection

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

/-- No symmetry of either face can send an old row to a point
    strictly outside the old peak. -/
theorem thermal_beyond_action (w : rw_marked Q e o f M D P)
    (k' : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (l' : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (sol : rax_solution Q e K L) {U' : X → Prop} (peak : RadiusPeak Q e o U' x r)
    (yy : ap_value Q e o y y s) (rs : ro_less Q e o r s)
    {R' : X → X → Prop} (act : TableAction K R' ∨ TableAction L R') :
    ∀ z, U' z → ¬ R' z y := by
  have g : TableAction K R' := act.elim (fun h => h) ((hs_same_group sol _).2.mpr)
  intro z sz zy
  obtain ⟨t,zz,_⟩ := ap_total w z z
  have ty := (hs_action_linear w k' l' g).1 zy zy zz
  exact ro_strict w (thermal_le_lt w (peak.2.2 z t sz zz) rs) (ap_unique w ty yy)

/-- Actual first and second observations from the blank. The entire
    second collection attains its maximum at the cube of the doubled
    unit, which also occurs in the matched partner table. -/
theorem thermal_retention_example (w : rw_marked Q e o f M D P)
    (k' : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (l' : ∀ x y z, L x y z ↔ ac_partner Q e o x y z) :
    let U' := RetainedRows Q e o K L (SameRow Q o)
    let V' := RetainedRows Q e o K L U'
    K o o e ∧ RadiusPeak Q e o U' e e ∧
    ∃ d s h c, K e e d ∧ (∃ u, MatchedRows Q e o K L U' u ∧ L u u d) ∧
      IntrinsicSum Q e e h ∧ am_mul Q e o h h c ∧ am_mul Q e o h c d ∧
      am_mul Q e o d d s ∧ ro_less Q e o e s ∧ RadiusPeak Q e o V' d s ∧
      ∀ z, U' z → ¬ SameRow Q d z := by
  intro U' V'
  have initial : RadiusPeak Q e o (SameRow Q o) o o := by
    refine ⟨am_refl,ap_zero w o,?_⟩
    intro y t oy yy
    exact thermal_le_same w (ap_unique w yy (ap_compat w (ap_zero w o) oy oy am_refl))
  have oe := (k' o o e).mpr (ac_unit w (ap_zero w o)).1
  obtain ⟨a,t,_,_,oa,_,_,_,_,_,_,_,top,_⟩ := thermal_retained_peak w k' l' initial
  have ae := (compact_entries w k').2.1 _ _ _ _ oa oe
  have ee := norm_pair_axis w (p:=e) (n:=e) ⟨e,am_star_one,am_one_left⟩
  have te := ap_unique w (ap_compat w top.2.1 ae ae am_refl) ee
  have unit : RadiusPeak Q e o U' e e := by
    refine ⟨.inr (.inl ⟨o,o,am_refl,am_refl,oe⟩),ee,?_⟩
    exact fun y b sy yy => thermal_le_trans w (top.2.2 y b sy yy) (thermal_le_same w te)
  obtain ⟨d,s,h,c,ed,mate,two,hh,hc,dd,gt,_,next,newRow,_⟩ :=
    thermal_retained_peak w k' l' unit
  exact ⟨oe,unit,d,s,h,c,ed,mate,two,hh,hc,dd,gt,next,newRow⟩

#print axioms thermal_beyond_action
#print axioms thermal_retention_example
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
