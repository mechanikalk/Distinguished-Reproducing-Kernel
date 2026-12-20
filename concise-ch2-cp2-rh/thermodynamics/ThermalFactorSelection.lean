import RHPolarSelection
import ThermalFactorReadings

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

/-- The datum supplies the common unit, measured ratios, two distinct
    shell rows and the exact test for all finite competing products.
    The count pair (3,1) occurs in every admitted relation. -/
theorem thermal_factor_selection (given : (∃ x y, Q x y) ∧
    (∀ x k t, Q k t ↔ ∃ o d z, Origin Q o ∧
      ActiveLink Q x k d o ∧ ActiveLink Q d o x z ∧ Q t z) ∧
    (∀ e x, Q e e → Contact.A Q e x → ∃ T, (SameViews Q T ∨ ∀ i j, ¬ T i j) ∧
      ∀ S, SameViews Q S → ∀ a, Contact.A Q e a →
        (S x a ↔ ReadThrough Q T (ReadThrough Q S T) e a))) :
    (∃ e, Q e e) ∧ ∀ e, Q e e → ∃ (o : X) (K L : X → X → X → Prop),
    Origin Q o ∧ rax_solution Q e K L ∧
    let result := ∃ r s, IntrinsicSum Q e e r ∧ IntrinsicSum Q r e s ∧
      (∀ a b d, rc_count Q e o a → rc_count Q e o b → ¬ SameRow Q b o →
        IntrinsicSum Q b b d → ro_less Q e o d a →
        ∃ T Y B Z x W p q A G N E U u v y₁ b₁ z₁ y₂ b₂ z₂ R S,
          am_mul Q e o a T b ∧ ro_positive Q e o T ∧
          ModeReading Q e o K L a b Y B Z ∧ ro_positive Q e o Z ∧
          ModeGeometry Q e o K L r s T x W p q A G N ∧ ro_less Q e o W x ∧
          IntrinsicSum Q x W E ∧ am_mul Q e o T E U ∧
          IntrinsicSum Q a a u ∧ IntrinsicSum Q a u v ∧
          ModeReading Q e o K L u b y₁ b₁ z₁ ∧ ModeReading Q e o K L v b y₂ b₂ z₂ ∧
          ro_positive Q e o z₁ ∧ ro_positive Q e o z₂ ∧
          am_mul Q e o R z₁ Z ∧ am_mul Q e o S z₂ Z ∧
          ShellProduct Q e o (fun i => SameRow Q i x ∨ SameRow Q i W) r R S ∧
          ∀ allow n, ShellProduct Q e o allow n R S ↔ SameRow Q n r ∧
            (∃ i, allow i ∧ SameRow Q i x) ∧ (∃ j, allow j ∧ SameRow Q j W)) ∧
      ∃ T Y B Z x W p q A G N E U u v y₁ b₁ z₁ y₂ b₂ z₂ R S,
        am_mul Q e o s T e ∧ ro_positive Q e o T ∧
        ModeReading Q e o K L s e Y B Z ∧ ro_positive Q e o Z ∧
        ModeGeometry Q e o K L r s T x W p q A G N ∧ ro_less Q e o W x ∧
        IntrinsicSum Q x W E ∧ am_mul Q e o T E U ∧
        IntrinsicSum Q s s u ∧ IntrinsicSum Q s u v ∧
        ModeReading Q e o K L u e y₁ b₁ z₁ ∧ ModeReading Q e o K L v e y₂ b₂ z₂ ∧
        ro_positive Q e o z₁ ∧ ro_positive Q e o z₂ ∧
        am_mul Q e o R z₁ Z ∧ am_mul Q e o S z₂ Z ∧
        ShellProduct Q e o (fun i => SameRow Q i x ∨ SameRow Q i W) r R S ∧
        ∀ allow n, ShellProduct Q e o allow n R S ↔ SameRow Q n r ∧
          (∃ i, allow i ∧ SameRow Q i x) ∧ (∃ j, allow j ∧ SameRow Q j W)
    result ∧ hs_member K L result := by
  obtain ⟨unit,all⟩ := polar_select given
  refine ⟨unit,?_⟩
  intro e ee
  obtain ⟨sol,_⟩ := all e ee
  obtain ⟨o,f,_,_,_,w,k',l'⟩ := au_criterion.mp (rax_solution_iff.mp sol)
  refine ⟨o,_,_,ra_origin w,sol,?_⟩
  intro result
  suffices out : result from ⟨out,(hs_member_rule sol _).mp out⟩
  have add := (an_group w).reversible.toProbeSum.total
  obtain ⟨r,two⟩ := add e e
  obtain ⟨s,three⟩ := add r e
  obtain ⟨k,five⟩ := add r s
  have one := count_one w
  exact ⟨r,s,two,three,
    fun _ _ _ ca cb nb bd low => thermal_factor_readings w k' l' two three five ca cb nb bd low,
    thermal_factor_readings w k' l' two three five (rc_succ (rc_succ one two) three)
      one (am_one_live w) two (roc_next w three)⟩

#print axioms thermal_factor_selection
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
