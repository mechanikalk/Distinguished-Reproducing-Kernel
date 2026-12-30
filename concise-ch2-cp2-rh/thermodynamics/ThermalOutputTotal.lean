import RHPolarSelection
import ThermalTotalFamily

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

/-- The output total, with precision for arbitrary positive scalars.
    No fixed sequence, count cofinality or scalar completion is used. -/
theorem thermal_output_total (given : (∃ x y, Q x y) ∧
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
        ∃ Y B Z G W, ModeReading Q e o K L a b Y B Z ∧
          (∃ r s g, IntrinsicSum Q e e r ∧ IntrinsicSum Q r e s ∧ IntrinsicSum Q e g o ∧
            am_mul Q e o s G g ∧ am_mul Q e o r W g) ∧
          IntrinsicSum Q Z B Y ∧ ro_positive Q e o Z ∧
          ChannelCoverage Q e o K L a b (TotalReport Q e o Y B) ∧
          ChannelComposition Q e o K L a b (TotalReport Q e o Y B) ∧
          ChannelWindow Q e o K L a b G W (TotalReport Q e o Y B) ∧
          ((∀ A, EmittedLoss Q e o K L a b (TotalReport Q e o Y B) A → ro_less Q e o A Z) ∧
          (∀ h, ro_positive Q e o h → ∃ A d, EmittedLoss Q e o K L a b (TotalReport Q e o Y B) A ∧
            IntrinsicSum Q A d Z ∧ ro_positive Q e o d ∧ ro_less Q e o d h) ∧
          ∀ c, (∀ A, EmittedLoss Q e o K L a b (TotalReport Q e o Y B) A → RadialLe Q e o A c) ↔ RadialLe Q e o Z c) ∧
          ∀ T : X → X → X → X → Prop, ChannelCoverage Q e o K L a b T →
            ChannelComposition Q e o K L a b T → ChannelWindow Q e o K L a b G W T →
            (∀ A, EmittedLoss Q e o K L a b T A → ro_less Q e o A Z) ∧
            (∀ h, ro_positive Q e o h → ∃ A d, EmittedLoss Q e o K L a b T A ∧
              IntrinsicSum Q A d Z ∧ ro_positive Q e o d ∧ ro_less Q e o d h) ∧
            ∀ c, (∀ A, EmittedLoss Q e o K L a b T A → RadialLe Q e o A c) ↔ RadialLe Q e o Z c) ∧
      ∃ Y B Z G W, ModeReading Q e o K L s e Y B Z ∧
        (∃ r s g, IntrinsicSum Q e e r ∧ IntrinsicSum Q r e s ∧ IntrinsicSum Q e g o ∧
          am_mul Q e o s G g ∧ am_mul Q e o r W g) ∧
        IntrinsicSum Q Z B Y ∧ ro_positive Q e o Z ∧
        ChannelCoverage Q e o K L s e (TotalReport Q e o Y B) ∧
        ChannelComposition Q e o K L s e (TotalReport Q e o Y B) ∧
        ChannelWindow Q e o K L s e G W (TotalReport Q e o Y B) ∧
        ((∀ A, EmittedLoss Q e o K L s e (TotalReport Q e o Y B) A → ro_less Q e o A Z) ∧
        (∀ h, ro_positive Q e o h → ∃ A d, EmittedLoss Q e o K L s e (TotalReport Q e o Y B) A ∧
          IntrinsicSum Q A d Z ∧ ro_positive Q e o d ∧ ro_less Q e o d h) ∧
        ∀ c, (∀ A, EmittedLoss Q e o K L s e (TotalReport Q e o Y B) A → RadialLe Q e o A c) ↔ RadialLe Q e o Z c) ∧
        ∀ T : X → X → X → X → Prop, ChannelCoverage Q e o K L s e T →
          ChannelComposition Q e o K L s e T → ChannelWindow Q e o K L s e G W T →
          (∀ A, EmittedLoss Q e o K L s e T A → ro_less Q e o A Z) ∧
          (∀ h, ro_positive Q e o h → ∃ A d, EmittedLoss Q e o K L s e T A ∧
            IntrinsicSum Q A d Z ∧ ro_positive Q e o d ∧ ro_less Q e o d h) ∧
          ∀ c, (∀ A, EmittedLoss Q e o K L s e T A → RadialLe Q e o A c) ↔ RadialLe Q e o Z c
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
  have one := count_one w
  exact ⟨r,s,two,three,
    fun _ _ _ ca cb nb bd low => thermal_total_family w k' l' ca cb nb bd low,
    thermal_total_family w k' l' (rc_succ (rc_succ one two) three)
      one (am_one_live w) two (roc_next w three)⟩

#print axioms thermal_output_total
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
