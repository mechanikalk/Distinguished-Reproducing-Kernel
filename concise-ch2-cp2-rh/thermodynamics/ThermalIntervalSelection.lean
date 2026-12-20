import RHPolarSelection
import ThermalReportFamily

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

/-- At every admissible unit the same raw weight and recovered
    amplitude select both channel readings by composition and the
    upper comparison together. Each test has a counterexample to
    the other. Counts (3,1) are supplied inside the same relation. -/
theorem thermal_interval_selection (given : (∃ x y, Q x y) ∧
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
        ∃ Z U N G W, ModeReading Q e o K L a b Z U N ∧
          (∃ r s g, IntrinsicSum Q e e r ∧ IntrinsicSum Q r e s ∧ IntrinsicSum Q e g o ∧
            am_mul Q e o s G g ∧ am_mul Q e o r W g) ∧
          ro_positive Q e o Z ∧ ro_positive Q e o U ∧ UpperTest Q e o K L a b G W Z U ∧
          (∀ Y B, UpperTest Q e o K L a b G W Y B ↔ SameRow Q Y Z ∧ SameRow Q B U) ∧
          (∀ x, ∃ y q R S V, WeightedStep Q e o K L a b x y q R S V) ∧
          ChannelCoverage Q e o K L a b (TotalReport Q e o Z U) ∧
          ChannelComposition Q e o K L a b (TotalReport Q e o Z U) ∧
          ChannelWindow Q e o K L a b G W (TotalReport Q e o Z U) ∧
          (∀ T : X → X → X → X → Prop, ChannelCoverage Q e o K L a b T →
            (ChannelComposition Q e o K L a b T ∧ ChannelWindow Q e o K L a b G W T ↔
              ReportsFrom Q e o K L a b Z U T)) ∧
          ChannelCoverage Q e o K L a b (TotalReport Q e o o o) ∧
          ChannelComposition Q e o K L a b (TotalReport Q e o o o) ∧
          ¬ ChannelWindow Q e o K L a b G W (TotalReport Q e o o o) ∧
          ∃ T : X → X → X → X → Prop, ChannelCoverage Q e o K L a b T ∧
            ChannelWindow Q e o K L a b G W T ∧ ¬ ChannelComposition Q e o K L a b T) ∧
      ∃ Z U N G W, ModeReading Q e o K L s e Z U N ∧
        (∃ r s g, IntrinsicSum Q e e r ∧ IntrinsicSum Q r e s ∧ IntrinsicSum Q e g o ∧
          am_mul Q e o s G g ∧ am_mul Q e o r W g) ∧
        ro_positive Q e o Z ∧ ro_positive Q e o U ∧ UpperTest Q e o K L s e G W Z U ∧
        (∀ Y B, UpperTest Q e o K L s e G W Y B ↔ SameRow Q Y Z ∧ SameRow Q B U) ∧
        (∀ x, ∃ y q R S V, WeightedStep Q e o K L s e x y q R S V) ∧
        ChannelCoverage Q e o K L s e (TotalReport Q e o Z U) ∧
        ChannelComposition Q e o K L s e (TotalReport Q e o Z U) ∧
        ChannelWindow Q e o K L s e G W (TotalReport Q e o Z U) ∧
        (∀ T : X → X → X → X → Prop, ChannelCoverage Q e o K L s e T →
          (ChannelComposition Q e o K L s e T ∧ ChannelWindow Q e o K L s e G W T ↔
            ReportsFrom Q e o K L s e Z U T)) ∧
        ChannelCoverage Q e o K L s e (TotalReport Q e o o o) ∧
        ChannelComposition Q e o K L s e (TotalReport Q e o o o) ∧
        ¬ ChannelWindow Q e o K L s e G W (TotalReport Q e o o o) ∧
        ∃ T : X → X → X → X → Prop, ChannelCoverage Q e o K L s e T ∧
          ChannelWindow Q e o K L s e G W T ∧ ¬ ChannelComposition Q e o K L s e T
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
    fun _ _ _ ca cb nb bd low => thermal_report_family w k' l' ca cb nb bd low,
    thermal_report_family w k' l' (rc_succ (rc_succ one two) three)
      one (am_one_live w) two (roc_next w three)⟩

#print axioms thermal_interval_selection
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
