import RHPolarSelection
import ThermalCutExample
import ThermalCutFamily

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

/-- A finite shell total exists exactly when twice the recovered
    count ratio is strictly below one. This comparison quantifies over
    every covering report. No probability or evolution is supplied. -/
theorem thermal_cut_return (given : (∃ x y, Q x y) ∧
    (∀ x k t, Q k t ↔ ∃ o d z, Origin Q o ∧
      ActiveLink Q x k d o ∧ ActiveLink Q d o x z ∧ Q t z) ∧
    (∀ e x, Q e e → Contact.A Q e x → ∃ T, (SameViews Q T ∨ ∀ i j, ¬ T i j) ∧
      ∀ S, SameViews Q S → ∀ a, Contact.A Q e a →
        (S x a ↔ ReadThrough Q T (ReadThrough Q S T) e a))) :
    (∃ e, Q e e) ∧ ∀ e, Q e e → ∃ (o : X) (K L : X → X → X → Prop),
    Origin Q o ∧ rax_solution Q e K L ∧
    let result := ∃ r s u G W, IntrinsicSum Q e e r ∧ IntrinsicSum Q r e s ∧
      IntrinsicSum Q e u o ∧ am_mul Q e o s G u ∧ am_mul Q e o r W u ∧
      (∀ a b n, rc_count Q e o a → rc_count Q e o b → ¬ SameRow Q a o →
        ¬ SameRow Q b o → IntrinsicSum Q b b n →
        ∃ t h, ro_positive Q e o t ∧ am_mul Q e o a t b ∧
          (∀ t', am_mul Q e o a t' b ↔ SameRow Q t' t) ∧ IntrinsicSum Q t t h ∧
          (SameRow Q a n ↔ SameRow Q h e) ∧
          (ro_less Q e o n a ↔ ro_less Q e o h e) ∧ (ro_less Q e o a n ↔ ro_less Q e o e h) ∧
          ((∃ Z, ShellTotal Q e o K L a b G W Z) ↔ ro_less Q e o h e) ∧
          ((∃ Z, ShellTotal Q e o K L a b G W Z) ↔ AmplitudeDecay Q e o K L a b) ∧
          (ro_less Q e o h e → ∃ Y B Z, ModeReading Q e o K L a b Y B Z ∧ ro_positive Q e o Z ∧
            ∀ c, ShellTotal Q e o K L a b G W c ↔ SameRow Q c Z) ∧
          ((SameRow Q h e ∨ ro_less Q e o e h) →
            ∀ T : X → X → X → X → Prop, ChannelCoverage Q e o K L a b T →
              ChannelComposition Q e o K L a b T → ChannelWindow Q e o K L a b G W T →
              ∃ A, ro_positive Q e o A ∧
                (∀ i z d B C h, K i i z → K z z d → ShellLossAt Q e o K L a b T z B →
                  ShellLossAt Q e o K L a b T d C → IntrinsicSum Q B A h → ro_less Q e o h C) ∧
                ∀ Z, (∀ B, EmittedLoss Q e o K L a b T B → RadialLe Q e o B Z) →
                  ∃ c, IntrinsicSum Q c A Z ∧ ro_less Q e o c Z ∧
                    ∀ B, EmittedLoss Q e o K L a b T B → RadialLe Q e o B c) ∧
          (ro_less Q e o e h → ∀ T : X → X → X → X → Prop, ChannelCoverage Q e o K L a b T →
            ChannelWindow Q e o K L a b G W T → ∀ m, ro_positive Q e o m →
              ∃ A, EmittedLoss Q e o K L a b T A ∧ ro_less Q e o m A)) ∧
      (∃ Z, ShellTotal Q e o K L s e G W Z) ∧
      (∀ Z, ¬ ShellTotal Q e o K L r e G W Z) ∧
      (∀ Z, ¬ ShellTotal Q e o K L r s G W Z) ∧
      ChannelCoverage Q e o K L r s (TotalReport Q e o W u) ∧
      ChannelComposition Q e o K L r s (TotalReport Q e o W u) ∧
      ChannelWindow Q e o K L r s G W (TotalReport Q e o W u) ∧
      (∀ m, ro_positive Q e o m →
        ∃ A, EmittedLoss Q e o K L r s (TotalReport Q e o W u) A ∧ ro_less Q e o m A) ∧
      ∃ d B C A h, K o o e ∧ K e e d ∧ ro_positive Q e o A ∧
        ShellLossAt Q e o K L r s (TotalReport Q e o W u) e B ∧
        ShellLossAt Q e o K L r s (TotalReport Q e o W u) d C ∧
        IntrinsicSum Q B A h ∧ ro_less Q e o h C
    result ∧ hs_member K L result := by
  obtain ⟨unit,all⟩ := polar_select given
  refine ⟨unit,?_⟩
  intro e ee
  obtain ⟨sol,_⟩ := all e ee
  obtain ⟨o,f,_,_,_,w,k',l'⟩ := au_criterion.mp (rax_solution_iff.mp sol)
  refine ⟨o,_,_,ra_origin w,sol,?_⟩
  intro result
  suffices out : result from ⟨out,(hs_member_rule sol _).mp out⟩
  obtain ⟨r,s,_,_,_,_,_,u,G,W,two,three,_,_,_,_,_,_,_,_,_,eu,sg,rw,_⟩ :=
    thermal_raw_pair w k' l'
  exact ⟨r,s,u,G,W,two,three,eu,sg,rw,
    fun _ _ _ ca cb na nb bn => thermal_cut_family w k' l' ca cb na nb bn two three eu sg rw,
    thermal_cut_example w k' l' two three eu sg rw⟩

#print axioms thermal_cut_return
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
