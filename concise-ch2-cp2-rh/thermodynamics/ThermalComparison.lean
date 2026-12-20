import RHPolarSelection
import ThermalComposite
import ThermalCofinal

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

/-- Separate tests of the proposed finite sum. The first test asks
    whether the same pair can be used at two different step sizes.
    No conclusion here supplies a premise to thermal_exact. -/
theorem thermal_comparison (given : (∃ x y, Q x y) ∧
    (∀ x k t, Q k t ↔ ∃ o d z, Origin Q o ∧
      ActiveLink Q x k d o ∧ ActiveLink Q d o x z ∧ Q t z) ∧
    (∀ e x, Q e e → Contact.A Q e x → ∃ T, (SameViews Q T ∨ ∀ i j, ¬ T i j) ∧
      ∀ S, SameViews Q S → ∀ a, Contact.A Q e a →
        (S x a ↔ ReadThrough Q T (ReadThrough Q S T) e a))) :
    (∃ e, Q e e) ∧ ∀ e, Q e e → ∃ (o : X) (K L : X → X → X → Prop),
    Origin Q o ∧ rax_solution Q e K L ∧
    let result := K o o e ∧ ¬ SameRow Q e o ∧
      (∀ a b x, rc_count Q e o a → rc_count Q e o b →
        ∃ y q R S V, WeightedStep Q e o K L a b x y q R S V) ∧
      (∀ a b x y q R S V, ¬ SameRow Q a o → ¬ SameRow Q b o → ¬ SameRow Q x o →
          WeightedStep Q e o K L a b x y q R S V →
          ∃ z i u d D' r s W p, K x x d ∧ K z z D' ∧ am_mul Q e o d d D' ∧
            WeightedStep Q e o K L a b z i u r s W ∧
            am_mul Q e o R R r ∧ am_mul Q e o S S s ∧ IntrinsicSum Q s W r ∧
            am_mul Q e o q V p ∧ ¬ SameRow Q p o ∧
            ∀ B Z, StepBalance Q e o q R S V B Z →
              (∃ c v G, am_mul Q e o r Z c ∧ am_mul Q e o W B v ∧
                IntrinsicSum Q c v G ∧ IntrinsicSum Q p G Z) ∧
              ∀ t, ¬ StepBalance Q e o t r s W B Z) ∧
      (∀ a b x y q R S V, ¬ SameRow Q a o → ¬ SameRow Q b o → ¬ SameRow Q x o →
          WeightedStep Q e o K L a b x y q R S V →
          ∀ B Z, ro_positive Q e o B → ro_positive Q e o Z → StepBalance Q e o q R S V B Z →
          ((∀ m, rc_count Q e o m → ¬ SameRow Q m o → ShellAccuracy Q e o q R S Z m) ↔
            ColdVanishes Q e o K x) ∧
          ∀ d, K x x d →
            ((∀ m, ro_positive Q e o m → ShellAccuracy Q e o q R S Z m) ↔
             ∀ m, ro_positive Q e o m → ∃ k h, rpow_at Q e o d k h ∧ ro_less Q e o m h)) ∧
      (∀ a b i x y q R S V t, ¬ SameRow Q a o → ¬ SameRow Q b o → K i i x →
          WeightedStep Q e o K L a b x y q R S V → IntrinsicSum Q e e t →
          (AmplitudeDecay Q e o K L a b ↔
            ∃ Z, ro_positive Q e o Z ∧
              (∀ n A, rc_count Q e o n → ShellSum Q e o q R S n A → ro_less Q e o A Z) ∧
              ∀ m, rc_count Q e o m → ¬ SameRow Q m o → ShellAccuracy Q e o q R S Z m) ∧
          (AmplitudeDecay Q e o K L a b ↔
            ∃ Z, (∀ n A, rc_count Q e o n → ShellSum Q e o q R S n A → ro_less Q e o A Z) ∧
              ShellAccuracy Q e o q R S Z t)) ∧
      (∀ a b y q R S V B Z, ¬ SameRow Q a o → ¬ SameRow Q b o →
        WeightedStep Q e o K L a b e y q R S V →
        ro_positive Q e o B → ro_positive Q e o Z → StepBalance Q e o q R S V B Z →
        ((∀ m, ro_positive Q e o m → ShellAccuracy Q e o q R S Z m) ↔
          ∀ m, ro_positive Q e o m → ∃ i, rc_count Q e o i ∧ ro_less Q e o m i)) ∧
      ∀ a b x y q R S V, ¬ SameRow Q a o → ¬ SameRow Q b o → ¬ SameRow Q x o →
        WeightedStep Q e o K L a b x y q R S V →
        (∀ n, rc_count Q e o n → ∃ A, ShellSum Q e o q R S n A) ∧
        ∀ Y Z, ro_positive Q e o Y →
          (∀ n A, rc_count Q e o n → ShellSum Q e o q R S n A → ro_less Q e o A Y) →
          (∀ m, ro_positive Q e o m → ShellAccuracy Q e o q R S Y m) →
          ro_positive Q e o Z →
          (∀ n A, rc_count Q e o n → ShellSum Q e o q R S n A → ro_less Q e o A Z) →
          (∀ m, ro_positive Q e o m → ShellAccuracy Q e o q R S Z m) → SameRow Q Y Z
    result ∧ hs_member K L result := by
  obtain ⟨unit,all⟩ := polar_select given
  refine ⟨unit,?_⟩
  intro e ee
  obtain ⟨sol,_⟩ := all e ee
  obtain ⟨o,f,_,_,_,w,k',l'⟩ := au_criterion.mp (rax_solution_iff.mp sol)
  refine ⟨o,_,_,ra_origin w,sol,?_⟩
  intro result
  suffices out : result from ⟨out,(hs_member_rule sol _).mp out⟩
  refine ⟨(k' o o e).mpr (ac_unit w (ap_zero w o)).1,am_one_live w,
    fun _ _ x ca cb => thermal_step_exists w k' l' ca cb x,thermal_composite_defect w k' l',
    thermal_convergence w k' l',thermal_sum_cut w k' l',?_,?_⟩
  · intro a b y q R S V B Z na nb step pb pz bal
    obtain ⟨d,kd,_⟩ := (compact_entries w k').2.2 e
    have conv := thermal_convergence w k' l' a b e y q R S V na nb (am_one_live w) step B Z pb pz bal
    exact (conv.2 d kd).trans (thermal_first_powers w k' kd)
  intro a b x y q R S V na nb nx step
  have sums : ∀ n, rc_count Q e o n → ∃ A, ShellSum Q e o q R S n A :=
    fun n cn => ((thermal_series w k' l' a b x y q R S V na nb nx step).2 n cn).1
  exact ⟨sums,fun _ _ => thermal_limit_unique w sums⟩

#print axioms thermal_comparison
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
