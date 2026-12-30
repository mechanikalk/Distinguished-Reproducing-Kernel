import RHPolarSelection
import ThermalContactCut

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

/-- Every strictly ordered triple supports the measured comparison.
    At every positive stage from the blank the next observation fixes
    both outer endpoints. Proper mixtures of their spreads skip the
    single-blank case at every stage. -/
theorem thermal_passage_return (given : (∃ x y, Q x y) ∧
    (∀ x k t, Q k t ↔ ∃ o d z, Origin Q o ∧
      ActiveLink Q x k d o ∧ ActiveLink Q d o x z ∧ Q t z) ∧
    (∀ e x, Q e e → Contact.A Q e x → ∃ T, (SameViews Q T ∨ ∀ i j, ¬ T i j) ∧
      ∀ S, SameViews Q S → ∀ a, Contact.A Q e a →
        (S x a ↔ ReadThrough Q T (ReadThrough Q S T) e a))) :
    (∃ e, Q e e) ∧ ∀ e, Q e e → ∃ (o : X) (K L : X → X → X → Prop),
    Origin Q o ∧ rax_solution Q e K L ∧
    let result :=
      (∀ a b d, rc_count Q e o a → rc_count Q e o b → ¬ SameRow Q b o →
        IntrinsicSum Q b b d → ro_less Q e o d a →
        ∃ Z U N G W, ModeReading Q e o K L a b Z U N ∧
          (∃ r s g, IntrinsicSum Q e e r ∧ IntrinsicSum Q r e s ∧ IntrinsicSum Q e g o ∧
            am_mul Q e o s G g ∧ am_mul Q e o r W g) ∧
          ∀ x y z r s t, ap_value Q e o x x r → ap_value Q e o y y s → ap_value Q e o z z t →
            ro_less Q e o r s → ro_less Q e o s t → ObservedCut Q e o K L a b Z U G W x y z) ∧
      (∀ n, rc_count Q e o n → ∃ V', RetentionAfter Q e o K L (SameRow Q o) n V') ∧
      (∀ n V', ¬ SameRow Q n o → RetentionAfter Q e o K L (SameRow Q o) n V' →
        ContactCut Q e o K L V') ∧
      ∃ V', RetentionAfter Q e o K L (SameRow Q o) e V' ∧ ContactCut Q e o K L V'
    result ∧ hs_member K L result := by
  obtain ⟨unit,all⟩ := polar_select given
  refine ⟨unit,?_⟩
  intro e ee
  obtain ⟨sol,_⟩ := all e ee
  obtain ⟨o,f,_,_,_,w,k',l'⟩ := au_criterion.mp (rax_solution_iff.mp sol)
  refine ⟨o,_,_,ra_origin w,sol,?_⟩
  intro result
  suffices out : result from ⟨out,(hs_member_rule sol _).mp out⟩
  have total := (an_group w).reversible.toProbeSum.total
  obtain ⟨r,two⟩ := total e e
  obtain ⟨s,three⟩ := total r e
  refine ⟨fun _ _ _ ca cb nb bd low => thermal_observed_family w k' l' ca cb nb bd low,
    fun _ cn => thermal_retention_exists _ _ (SameRow Q o) cn,
    fun _ _ nz run => thermal_contact_cut w k' l' ee two three nz run,?_⟩
  have realize {K' L' : X → X → X → Prop} (_ : rax_solution Q e K' L') :=
    thermal_retention_exists K' L' (SameRow Q o) (count_one w)
  obtain ⟨V',run⟩ := realize sol
  exact ⟨V',run,thermal_contact_cut w k' l' ee two three (am_one_live w) run⟩

#print axioms thermal_passage_return
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
