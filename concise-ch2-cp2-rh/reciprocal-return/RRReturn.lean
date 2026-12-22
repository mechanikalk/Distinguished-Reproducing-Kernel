import RRComparison
import RRProbeLaws
import RRAlternative
import RRScale
import RRTurnPhase

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f s t a b c d h i j k m n p q r u v x y z : X}

variable {S : X → Prop} {K L : X → X → X → Prop} {g l : X}

/-- Recovery of the original input, the two turns, comparisons and
    every arithmetic result hold together for one and the same solution. -/
def RRResults (Q : X → X → Prop) (e : X) (K L : X → X → X → Prop) : Prop :=
  ((∃ x y, Q x y) ∧
    (∀ x k t, Q k t ↔ ∃ o d z, Origin Q o ∧
      ActiveLink Q x k d o ∧ ActiveLink Q d o x z ∧ Q t z) ∧
    (∀ e x, Q e e → Contact.A Q e x → ∃ T, (SameViews Q T ∨ ∀ i j, ¬ T i j) ∧
      ∀ S, SameViews Q S → ∀ a, Contact.A Q e a →
        (S x a ↔ ReadThrough Q T (ReadThrough Q S T) e a))) ∧
  RRTurns Q e ∧ RRTurnChart Q e ∧ RRTurnPhase Q e K L ∧
  ∃ o f M D P, Origin Q o ∧ rw_marked Q e o f M D P ∧
    RRProbeLaws Q e o f ∧ RRViewLaw Q e o ∧ RRContactLaw Q e o ∧ RRSigns Q e o ∧
    RRSelection Q e o ∧ RREither Q e o ∧ RRSecond Q e o ∧ RRScale Q e o K ∧
    RRCharacterization Q e o ∧
    RRArithmetic Q e o K L ∧ RRSplitLaws Q e o K ∧
    RRProbeSplit Q e o K ∧ RRAlternative Q e o K ∧ RRComparison Q e o K

theorem rr_results (sol : rax_solution Q e K L) (ee : Q e e) : RRResults Q e K L := by
  obtain ⟨o,f,M,D,P,w,kc,lc⟩ := au_criterion.mp (rax_solution_iff.mp sol)
  exact ⟨polar_recover sol ee,rr_turns sol ee,rr_turn_chart sol ee,rr_turn_phase sol ee,
    o,f,M,D,P,ra_origin w,w,rr_probe_laws w,rr_view_law w sol ee,
    rr_contact_law w sol ee,rr_signs w sol ee,rr_selection w sol ee,rr_either w sol ee,
    rr_second w sol ee,rr_scale w sol ee kc,rr_characterization w (rr_view_law w sol ee),rr_arithmetic w kc lc,
    rr_split_laws w kc,rr_probe_split w kc,
    rr_alternative w kc (rr_view_law w sol ee),rr_comparison w kc⟩

/-- Both faces recover the same tests and arithmetic after reading
    back the contact relation. -/
theorem rr_face (sol : rax_solution Q e K L) (ee : Q e e)
    (F : X → X → X → Prop) (side : F = K ∨ F = L) :
    let R := ContactLevel (Links F)
    Equivalent Q R ∧ R e e ∧ rax_solution R e K L ∧
      RRResults R e K L ∧ hs_member K L (RRResults R e K L) := by
  intro R
  have pair : rax_solution (Links F) e K L :=
    side.elim (fun h => h.symm ▸ (hs_both_inputs sol).1) (fun h => h.symm ▸ (hs_both_inputs sol).2)
  obtain ⟨loop,again⟩ := axisread_level pair
  have same : Equivalent Q R := fun x y =>
    (unitrow_readback sol ee x y).trans (unitrow_readback again loop x y).symm
  have out := rr_results again loop
  exact ⟨same,loop,again,out,(hs_member_rule again _).mp out⟩

/-- The complete return. There is no designated unit, frame, probe,
    orientation, series, recurrence or coefficient in the input. -/
theorem rr_return (given : (∃ x y, Q x y) ∧
    (∀ x k t, Q k t ↔ ∃ o d z, Origin Q o ∧
      ActiveLink Q x k d o ∧ ActiveLink Q d o x z ∧ Q t z) ∧
    (∀ e x, Q e e → Contact.A Q e x → ∃ T, (SameViews Q T ∨ ∀ i j, ¬ T i j) ∧
      ∀ S, SameViews Q S → ∀ a, Contact.A Q e a →
        (S x a ↔ ReadThrough Q T (ReadThrough Q S T) e a))) :
    (∃ e, Q e e) ∧ ∀ e, Q e e → ∃ K L, rax_solution Q e K L ∧
      let result := RRResults Q e K L ∧ (∀ Z, Z ↔ hs_member K L Z) ∧
        ∀ F : X → X → X → Prop, F = K ∨ F = L →
          let R := ContactLevel (Links F)
          Equivalent Q R ∧ R e e ∧ rax_solution R e K L ∧
            RRResults R e K L ∧ hs_member K L (RRResults R e K L)
      result ∧ hs_member K L result := by
  obtain ⟨unit,all⟩ := polar_select given
  refine ⟨unit,?_⟩
  intro e ee
  obtain ⟨sol,_⟩ := all e ee
  refine ⟨_,_,sol,?_⟩
  intro result
  have out : result := ⟨rr_results sol ee,hs_member_rule sol,rr_face sol ee⟩
  exact ⟨out,(hs_member_rule sol _).mp out⟩

#print axioms RRResults
#print axioms rr_results
#print axioms rr_face
#print axioms rr_return

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
