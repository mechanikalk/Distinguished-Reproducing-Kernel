import RHPolarSelection
import CountLaws
import CountFactorLaws
import CountRemainderLaws
import CountSquareLaws
import CountAgreement

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d g h i j k l m n p q r s t u v x y z : X}

def CountResult (Q : X → X → Prop) (e o : X) : Prop :=
  CountOrigins Q e o ∧ CountArithmetic Q e o ∧ CountQuadraticLaws Q e o ∧
    CountFactorLaws Q e o ∧ CountRemainderLaws Q e o ∧ CountSquareLaws Q e o ∧ CountReadings Q e o ∧
    CountAgreement Q e o

/-- At every allowed unit the same selected solution records all the
    constructions and comparisons. Establish the results before recording. -/
theorem count_return (given : (∃ x y, Q x y) ∧
    (∀ x k t, Q k t ↔ ∃ o d z, Origin Q o ∧
      ActiveLink Q x k d o ∧ ActiveLink Q d o x z ∧ Q t z) ∧
    (∀ e x, Q e e → Contact.A Q e x → ∃ T, (SameViews Q T ∨ ∀ i j, ¬ T i j) ∧
      ∀ S, SameViews Q S → ∀ a, Contact.A Q e a →
        (S x a ↔ ReadThrough Q T (ReadThrough Q S T) e a))) :
    (∃ e, Q e e) ∧ ∀ e, Q e e → ∃ o K L, Origin Q o ∧ rax_solution Q e K L ∧
      CountResult Q e o ∧ hs_member K L (CountResult Q e o) := by
  obtain ⟨unit,all⟩ := polar_select given
  refine ⟨unit,?_⟩
  intro e ee
  obtain ⟨sol,_⟩ := all e ee
  obtain ⟨o,f,M,D,P,w,_,_⟩ := au_criterion.mp (rax_solution_iff.mp sol)
  have result : CountResult Q e o :=
    ⟨count_origins w,count_arithmetic w,count_quadratic_laws w,count_factor_laws w,
      count_remainder_laws w,count_square_laws w,count_readings w,count_agreement w⟩
  exact ⟨o,_,_,ra_origin w,sol,result,(hs_member_rule sol _).mp result⟩

#print axioms CountResult
#print axioms count_return
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
