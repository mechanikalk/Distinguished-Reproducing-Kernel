import RHJointSolution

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
variable {A B C E F G H I J N R T U V W Y Z : X}

theorem joint_restart (pair : rax_solution Q e K L) (ee : Q e e) :
    ∀ F : X → X → X → Prop, F = K ∨ F = L →
      let R := ContactLevel (Links F)
      Equivalent Q R ∧ R e e ∧ rax_solution R e K L ∧
      JointReadings R e K L ∧ hs_member K L (JointReadings R e K L) := by
  intro F side R
  have base : rax_solution (Links F) e K L :=
    side.elim (fun h => h.symm ▸ (hs_both_inputs pair).1)
      (fun h => h.symm ▸ (hs_both_inputs pair).2)
  obtain ⟨loop,again⟩ := axisread_level base
  have same : Equivalent Q R := fun x y =>
    (unitrow_readback pair ee x y).trans (unitrow_readback again loop x y).symm
  have out := joint_solution again
  exact ⟨same,loop,again,out,(hs_member_rule again _).mp out⟩

/-- The original local return test constructs the two mutually dual
    tables. Starting again with either face gives the same joint test. -/
theorem joint_return (given : (∃ x y, Q x y) ∧
    (∀ x k t, Q k t ↔ ∃ o d z, Origin Q o ∧
      ActiveLink Q x k d o ∧ ActiveLink Q d o x z ∧ Q t z) ∧
    (∀ e x, Q e e → Contact.A Q e x → ∃ T, (SameViews Q T ∨ ∀ i j, ¬ T i j) ∧
      ∀ S, SameViews Q S → ∀ a, Contact.A Q e a →
        (S x a ↔ ReadThrough Q T (ReadThrough Q S T) e a))) :
    (∃ e, Q e e) ∧ ∀ e, Q e e → ∃ K L, rax_solution Q e K L ∧
    let result :=
      ((∀ x y z, hs_dual K x y z ↔ L x y z) ∧ (∀ x y z, hs_dual L x y z ↔ K x y z)) ∧
      JointReadings Q e K L ∧ ∀ F : X → X → X → Prop, F = K ∨ F = L →
        let R := ContactLevel (Links F)
        Equivalent Q R ∧ R e e ∧ rax_solution R e K L ∧
        JointReadings R e K L ∧ hs_member K L (JointReadings R e K L)
    result ∧ hs_member K L result := by
  obtain ⟨unit,all⟩ := polar_select given
  refine ⟨unit,?_⟩
  intro e ee
  obtain ⟨pair,_,_,dual,_⟩ := all e ee
  refine ⟨_,_,pair,?_⟩
  intro result
  suffices out : result from ⟨out,(hs_member_rule pair _).mp out⟩
  refine ⟨dual,joint_solution pair,?_⟩
  exact joint_restart pair ee

/-- One closed instance of the whole calculation. -/
theorem joint_model :
    ∃ (X : Type) (Q : X → X → Prop) (e : X) (K L : X → X → X → Prop),
      Q e e ∧ rax_solution Q e K L ∧
      ((∀ x y z, hs_dual K x y z ↔ L x y z) ∧ (∀ x y z, hs_dual L x y z ↔ K x y z)) ∧
      JointReadings Q e K L ∧ hs_member K L (JointReadings Q e K L) := by
  obtain ⟨X,Q,e,_,_,ee,sol,_⟩ := zeta_model
  obtain ⟨K,L,pair,_,saved⟩ := (joint_return (polar_recover sol ee)).2 e ee
  obtain ⟨dual,out,_⟩ := hs_member_read saved
  exact ⟨X,Q,e,K,L,ee,pair,dual,out,(hs_member_rule pair _).mp out⟩

#print axioms joint_restart
#print axioms joint_return
#print axioms joint_model
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
