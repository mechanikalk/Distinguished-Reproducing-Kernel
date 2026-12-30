import RHPolarSelection
import RHShearScale
import RHStepPower
import RHCurvatureWeight

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q : X → X → Prop}

/-- Tests at the same unit. The observation remains fixed when either
    output supplies the recovered relation. -/
def SelectionTests (Q : X → X → Prop) (e : X) (K L : X → X → X → Prop) : Prop :=
    (∀ R, (Equivalent R (Links K) ∨ Equivalent R (Links L)) →
      ∀ U V, Concise.ContactInput.observe R e U V ↔
        (∀ x y z, U x y z ↔ K x y z) ∧ (∀ x y z, V x y z ↔ L x y z)) ∧
    ∃ o f b c m μ, Origin Q o ∧ IntrinsicSum Q e e b ∧ IntrinsicSum Q b e c ∧
      (∀ i, rd_terminal Q e o i ↔ SameRow Q i c) ∧
      (∀ i j, Concise.ContactInput.observe Q e (rgc_eval Q e o i) (rgc_partner Q e o j) ↔
        rd_terminal Q e o i ∧ rd_terminal Q e o j) ∧
      (∀ u v i j, Concise.ContactInput.observe Q e
        (hs_rescale Q e o u (rgc_eval Q e o i)) (hs_rescale Q e o v (rgc_partner Q e o j)) ↔
        SameRow Q u e ∧ SameRow Q v e ∧ SameRow Q i c ∧ SameRow Q j c) ∧
      (∀ sign x y u v, FirstResponse Q e o sign x y u v ↔
        ¬ hs_pair Q e o sign e x e y o ∧ ChartBack Q e o sign x y v u) ∧
      (∀ x y a, (K x y a ↔ PlaneDet Q e o f (ChartBack Q e o true x y) a) ∧
        (L x y a ↔ PlaneDet Q e o f (FirstResponse Q e o false x y) a ∨
          (hs_pair Q e o false e x e y o ∧ SameRow Q a o))) ∧
      PlaneDet Q e o f (FirstResponse Q e o true e e) m ∧
      ro_positive Q e o m ∧ am_mul Q e o m m μ ∧
      (∀ i, (∃ a, WeightAt Q e o (fun x y => hs_pair Q e o true e x e y) i e e a ∧
         am_mul Q e o a μ m) ↔ SameRow Q i c) ∧
      ∀ sign s, RicciTensor Q e o f sign o o e e s ↔ hs_sign Q o sign c s

theorem selection_tests_of_solution {e : X} {K L : X → X → X → Prop}
    (sol : rax_solution Q e K L) : SelectionTests Q e K L := by
  obtain ⟨o,f,_,_,_,w,k,l⟩ := au_criterion.mp (rax_solution_iff.mp sol)
  obtain ⟨b,c,m,μ,two,three,_,first,pos,square,weight,_⟩ := step_power w
  refine ⟨hs_exact_repeat sol,o,f,b,c,m,μ,ra_origin w,two,three,
    fun _ => rd_terminal_iff w two three,
    fun _ _ => (rax_literal w).trans (rax_degree w),
    shear_parameters w two three,fun _ _ _ _ _ => response_iff w,
    ?_,first,pos,square,weight,fun sign _ => ricci_tensor w (tangent_origin w sign) two three⟩
  intro x y a
  obtain ⟨compact,partner⟩ := determinant_faces w k l x y a
  refine ⟨compact,partner.trans ⟨?_,?_⟩⟩
  · rintro (det|pole)
    · exact .inl ((response_det w).mpr det)
    exact .inr pole
  rintro (det|pole)
  · exact .inl ((response_det w).mp det)
  exact .inr pole

/-- Same inputs as polar_select. -/
theorem selection_rigidity (given : (∃ x y, Q x y) ∧
    (∀ x k t, Q k t ↔ ∃ o d z, Origin Q o ∧
      ActiveLink Q x k d o ∧ ActiveLink Q d o x z ∧ Q t z) ∧
    (∀ e x, Q e e → Contact.A Q e x → ∃ T, (SameViews Q T ∨ ∀ i j, ¬ T i j) ∧
      ∀ S, SameViews Q S → ∀ a, Contact.A Q e a →
        (S x a ↔ ReadThrough Q T (ReadThrough Q S T) e a))) :
    (∃ e, Q e e) ∧ ∀ e, Q e e → ∃ K L,
      rax_solution Q e K L ∧ SelectionTests Q e K L ∧
      hs_member K L (SelectionTests Q e K L) := by
  obtain ⟨unit,all⟩ := polar_select given
  refine ⟨unit,?_⟩
  intro e ee
  obtain ⟨sol,_⟩ := all e ee
  have tests := selection_tests_of_solution sol
  exact ⟨_,_,sol,tests,(hs_member_rule sol _).mp tests⟩

theorem selection_rigidity_model :
    ∃ (X : Type) (Q : X → X → Prop) (e : X) (K L : X → X → X → Prop),
      Q e e ∧ rax_solution Q e K L ∧ SelectionTests Q e K L ∧
      hs_member K L (SelectionTests Q e K L) := by
  obtain ⟨X,Q,e,_,_,ee,sol,_⟩ := polar_closed
  obtain ⟨K,L,test⟩ := (selection_rigidity (polar_recover sol ee)).2 e ee
  exact ⟨X,Q,e,K,L,ee,test⟩

#print axioms SelectionTests
#print axioms selection_tests_of_solution
#print axioms selection_rigidity
#print axioms selection_rigidity_model
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
