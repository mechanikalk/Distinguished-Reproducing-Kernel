import RHInwardReflect
import RHIncidenceCriterion

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d i j k l m n p q r s t u v x y z : X}
variable {K L : X → X → X → Prop} {g h : X} {sign : Bool}
variable {A B C R S T U V W H G : X → X → Prop}

/-- Recover the solution from forward comparisons. Blank detection
    supplies point recognition and the missing reflection on f. -/
theorem inward_solve (h : (∀ x y, Q x y → Q y x) ∧ Q e e ∧
    (∀ x, Contact.A Q e x → ReachesUnit Q e x) ∧
    (∀ k x t o, Q k t → Contact.A Q k x → (∀ i, ¬ Q o i) →
      PathMatch Q e k x k o → ∀ i, ¬ Q x i) ∧
    ∃ f, Q f f ∧
    (∀ x, ∃ u v, LocalStep Q e f x u ∧ PathTurn Q f e x v) ∧
    (∀ k x a u v, Q k e → Contact.A Q e a → Contact.Agree Q k x a →
      LocalStep Q e f x u → LocalStep Q e f a v → Contact.Agree Q k u v)) :
    Q e e ∧ ∃ K L, rax_solution Q e K L := by
  obtain ⟨sym,loop,back,detect,f,ff,each,forward⟩ := h
  have axis := (inward_axis sym loop).mp back
  have total (x : X) : ∃ u, LocalStep Q e f x u := by
    obtain ⟨u,_,xu,_⟩ := each x
    exact ⟨u,xu⟩
  obtain ⟨_,j,_,ej⟩ := each e
  obtain ⟨_,zero⟩ := incidence_blank loop axis total ej
  refine cancel_criterion.mpr ⟨inward_point sym zero detect,sym,loop,incidence_roots axis,
    f,ff,total,forward,?_,fun _ _ => inward_reflect sym loop ff axis detect total ej⟩
  intro x
  obtain ⟨_,v,_,xv⟩ := each x
  exact ⟨v,(incidence_turn sym loop axis).mpr xv⟩

/-- Exactly one unit direction needs a two-step test. The
    perpendicular output is tested locally at the same f used in
    the displacement. Its global motion laws are conclusions. -/
theorem inward_criterion :
    (Q e e ∧ ∃ K L, rax_solution Q e K L) ↔
    (∀ x y, Q x y → Q y x) ∧ Q e e ∧
    (∀ x, Contact.A Q e x → ReachesUnit Q e x) ∧
    (∀ k x t o, Q k t → Contact.A Q k x → (∀ i, ¬ Q o i) →
      PathMatch Q e k x k o → ∀ i, ¬ Q x i) ∧
    ∃ f, Q f f ∧
    (∀ x, ∃ u v, LocalStep Q e f x u ∧ PathTurn Q f e x v) ∧
    (∀ k x a u v, Q k e → Contact.A Q e a → Contact.Agree Q k x a →
      LocalStep Q e f x u → LocalStep Q e f a v → Contact.Agree Q k u v) := by
  refine ⟨?_,inward_solve⟩
  rintro ⟨loop,K,L,s⟩
  obtain ⟨point,sym,_,axis,f,ff,_,each,forward⟩ := incidence_criterion.mp ⟨loop,K,L,s⟩
  obtain ⟨_,_,_,_,_,w,_,_⟩ := au_criterion.mp (rax_solution_iff.mp s)
  exact ⟨sym,loop,(inward_axis sym loop).mpr (fun _ => (axis _).mp),
    inward_visible w point,f,ff,each,forward⟩

/-- Both earlier direction tests and the full point law can be read
    back from the reduced input. This also works with duplicate names. -/
theorem inward_tests :
    ((∀ k x, Contact.Row Q x k ↔ Contact.A Q k x ∧ Contact.Agree Q k x k) ∧
    (∀ x y, Q x y → Q y x) ∧ Q e e ∧ (∀ x, Contact.A Q e x ↔ PathAxis Q e x) ∧
    ∃ f, Q f f ∧ (∀ x, Contact.A Q f x ↔ PathAxis Q f x) ∧
    (∀ x, ∃ u v, LocalStep Q e f x u ∧ PathTurn Q f e x v) ∧
    (∀ k x a u v, Q k e → Contact.A Q e a → Contact.Agree Q k x a →
      LocalStep Q e f x u → LocalStep Q e f a v → Contact.Agree Q k u v)) ↔
    (∀ x y, Q x y → Q y x) ∧ Q e e ∧
    (∀ x, Contact.A Q e x → ReachesUnit Q e x) ∧
    (∀ k x t o, Q k t → Contact.A Q k x → (∀ i, ¬ Q o i) →
      PathMatch Q e k x k o → ∀ i, ¬ Q x i) ∧
    ∃ f, Q f f ∧
    (∀ x, ∃ u v, LocalStep Q e f x u ∧ PathTurn Q f e x v) ∧
    (∀ k x a u v, Q k e → Contact.A Q e a → Contact.Agree Q k x a →
      LocalStep Q e f x u → LocalStep Q e f a v → Contact.Agree Q k u v) :=
  incidence_criterion.symm.trans inward_criterion

#print axioms inward_solve
#print axioms inward_criterion
#print axioms inward_tests
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
