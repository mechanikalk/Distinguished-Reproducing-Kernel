import RHSharedMotion
import RHInwardCriterion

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

/-- Recover all point recognition using the unit column, visibility
    in just the other direction and the two local output tests. -/
theorem shared_solve (h : (∀ x y, Q x y → Q y x) ∧ Q e e ∧
    (∀ x, Contact.A Q e x → SharedReturn Q e x) ∧
    (∀ k x, Q k e → (Contact.Row Q x k ↔ Contact.A Q k x ∧ Contact.Agree Q k x k)) ∧
    ∃ f, Q f f ∧
    (∀ x, Contact.A Q f x →
      (∀ a i, ContactPath Q e a e a → ContactPath Q e a f i → ¬ Q i x) → ∀ i, ¬ Q x i) ∧
    (∀ x, ∃ u v, LocalStep Q e f x u ∧ PathTurn Q f e x v) ∧
    (∀ k x a u v, Q k e → Contact.A Q e a → Contact.Agree Q k x a →
      LocalStep Q e f x u → LocalStep Q e f a v → Contact.Agree Q k u v)) :
    Q e e ∧ ∃ K L, rax_solution Q e K L := by
  obtain ⟨sym,loop,reach,point,f,ff,see,each,forward⟩ := h
  have axis := (inward_axis sym loop).mp ((shared_axis sym loop).mp reach)
  obtain ⟨rot,fe,_,eq,_,zero,_⟩ := shared_motion
    ⟨sym,loop,reach,point,ff,see,each,forward⟩
  exact contact_direction_iff.mp (lift_column
    ⟨sym,loop,incidence_roots axis,_,f,rot,fe,eq⟩
    (fun k ke h => shared_diagonal sym zero point k ke ((spin_quiet sym).mpr h)))

/-- Only one slot appears in the return test. There is no
    assumption of detection at every live direction. -/
theorem shared_criterion :
    (Q e e ∧ ∃ K L, rax_solution Q e K L) ↔
    (∀ x y, Q x y → Q y x) ∧ Q e e ∧
    (∀ x, Contact.A Q e x → SharedReturn Q e x) ∧
    (∀ k x, Q k e → (Contact.Row Q x k ↔ Contact.A Q k x ∧ Contact.Agree Q k x k)) ∧
    ∃ f, Q f f ∧
    (∀ x, Contact.A Q f x →
      (∀ a i, ContactPath Q e a e a → ContactPath Q e a f i → ¬ Q i x) → ∀ i, ¬ Q x i) ∧
    (∀ x, ∃ u v, LocalStep Q e f x u ∧ PathTurn Q f e x v) ∧
    (∀ k x a u v, Q k e → Contact.A Q e a → Contact.Agree Q k x a →
      LocalStep Q e f x u → LocalStep Q e f a v → Contact.Agree Q k u v) := by
  refine ⟨?_,shared_solve⟩
  intro sol
  have point := (cancel_criterion.mp sol).1
  obtain ⟨sym,loop,reach,detect,f,ff,each,forward⟩ := inward_criterion.mp sol
  obtain ⟨_,K,L,s⟩ := sol
  obtain ⟨o,_,_,_,_,w,_,_⟩ := au_criterion.mp (rax_solution_iff.mp s)
  have zero := ra_origin w
  refine ⟨sym,loop,(shared_axis sym loop).mpr reach,fun k x _ => point k x,
    f,ff,?_,each,forward⟩
  intro x fx miss
  apply detect f x f o ff fx zero
  intro a i j ea fi _
  exact ⟨fun hit => (miss a i ea fi hit).elim,fun hit => (zero j (sym _ _ hit)).elim⟩

#print axioms shared_solve
#print axioms shared_criterion
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
