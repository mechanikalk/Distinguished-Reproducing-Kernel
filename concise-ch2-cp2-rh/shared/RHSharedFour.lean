import RHSharedDatum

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

/-- All single-sided return tests, the whole point law and the
    displacement test can hold while a single missing perpendicular
    output prevents a solution. The paired motions have already
    been reconstructed in this example. -/
theorem shared_four :
    ∃ (Q : Bool × Bool → Bool × Bool → Prop) (e f o d : Bool × Bool),
    (∀ x y, Q x y → Q y x) ∧ Q e e ∧ Q f f ∧ Origin Q o ∧ Q d e ∧ Q d f ∧
    (∀ x, Contact.A Q e x → SharedReturn Q e x) ∧
    (∀ x, Contact.A Q f x → SharedReturn Q f x) ∧
    (∀ a, KeepsShared Q e a → Contact.Paired Q (ContactPath Q e a) (SharedColumn Q e a)) ∧
    (∀ k x, Contact.Row Q x k ↔ Contact.A Q k x ∧ Contact.Agree Q k x k) ∧
    (∀ x, Contact.A Q f x →
      (∀ a i, ContactPath Q e a e a → ContactPath Q e a f i → ¬ Q i x) → ∀ i, ¬ Q x i) ∧
    (∀ x, ∃ u, LocalStep Q e f x u) ∧
    (∀ k x a u v, Q k e → Contact.A Q e a → Contact.Agree Q k x a →
      LocalStep Q e f x u → LocalStep Q e f a v → Contact.Agree Q k u v) ∧
    PathTurn Q f e e f ∧ PathTurn Q f e f e ∧ PathTurn Q f e o o ∧
    (∀ x, x = o ∨ x = e ∨ x = f ∨ x = d) ∧
    (¬ ∃ u, PathTurn Q f e d u) ∧ (¬ ∃ i K L, rax_solution Q i K L) ∧
    ¬ Concise.ContactInput.datum Q := by
  obtain ⟨Q,e,f,o,d,sym,ee,ff,zero,de,df,ex,fx,check,point,total,forward,
    ef,fe,oo,all,miss,bad⟩ := inward_four
  have axis := (shared_axis sym ee).mpr ex
  refine ⟨Q,e,f,o,d,sym,ee,ff,zero,de,df,axis,(shared_axis sym ff).mpr fx,
    fun _ p => (shared_every sym ee axis p).1,point,?_,total,forward,
    ef,fe,oo,all,miss,bad,?_⟩
  · intro x hx silent
    apply check f x f o ff hx zero
    intro a i j ea fi _
    exact ⟨fun hit => (silent a i ea fi hit).elim,fun hit => (zero j (sym _ _ hit)).elim⟩
  intro datum
  obtain ⟨i,K,L,s,_⟩ := hs_exact_criterion.mp datum
  exact bad ⟨i,K,L,s⟩

#print axioms shared_four
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
