import RHEchoInputs
import RHNormalizeCriterion

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d i j k l m n p q r s t u v w x y z : X}
variable {K L : X → X → X → Prop} {g h : X} {sign : Bool}
variable {A B C R S T U V W H G : X → X → Prop}

/-- The two incidence questions can be answered on an actual solution.
    Only this reverse implication uses the solution. -/
theorem echo_queries (s : Q e e ∧ ∃ K L, rax_solution Q e K L) :
    (∀ k x, (∃ t, Contact.A Q k t ∧ Q x t) ∨ ∀ t, Contact.A Q k t → ¬ Q x t) ∧
    (∀ a b, ¬ Contact.A Q a b → ∃ t, Q a t ∧ Q b t) := by
  obtain ⟨sym,ee,p,_⟩ := normalize_criterion.mp s
  have project := self_project (contact_direction_iff.mpr s)
  obtain ⟨_,K,L,sol⟩ := s
  obtain ⟨_,_,_,_,_,w,_⟩ := au_criterion.mp (rax_solution_iff.mp sol)
  refine ⟨?_,fun a b off => (self_dichotomy w a b).resolve_left off⟩
  intro k x
  obtain ⟨a,ka,xa⟩ := project k x
  rcases echo_cases sym p ee a with z|⟨b,ab⟩
  · exact .inr (fun t kt xt => z t ((xa t kt).mp xt))
  obtain ⟨v,av,dirs,_⟩ := normalize_target sym p ab
  have kv := (dirs k).mp ka
  exact .inl ⟨v,kv,(xa v kv).mpr av⟩

theorem echo_needed (s : Q e e ∧ ∃ K L, rax_solution Q e K L) :
    (∀ k x, Q k x ↔ EchoContact Q k x) ∧ Q e e ∧
    (∀ k x, (∃ t, Contact.A Q k t ∧ Q x t) ∨ ∀ t, Contact.A Q k t → ¬ Q x t) ∧
    (∀ a b, ¬ Contact.A Q a b → ∃ t, Q a t ∧ Q b t) ∧
    ∃ f o, Q f f ∧ (∀ t, ¬ Q o t) ∧ (∀ b, Contact.A Q f b → ¬ Q e b) ∧
    (∀ i j, Contact.Agree Q e i j → Contact.Agree Q f i j → Contact.Row Q i j) ∧
    (∀ x t, Contact.A Q e t → Q x t → ∃ v, PathTurn Q f e x v) ∧
    (∀ k x a u v t, Q k e → Contact.A Q f t → Q k t → Contact.A Q e a →
      Contact.Agree Q k x a → LocalStep Q e f x u → LocalStep Q e f a v → Contact.Agree Q k u v) := by
  obtain ⟨probe,join⟩ := echo_queries s
  obtain ⟨sym,ee,p,f,ff,each,send⟩ := normalize_criterion.mp s
  obtain ⟨_,fe,_,eq,o,z,_⟩ := shared_motion (Q:=Q) (e:=e) (f:=f)
    ⟨sym,ee,normalize_shared sym p ee,fun k x _ => normalize_point sym p k x,ff,
      normalize_visible sym p ee ff,each,send⟩
  refine ⟨echo_contact.mp ⟨sym,p⟩,ee,probe,join,f,o,ff,z,fe.1,lift_two_axes eq,?_,?_⟩
  · intro x _ _ _
    obtain ⟨_,v,_,xv⟩ := each x
    exact ⟨v,xv⟩
  exact fun k x a u v _ ke _ _ => send k x a u v ke

#print axioms echo_queries
#print axioms echo_needed
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
