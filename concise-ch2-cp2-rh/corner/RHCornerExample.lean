import RHCornerFinite
import RHDiagLaws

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

/-- The exceptional alternative is attained. The four-point model
    satisfies all common tests, exact point recognition, and even
    forward agreement, but no mark carries a solution. -/
theorem corner_example :
    ∃ (Q : Bool × Bool → Bool × Bool → Prop) (e : Bool × Bool),
    ((∀ k x, Q k x ↔ EchoContact Q k x) ∧ Q e e ∧
    (∀ k x, ∃ a, Contact.A Q k a ∧ Contact.Agree Q k x a) ∧
    (∀ a b, ¬ Contact.A Q a b → ∃ t, Q a t ∧ Q b t) ∧
    (∀ a b u v, ContactPath Q e a e a → ContactPath Q e b e b →
      ContactPath Q e a b u → ContactPath Q e b a v → Contact.Row Q u v) ∧
    ∃ f, Q f f ∧ (∀ b, Contact.A Q f b → ¬ Q e b) ∧
    (∀ i j, Contact.Agree Q e i j → Contact.Agree Q f i j → Contact.Row Q i j) ∧
    ∀ d, Q d e → Q d f →
    (∀ k a b, Q k e → CrossReading Q e f k e a b → CrossReading Q e f d e a b) ∧
    (∀ a b z u v, CrossReading Q e f d a b z → CrossReading Q e f d e a u →
      CrossReading Q e f d e z v → CrossReading Q e f d u b v)) ∧
    (∀ x k, Contact.Row Q x k ↔ Contact.A Q k x ∧ Contact.Agree Q k x k) ∧
    (∀ x y, Q x y → Q x x) ∧
    (∃ f, (∀ x, ∃ u, LocalStep Q e f x u) ∧
      (∀ k x a u v, Q k e → Contact.A Q e a → Contact.Agree Q k x a →
        LocalStep Q e f x u → LocalStep Q e f a v → Contact.Agree Q k u v) ∧
      (∃ d, Q d e ∧ Q d f ∧ ¬ ∃ u, PathTurn Q f e d u)) ∧
    (¬ ∃ i K L, rax_solution Q i K L) ∧ ¬ Concise.ContactInput.datum Q := by
  obtain ⟨Q,e,f,o,d,sym,ee,norm,ff,zero,_,total,send,_,fe,_,all,miss,no,bad⟩ := normalize_four
  have ef := fe.1 f (.inl (fun _ => Iff.rfl))
  have hits : Q d e ∧ Q d f := by
    obtain ⟨_,a,ae,af,_⟩ := total o
    rcases all a with rfl|rfl|rfl|rfl
    · exact (zero _ ae).elim
    · exact (ef af).elim
    · exact (ef (sym _ _ ae)).elim
    exact ⟨ae,af⟩
  obtain ⟨de,df⟩ := hits
  have dd : Q d d := by
    obtain ⟨t,dt,dir,_⟩ := normalize_target sym norm de
    have ad := frame_direction.mp ((dir d).mp (.inl (fun _ => Iff.rfl)))
    rcases all t with rfl|rfl|rfl|rfl
    · exact (zero _ (sym _ _ dt)).elim
    · exact (ge_touch ad de ee d).mpr (sym _ _ de)
    · exact (ge_touch ad df ff d).mpr (sym _ _ df)
    exact dt
  obtain ⟨meet,split,cell,both⟩ := corner_finite sym zero ee ff fe.1 de df dd all
  obtain ⟨project,join,cycle⟩ := corner_dense (e:=e) sym zero meet split cell
  have r := echo_contact.mp ⟨sym,norm⟩
  refine ⟨Q,e,⟨r,ee,project,join,cycle,f,ff,fe.1,both,?_⟩,
    fun x k => normalize_point sym norm k x,
    fun x y xy => (split x).resolve_left (fun z => z y xy),
    ⟨f,total,send,d,de,df,miss⟩,no,bad⟩
  intro k ke kf
  exact diag_laws r zero ee fe.1 both ke kf total (fun l x a u v le _ => send l x a u v le)

#print axioms corner_example
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
