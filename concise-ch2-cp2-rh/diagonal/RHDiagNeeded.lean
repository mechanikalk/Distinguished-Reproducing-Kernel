import RHDiagInputs
import RHEchoTests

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

/-- Recover the tests from the solution. Commutation is proved from
    the turns on a single direction, before using any scalar field. -/
theorem diag_needed (s : Q e e ∧ ∃ K L, rax_solution Q e K L) :
    (∀ k x, Q k x ↔ EchoContact Q k x) ∧ Q e e ∧
    (∀ k x, (∃ t, Contact.A Q k t ∧ Q x t) ∨ ∀ t, Contact.A Q k t → ¬ Q x t) ∧
    (∀ a b, ¬ Contact.A Q a b → ∃ t, Q a t ∧ Q b t) ∧
    (∀ a b u v, ContactPath Q e a e a → ContactPath Q e b e b →
      ContactPath Q e a b u → ContactPath Q e b a v → Contact.Row Q u v) ∧
    ∃ f o d c, Q f f ∧ (∀ t, ¬ Q o t) ∧ (∀ b, Contact.A Q f b → ¬ Q e b) ∧
    (∀ i j, Contact.Agree Q e i j → Contact.Agree Q f i j → Contact.Row Q i j) ∧
    Q d e ∧ Q d f ∧ Q c e ∧ (∀ t, Contact.A Q d t → ¬ Q c t) ∧
    (∀ k a b, Q k e → CrossReading Q e f k e a b → CrossReading Q e f d e a b) ∧
    (∀ a b z u v, CrossReading Q e f d a b z → CrossReading Q e f d e a u →
      CrossReading Q e f d e z v → CrossReading Q e f d u b v) := by
  obtain ⟨probe,join⟩ := echo_queries s
  obtain ⟨sym,ee,norm,f,ff,each,send⟩ := normalize_criterion.mp s
  obtain ⟨_,across,_,eq,o,zero,_⟩ := shared_motion (Q:=Q) (e:=e) (f:=f)
    ⟨sym,ee,normalize_shared sym norm ee,fun k x _ => normalize_point sym norm k x,ff,
      normalize_visible sym norm ee ff,each,send⟩
  have r := echo_contact.mp ⟨sym,norm⟩
  have fe := across.1
  have both := lift_two_axes eq
  have total := (lift_equality.mp eq).1
  obtain ⟨_,d,de,df,_⟩ := total o
  obtain ⟨_,c,_,dc⟩ := each d
  have ce := ((incidence_match sym ee (normalize_axis sym norm ee)).mpr
    (dc.2 f e ff ee fe) Eq Eq (repeat_paired.mpr (sc_refl Q)) c f rfl rfl).mpr (sym _ _ df)
  have test := fun k x a u v (ke : Q k e) (_ : k = d ∨ Contact.A Q f x) =>
    send k x a u v ke
  have turn (x : X) (_ : Contact.A Q d x) : ∃ v, PathTurn Q f e x v := by
    obtain ⟨_,v,_,xv⟩ := each x
    exact ⟨v,xv⟩
  have comm := diag_line r zero ee ff fe probe join both de df test turn
  exact ⟨r,ee,probe,join,(diag_products r ee).mp comm.1,f,o,d,c,ff,zero,fe,both,
    de,df,ce,dc.1,diag_laws r zero ee fe both de df total test⟩

#print axioms diag_needed
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
