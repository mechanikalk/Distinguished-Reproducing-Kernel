import RHCornerTransport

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

/-- Independent directions can realize any two live readings.
    Only positive contacts are needed for the two prescribed values. -/
theorem corner_join (sym : ∀ x y, Q x y → Q y x)
    (norm : Normalizes Q)
    (join : ∀ a b, ¬ Contact.A Q a b → ∃ t, Q a t ∧ Q b t)
    (ks : Q k s) (dl : Q d l) (off : ¬ Contact.A Q k d)
    (i : ∃ t, Contact.A Q k t ∧ Q a t) (j : ∃ t, Contact.A Q d t ∧ Q z t) :
    ∃ x, Contact.Agree Q k x a ∧ Contact.Agree Q d x z := by
  obtain ⟨t,kt,at'⟩ := i
  obtain ⟨u,du,zu⟩ := j
  have tu : ¬ Contact.A Q t u := by
    intro h
    have ku := (echo_line sym norm ks kt (sym _ _ at') u).mpr h
    exact off (local_incidence ((echo_line sym norm dl du (sym _ _ zu) k).mpr
      (local_incidence ku)))
  obtain ⟨x,tx,ux⟩ := join t u tu
  exact ⟨x,echo_read sym norm ks kt (sym _ _ tx) at',echo_read sym norm dl du (sym _ _ ux) zu⟩

/-- Solve a ⊕ b = z for b whenever a and z are live.
    The missing input may be blank. -/
theorem corner_right (r : ∀ k x, Q k x ↔ EchoContact Q k x)
    (zero : Origin Q o)
    (ee : Q e e)
    (ff : Q f f)
    (fe : ∀ b, Contact.A Q f b → ¬ Q e b)
    (probe : ∀ k x, (∃ t, Contact.A Q k t ∧ Q x t) ∨ ∀ t, Contact.A Q k t → ¬ Q x t)
    (join : ∀ a b, ¬ Contact.A Q a b → ∃ t, Q a t ∧ Q b t)
    (de : Q d e) (df : Q d f)
    (ea : Contact.A Q e a) (as' : Q a s) (ez : Contact.A Q e z) (zl : Q z l) :
    ∃ b, CrossReading Q e f d a b z := by
  obtain ⟨sym,norm⟩ := echo_contact.mpr r
  have off : ¬ Contact.A Q e d := fun h =>
    echo_quiet sym norm ee fe h (.inl (fun _ => Iff.rfl)) df
  obtain ⟨x,xa,xz⟩ := corner_join sym norm join ee de off
    (corner_hit sym norm ee ea as') (corner_hit sym norm de ez zl)
  obtain ⟨t,ft,xt⟩ := echo_self sym norm zero ff (probe f x)
  obtain ⟨b,eb,tb⟩ := echo_project sym norm zero de (probe d t)
  exact ⟨b,ea,eb,ez,t,x,ft,tb,xa,xt,xz⟩

/-- Solve a ⊕ e = z for a whenever z is live. -/
theorem corner_left (r : ∀ k x, Q k x ↔ EchoContact Q k x)
    (zero : Origin Q o)
    (ee : Q e e)
    (ff : Q f f)
    (fe : ∀ b, Contact.A Q f b → ¬ Q e b)
    (probe : ∀ k x, (∃ t, Contact.A Q k t ∧ Q x t) ∨ ∀ t, Contact.A Q k t → ¬ Q x t)
    (join : ∀ a b, ¬ Contact.A Q a b → ∃ t, Q a t ∧ Q b t)
    (de : Q d e) (df : Q d f)
    (ez : Contact.A Q e z) (zl : Q z l) : ∃ a, CrossReading Q e f d a e z := by
  obtain ⟨sym,norm⟩ := echo_contact.mpr r
  have off : ¬ Contact.A Q f d := fun h => fe d h (sym _ _ de)
  have fdir : Contact.A Q f f := .inl (fun _ => Iff.rfl)
  obtain ⟨x,xf,xz⟩ := corner_join sym norm join ff de off
    ⟨f,fdir,ff⟩ (corner_hit sym norm de ez zl)
  obtain ⟨a,ea,xa⟩ := echo_self sym norm zero ee (probe e x)
  exact ⟨a,ea,.inl (fun _ => Iff.rfl),ez,f,x,fdir,
    (frame_directional sym).mpr (rb_shift_meet sym (sym _ _ df) (sym _ _ de)),xa,xf,xz⟩

#print axioms corner_join
#print axioms corner_right
#print axioms corner_left
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
