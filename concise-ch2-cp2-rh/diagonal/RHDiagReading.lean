import RHDiagTransfer
import RHEarlyConjRead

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

/-- Every live reference has access to its entire direction by
    paired changes, including rows without self-contact. -/
theorem diag_reach (sym : ∀ x y, Q x y → Q y x) (norm : Normalizes Q)
    (kt : Q k t) (a : X) (ka : Contact.A Q k a) :
    Origin Q a ∨ ∃ H G, sc_pair Q H G ∧ H k a := by
  rcases echo_cases sym norm kt a with z|⟨i,ai⟩
  · exact .inl z
  exact .inr (echo_move sym norm kt ka ai)

/-- Total cell reproduction precedes both displacements and turns.
    For a blank second input the whole comparison reads the blank. -/
theorem diag_whole (r : ∀ k x, Q k x ↔ EchoContact Q k x)
    (zero : Origin Q o)
    (ee : Q e e)
    (fe : ∀ b, Contact.A Q f b → ¬ Q e b)
    (probe : ∀ k x, (∃ t, Contact.A Q k t ∧ Q x t) ∨ ∀ t, Contact.A Q k t → ¬ Q x t) : WholeReading Q e := by
  obtain ⟨sym,norm⟩ := echo_contact.mpr r
  have run := echo_run sym norm ee fe
  have off : ¬ ∀ t, Contact.A Q e t := fun all => fe e (local_incidence (all f)) ee
  refine (raw_whole sym ee).mpr ⟨run,?_⟩
  intro x y
  rcases echo_cases sym norm ee y with blank|⟨i,yi⟩
  · exact ⟨o,raw_of_match sym ee run (.inr (fun ⟨t,_,ot⟩ => zero t ot))
      (fun _ _ _ a b _ _ => ⟨fun h => (blank a (sym _ _ h)).elim,
        fun h => (zero b (sym _ _ h)).elim⟩)⟩
  have vis : sx_quiet Q y x ∨ ∃ H G i, sc_pair Q H G ∧ H y i ∧ Q x i := by
    rcases probe y x with ⟨t,yt,xt⟩|miss
    · obtain ⟨_,_,g,h⟩ := echo_move sym norm yi yt (sym _ _ xt)
      exact .inr ⟨_,_,t,g,h,xt⟩
    exact .inl ((spin_quiet sym).mpr miss)
  obtain ⟨a,ea,m⟩ := spin_name sym ee off run zero ee vis
  exact ⟨a,raw_of_match sym ee run ea m⟩

/-- At a point contacting e, a raw value on the first axis is
    exactly the projection in that point's direction. -/
theorem diag_read (sym : ∀ x y, Q x y → Q y x) (norm : Normalizes Q)
    (ee : Q e e) (whole : WholeReading Q e) (ke : Q k e) (ea : Contact.A Q e a) :
    Contact.Match Q k x e a ↔ Contact.Agree Q k x a := by
  have unit := early_unit_match sym ee whole ke ea
  have test := spin_agree (x:=x) (y:=a) sym (diag_reach sym norm ke)
  exact ⟨fun m => test.mp (raw_chain m (raw_flip unit)),
    fun h => raw_chain (test.mpr h) unit⟩

#print axioms diag_reach
#print axioms diag_whole
#print axioms diag_read
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
