import RHEchoMatch
import RHIncidenceMatch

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


/-- Every point has an image. Each old test has a representative
    retaining its directions and the very same comparison readings. -/
def ExactChange (Q : X → X → Prop) (a v : X) :=
  (∀ x, ∃ u, ContactPath Q a v x u) ∧
  ∀ t, ∃ s, (∀ k, Contact.A Q k t → Contact.A Q k s) ∧
    ∀ x u, ContactPath Q a v x u → PathMatch Q a x t u s

/-- A representative reads the given cell in reverse and agrees
    on the whole direction. Unless blank, it is reached by a
    repeatable comparison from each live input of the direction.
    Only the first step y to a is requested. -/
def ReturnedCell (Q : X → X → Prop) (k x v : X) :=
  Contact.Agree Q k x v ∧ (Q k x ↔ Q v k) ∧
  ((∀ t, ¬ Q v t) ∨ ∀ y s, Contact.A Q k y → Q y s →
    ∃ a, Contact.A Q a v ∧ ContactPath Q a v y a ∧ ExactChange Q a v)

/-- Identity paths exist at the base of any total change. -/
theorem exact_identity (p : ExactChange Q a v) (x : X) : ContactPath Q a a x x := by
  obtain ⟨_,path⟩ := p.1 x
  exact incidence_lift (repeat_paired.mpr (sc_refl Q)) rfl rfl path

/-- Even before symmetry, exact comparison recovers ordinary contact. -/
theorem exact_shared (p : ExactChange Q a v) : KeepsShared Q a v := by
  refine ⟨p.1,?_⟩
  intro x y t u w xt yt xu yw
  obtain ⟨s,dirs,read⟩ := p.2 t
  have id := exact_identity p
  exact ⟨s,dirs,(read x u xu a x u (id a) (id x) (id u)).mp xt,
    (read y w yw a y w (id a) (id y) (id w)).mp yt⟩

/-- Returning only positive entries suffices for the original
    contact equation, including its reverse implication. -/
theorem exact_echo (r : ∀ k x, Q k x → ∃ v, ReturnedCell Q k x v) :
    ∀ k x, Q k x ↔ EchoContact Q k x := by
  have go (k x : X) (kx : Q k x) : EchoContact Q k x := by
    obtain ⟨v,agree,hit,out⟩ := r k x kx
    have vk := hit.mp kx
    have run := out.resolve_left (fun z => z k vk)
    refine ⟨v,vk,agree,?_⟩
    rintro y ky ⟨s,ys⟩
    obtain ⟨a,av,ya,p⟩ := run y s ky ys
    exact ⟨a,av,exact_shared p,ya⟩
  exact echo_contact.mp ⟨echo_symmetry go,echo_normal go⟩

#print axioms ExactChange
#print axioms ReturnedCell
#print axioms exact_identity
#print axioms exact_shared
#print axioms exact_echo
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
