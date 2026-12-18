import RHEchoContact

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

/-- A single live reference suffices to classify every row. -/
theorem echo_cover (sym : ∀ x y, Q x y → Q y x) (p : Normalizes Q)
    (et : Q e t) (x : X) : ContactPath Q e e x x := by
  obtain ⟨a,h,ea,ae⟩ := echo_path sym p et (.inl (fun _ => Iff.rfl)) et
  have m := shared_send sym h
  obtain ⟨u,xu⟩ := m.1 x
  obtain ⟨v,uv⟩ := m.1 u
  have xv := inward_fixed sym h.1 (inward_chain m m) ⟨e,ae,ea⟩
    (fun _ => Iff.rfl) (show ∃ i, ContactPath Q a e x i ∧ ContactPath Q a e i v from ⟨u,xu,uv⟩)
  exact normalize_route (inward_name uv (fun i => (xv i).symm)) (fun _ => Iff.rfl)

theorem echo_cases (sym : ∀ x y, Q x y → Q y x) (p : Normalizes Q)
    (et : Q e t) (x : X) : Origin Q x ∨ ∃ u, Q x u := by
  rcases (echo_cover sym p et x).2 with ⟨z,_⟩|⟨_,_,_,_,s,_,_,xs,_⟩
  · exact .inl z
  exact .inr ⟨s,xs⟩

/-- Use the first slot at an actual contact of x to pin the second
    slot. No diagonal value of the reference is used. -/
theorem echo_fixed (sym : ∀ x y, Q x y → Q y x) (p : Normalizes Q)
    (et : Q e t) (m : Transmits Q H G) (ee : H e e) :
    (∀ {x u}, H x u → Contact.Row Q x u) ∧ (∀ {x u}, G x u → Contact.Row Q x u) := by
  have first {x u} (h : H x u) := inward_fixed sym (b:=e)
    (fun i => ⟨i,echo_cover sym p et i⟩) m ee (fun _ => Iff.rfl) h
  refine ⟨first,?_⟩
  intro x u xu
  rcases echo_cases sym p et x with z|⟨i,xi⟩
  · have zu := (m.2.2.2.1 xu).2 z
    exact fun j => ⟨fun h => (z j h).elim,fun h => (zu j h).elim⟩
  obtain ⟨j,ij⟩ := m.1 i
  have iu := (first ij u).mpr (m.2.2.2.2 ij xu (sym _ _ xi))
  exact ge_touch (frame_direction.mp ((m.2.2.2.1 xu).1 x (.inl (fun _ => Iff.rfl)))) xi (sym _ _ iu)

#print axioms echo_cover
#print axioms echo_cases
#print axioms echo_fixed
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
