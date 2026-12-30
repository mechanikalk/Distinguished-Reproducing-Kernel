import RHEchoPath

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

/-- Re-read a contact in reverse order through a single representative v.
    It must represent the reading of x at k and accept the same
    comparison test from every live point of the direction. -/
def EchoContact (Q : X → X → Prop) (k x : X) :=
  ∃ v, Q v k ∧ Contact.Agree Q k x v ∧
    ∀ y, Contact.A Q k y → (∃ t, Q y t) →
      ∃ a, Contact.A Q a v ∧ KeepsShared Q a v ∧ ContactPath Q a v y a

/-- This implication needs no law on Q. -/
theorem echo_reverse (h : EchoContact Q k x) : Q x k := by
  obtain ⟨v,vk,read,_⟩ := h
  exact (read k (.inl (fun _ => Iff.rfl))).mpr vk

theorem echo_symmetry (r : ∀ k x, Q k x → EchoContact Q k x) :
    ∀ k x, Q k x → Q x k := fun k x hit => echo_reverse (r k x hit)

theorem echo_normal (r : ∀ k x, Q k x → EchoContact Q k x) : Normalizes Q := by
  rintro k y ky ⟨x,kx⟩ live
  obtain ⟨v,vk,_,gen⟩ := r k x kx
  obtain ⟨a,av,p,ya⟩ := gen y ky live
  exact ⟨a,v,av,echo_symmetry r v k vk,p,ya⟩

/-- The same representative works for the whole contact row.
    Its own direction is forced by the return and it is unique on rows. -/
theorem echo_row (sym : ∀ k x, Q k x → Q x k) (p : Normalizes Q) (kt : Q k t) :
    ∃ v, Q v k ∧ Contact.A Q k v ∧
      (∀ x, Q k x ↔ Contact.Agree Q k x v) ∧
      (∀ w, Contact.A Q k w → Q w k → Contact.Row Q v w) ∧
      ∀ y, Contact.A Q k y → (∃ t, Q y t) →
        ∃ a, Contact.A Q a v ∧ KeepsShared Q a v ∧ ContactPath Q a v y a := by
  obtain ⟨v,kv,dirs,only⟩ := normalize_target sym p kt
  have vk := sym _ _ kv
  refine ⟨v,vk,(dirs k).mp (.inl (fun _ => Iff.rfl)),?_,
    fun w kw wk => only w kw (sym _ _ wk),?_⟩
  · intro x
    exact ⟨fun kx => (frame_directional sym).mpr (rb_shift_meet sym (sym _ _ kx) vk),
      fun h => sym _ _ ((h k (.inl (fun _ => Iff.rfl))).mpr vk)⟩
  rintro y ky ⟨t,yt⟩
  obtain ⟨a,h,ya,av⟩ := echo_path sym p vk (local_incidence ((dirs y).mp (local_incidence ky))) yt
  exact ⟨a,(av.1 a).mp (.inl (fun _ => Iff.rfl)),h,ya⟩

/-- Preserving each positive contact already recovers the full
    equality of the two contact tables. -/
theorem echo_contact :
    ((∀ x y, Q x y → Q y x) ∧ Normalizes Q) ↔
    (∀ k x, Q k x ↔ EchoContact Q k x) := by
  constructor
  · rintro ⟨sym,p⟩ k x
    refine ⟨fun kx => ?_,fun h => sym _ _ (echo_reverse h)⟩
    obtain ⟨v,vk,_,read,_,gen⟩ := echo_row sym p kx
    exact ⟨v,vk,(read x).mp kx,gen⟩
  intro h
  have r := fun k x => (h k x).mp
  exact ⟨echo_symmetry r,echo_normal r⟩

#print axioms EchoContact
#print axioms echo_reverse
#print axioms echo_symmetry
#print axioms echo_normal
#print axioms echo_row
#print axioms echo_contact
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
