import RHSharedTests
import RHInwardMotion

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

/-- This is the candidate second slot, defined by the entire column.
    All names of a matching row are allowed. -/
def SharedColumn (Q : X → X → Prop) (e a t s : X) :=
  (∀ k, Contact.A Q k t → Contact.A Q k s) ∧
  (Origin Q t → Origin Q s) ∧
  ∀ x u, ContactPath Q e a x u → Q x t → Q u s

/-- Two replacements for a test that make even one common hit
    are the same row. Only (4) and symmetry enter this step. -/
theorem shared_pin (sym : ∀ x y, Q x y → Q y x)
    (hs : ∀ k, Contact.A Q k t → Contact.A Q k s)
    (hr : ∀ k, Contact.A Q k t → Contact.A Q k r)
    (us : Q u s) (ur : Q u r) : Contact.Row Q s r :=
  ge_touch (frame_direction.mp (hr s (local_incidence (hs t (.inl (fun _ => Iff.rfl))))))
    (sym _ _ us) (sym _ _ ur)

/-- Use a single incident row twice. Pair it in turn with each
    incident row. The first hit pins every resulting test to the
    same row. For a blank the original name itself suffices. -/
theorem shared_column (sym : ∀ x y, Q x y → Q y x) (h : KeepsShared Q e a) (t : X) :
    ∃ s, SharedColumn Q e a t s := by
  obtain ⟨_,_,p⟩ := h.1 t
  rcases p with ⟨zero,_⟩|⟨_,_,_,_,i,_,_,ti,_⟩
  · exact ⟨t,fun _ l => l,fun l => l,fun x _ _ xt => (zero x (sym _ _ xt)).elim⟩
  obtain ⟨u,iu⟩ := h.1 i
  have it := sym _ _ ti
  obtain ⟨s,hs,us,_⟩ := h.2 i i t u u it it iu iu
  refine ⟨s,hs,fun z => (z i ti).elim,?_⟩
  intro y v yv yt
  obtain ⟨r,hr,ur,vr⟩ := h.2 i y t u v it yt iu yv
  exact (rw_column sym (shared_pin sym hs hr us ur)).mpr vr

theorem shared_name (sym : ∀ x y, Q x y → Q y x)
    (ts : SharedColumn Q e a t s) (sr : Contact.Row Q s r) : SharedColumn Q e a t r :=
  ⟨fun k kt => frame_direction.mpr (am_along (frame_direction.mp (ts.1 k kt)) sr),
    fun z i ri => ts.2.1 z i ((sr i).mpr ri),
    fun x u xu xt => (rw_column sym sr).mp (ts.2.2 x u xu xt)⟩

theorem shared_send (sym : ∀ x y, Q x y → Q y x) (h : KeepsShared Q e a) :
    Transmits Q (ContactPath Q e a) (SharedColumn Q e a) :=
  ⟨h.1,shared_column sym h,fun p => ⟨fun k => (p.1 k).mp,inward_blank p⟩,
    fun p => ⟨p.1,p.2.1⟩,fun l r => r.2.2 _ _ l⟩

#print axioms SharedColumn
#print axioms shared_pin
#print axioms shared_column
#print axioms shared_name
#print axioms shared_send
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
