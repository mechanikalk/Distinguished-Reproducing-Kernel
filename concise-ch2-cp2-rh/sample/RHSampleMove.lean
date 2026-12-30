import RHLiveMeasurements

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


/-- If an input and its image share a contact, their rows coincide.
    Follow the two shared tests backwards to fix the base row too. -/
theorem sample_moves (sym : ∀ x y, Q x y → Q y x) (h : KeepsShared Q a v)
    (av : ContactPath Q a v a v) (neq : ¬ Contact.Row Q a v)
    (kt : Q k t) (ky : ContactPath Q a v k y) : ¬ Q y t := by
  intro yt
  have same := ge_touch (frame_direction.mp ((ky.1 k).mp (.inl am_refl))) kt yt
  have m := shared_send sym h
  rcases ky.2 with ⟨blank,_⟩|⟨z,_,⟨_,i,_,ai,zi,_⟩,_,j,_,zj,kj,_⟩
  · exact blank t kt
  obtain ⟨c,zc⟩ := h.1 z
  have fix := inward_across sym m ky same zc kj zj
  exact neq (inward_across sym m zc fix av zi ai)

/-- A single change moving its base gives a live reference in
    the same direction that misses any specified positive entry. -/
theorem sample_move (sym : ∀ x y, Q x y → Q y x) (h : KeepsShared Q a v)
    (av : ContactPath Q a v a v) (neq : ¬ Contact.Row Q a v)
    (kt : Q k t) : ∃ y s, Contact.A Q k y ∧ Q y s ∧ ¬ Q y t := by
  have m := shared_send sym h
  obtain ⟨y,ky⟩ := h.1 k
  obtain ⟨s,ts⟩ := m.2.1 t
  exact ⟨y,s,(ky.1 k).mp (.inl am_refl),m.2.2.2.2 ky ts kt,sample_moves sym h av neq kt ky⟩

/-- Returning the missing diagonal of x retains its contact with t.
    Repeating a change takes t to this return, which misses x.
    Hence that change moves its base. -/
theorem sample_shift (sym : ∀ x y, Q x y → Q y x) (xt : Q x t)
    (tx : Contact.A Q x t) (miss : ¬ Q x x) (h : ReturnedCell Q x x v)
    (ki : Q k i) : ∃ y s, Contact.A Q k y ∧ Q y s ∧ ¬ Q y i := by
  obtain ⟨a,_,_,change,ta,av⟩ := exact_twice sym h ((h.1 t tx).mp xt) tx (sym _ _ xt)
  have keep := exact_shared change
  refine sample_move sym keep av ?_ ki
  intro same
  have fixed := inward_fixed sym keep.1 (shared_send sym keep) av same ta
  exact miss (h.2.1.mpr ((same x).mp ((fixed x).mp (sym _ _ xt))))

#print axioms sample_moves
#print axioms sample_move
#print axioms sample_shift
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
