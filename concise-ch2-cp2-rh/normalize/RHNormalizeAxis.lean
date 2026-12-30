import RHNormalizeRebase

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

/-- The return test at every self-contact is forced. Re-index the
    one available path at e and use the derived second step. -/
theorem normalize_shared (sym : ∀ x y, Q x y → Q y x) (p : Normalizes Q)
    (loop : Q e e) : ∀ x, Contact.A Q e x → SharedReturn Q e x := by
  intro x ex
  have cover := normalize_cover sym p loop
  rcases (cover x).2 with ⟨z,_⟩|⟨_,_,_,_,t,_,_,xt,_⟩
  · exact .inl z
  obtain ⟨a,v,_,h,xa,ae⟩ := normalize_loop sym p loop ex xt
  obtain ⟨i,ei⟩ := h.1 e
  have eq := normalize_rebase sym cover h ei
  refine .inr ⟨i,a,⟨fun y => (h.1 y).imp (fun u => (eq y u).mpr),?_⟩,
    (eq x a).mpr xa,(eq a e).mpr ae⟩
  intro b c d r s bd cd br cs
  exact h.2 b c d r s bd cd ((eq b r).mp br) ((eq c s).mp cs)

theorem normalize_axis (sym : ∀ x y, Q x y → Q y x) (p : Normalizes Q) (loop : Q e e) :
    ∀ x, Contact.A Q e x → PathAxis Q e x :=
  (inward_axis sym loop).mp ((shared_axis sym loop).mp (normalize_shared sym p loop))

/-- Every contact in the second direction is detected using paths
    anchored at the first. No local displacement or turn enters. -/
theorem normalize_visible (sym : ∀ x y, Q x y → Q y x) (p : Normalizes Q)
    (loop : Q e e) (ff : Q f f) :
    ∀ x, Contact.A Q f x →
      (∀ a i, ContactPath Q e a e a → ContactPath Q e a f i → ¬ Q i x) → ∀ i, ¬ Q x i := by
  intro x fx miss t xt
  rcases incidence_reach (normalize_axis sym p ff) fx with z|⟨_,_,r,h⟩
  · exact z t xt
  have q := repeat_paired.mpr (sc_swap sym (repeat_paired.mp r))
  obtain ⟨a,ea⟩ := q.1.1 e
  obtain ⟨i,fi⟩ := q.1.1 f
  have cover := normalize_cover sym p loop
  exact miss a i (incidence_lift q ea ea (cover e)) (incidence_lift q ea fi (cover f))
    ((q.2.2 fi h).mp ff)

#print axioms normalize_shared
#print axioms normalize_axis
#print axioms normalize_visible
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
