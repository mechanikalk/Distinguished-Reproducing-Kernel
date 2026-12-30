import RHSharedCriterion
import RHInwardClosure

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

/-- Keep the two conventions for the signed and named presentation
    separate from the normalized criterion. -/
theorem shared_mark :
    (∃ K L, rax_solution Q e K L ∧ DistinctAxis Q e) ↔
    let T := PathLevel Q e
    (Q e e ∨ ∀ x y, Q x y ↔ PathOpposite T e x y) ∧
    (∀ x y, Contact.A T e x → Contact.Row T y x → y=x) ∧
    (∀ x y, T x y → T y x) ∧ T e e ∧
    (∀ x, Contact.A T e x → SharedReturn T e x) ∧
    (∀ k x, T k e → (Contact.Row T x k ↔ Contact.A T k x ∧ Contact.Agree T k x k)) ∧
    ∃ f, T f f ∧
    (∀ x, Contact.A T f x →
      (∀ a i, ContactPath T e a e a → ContactPath T e a f i → ¬ T i x) → ∀ i, ¬ T x i) ∧
    (∀ x, ∃ u v, LocalStep T e f x u ∧ PathTurn T f e x v) ∧
    (∀ k x a u v, T k e → Contact.A T e a → Contact.Agree T k x a →
      LocalStep T e f x u → LocalStep T e f a v → Contact.Agree T k u v) := by
  refine inward_mark.trans ?_
  exact and_congr Iff.rfl (and_congr Iff.rfl (inward_criterion.symm.trans shared_criterion))

theorem shared_datum :
    Concise.ContactInput.datum Q ↔ ∃ e, let T := PathLevel Q e
    (Q e e ∨ ∀ x y, Q x y ↔ PathOpposite T e x y) ∧
    (∀ x y, Contact.A T e x → Contact.Row T y x → y=x) ∧
    (∀ x y, T x y → T y x) ∧ T e e ∧
    (∀ x, Contact.A T e x → SharedReturn T e x) ∧
    (∀ k x, T k e → (Contact.Row T x k ↔ Contact.A T k x ∧ Contact.Agree T k x k)) ∧
    ∃ f, T f f ∧
    (∀ x, Contact.A T f x →
      (∀ a i, ContactPath T e a e a → ContactPath T e a f i → ¬ T i x) → ∀ i, ¬ T x i) ∧
    (∀ x, ∃ u v, LocalStep T e f x u ∧ PathTurn T f e x v) ∧
    (∀ k x a u v, T k e → Contact.A T e a → Contact.Agree T k x a →
      LocalStep T e f x u → LocalStep T e f a v → Contact.Agree T k u v) :=
  hs_exact_criterion.trans (exists_congr fun _ => shared_mark)

/-- The archived frame and simultaneous motion requirement follow
    from the point comparisons. The recovered mark i can depend on
    the presentation. Every frame uses the same blank. -/
theorem shared_recover_frame (h : let T := PathLevel Q e
    (Q e e ∨ ∀ x y, Q x y ↔ PathOpposite T e x y) ∧
    (∀ x y, Contact.A T e x → Contact.Row T y x → y=x) ∧
    (∀ x y, T x y → T y x) ∧ T e e ∧
    (∀ x, Contact.A T e x → SharedReturn T e x) ∧
    (∀ k x, T k e → (Contact.Row T x k ↔ Contact.A T k x ∧ Contact.Agree T k x k)) ∧
    ∃ f, T f f ∧
    (∀ x, Contact.A T f x →
      (∀ a i, ContactPath T e a e a → ContactPath T e a f i → ¬ T i x) → ∀ i, ¬ T x i) ∧
    (∀ x, ∃ u v, LocalStep T e f x u ∧ PathTurn T f e x v) ∧
    (∀ k x a u v, T k e → Contact.A T e a → Contact.Agree T k x a →
      LocalStep T e f x u → LocalStep T e f a v → Contact.Agree T k u v)) :
    ∃ i o, sgl_frame Q i o (FrameShift Q i) ∧
      (∀ D, pmv_pair Q D D → sgl_row Q i D) ∧
      (∀ x, Origin Q x ↔ x = o) ∧
      ∀ a N, sgl_frame Q i a N → ∀ x u y, N x u → FrameShift Q i x y → SameRow Q u y := by
  have d := (shared_datum (Q:=Q)).mpr ⟨e,h⟩
  obtain ⟨i,o,fr,row,zero,_,agree⟩ := (recovery_frame (Q:=Q)).mp (recovery_datum.mp d)
  exact ⟨i,o,fr,row,zero,agree⟩

#print axioms shared_mark
#print axioms shared_datum
#print axioms shared_recover_frame
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
