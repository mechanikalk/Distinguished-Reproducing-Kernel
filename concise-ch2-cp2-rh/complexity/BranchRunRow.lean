import BranchRunBundle

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin)

variable {X : Type} {Q M D P R S T : X → X → Prop}
variable {K L : X → X → X → Prop} {e o f a b c d n t u v x y z : X}

variable {A B U V W : X → X → Prop} {i j k m : X}
variable {F G H : (X → X → Prop) → Prop} {l p q h : X}
variable {Y Z C E : X → X → Prop}

/-- Replacing either count by a name of the same row preserves
    the run with all its available tables and its output. -/
theorem branch_run_row (w : rw_marked Q e o f M D P) :
    let equal := fun A B : X → X → Prop => ∀ i j, A i j ↔ B i j
    let move := fun (A : X → X → Prop) i j => ∀ k, A i k ↔ Q j k
    let stage := fun d x T => SameViews Q T ∧ ∃ a, move T e a ∧ rpow_at Q e o a d x
    let level := fun d R T => SameViews Q R ∧ ∃ x, move R e x ∧ stage d x T
    let stable := fun F : (X → X → Prop) → Prop => ∀ U V, equal U V → (F U ↔ F V)
    let binary := fun d R (F : (X → X → Prop) → Prop) =>
      stable F ∧ ∀ U, level d R U → F U ∨ ¬ F U
    let derives := fun d R (Y Z : (((X → X → Prop) → Prop) → X → X → Prop)) =>
      ∀ F G, binary d R F → binary d R G → equal (Y F) (Y G) → equal (Z F) (Z G)
    let put := fun d R (L : (((X → X → Prop) → Prop) → X → X → Prop) → Prop) V W =>
      L W ∨ derives d R V W
    let combines := fun d R (Y Z V : (((X → X → Prop) → Prop) → X → X → Prop)) =>
      ∀ F G, binary d R F → binary d R G →
        equal (Y F) (Y G) → equal (Z F) (Z G) → equal (V F) (V G)
    let reads := fun d R (M : (((X → X → Prop) → Prop) → X → X → Prop)) (B : ((X → X → Prop) → Prop) → Prop) =>
      (∀ F, binary d R F → B F ∨ ¬ B F) ∧
      ∀ F G, binary d R F → binary d R G → equal (M F) (M G) → (B F ↔ B G)
    let runs := fun d R k h L W =>
      ∀ P : X → X → ((((X → X → Prop) → Prop) → X → X → Prop) → Prop) → (((X → X → Prop) → Prop) → X → X → Prop) → Prop,
        (∀ i a S T, SameRow Q i o → SameRow Q a o → P i a S (fun _ => T)) →
        (∀ i j a (S : ((((X → X → Prop) → Prop) → X → X → Prop) → Prop)) Y Z V U,
          rc_count Q e o i → IntrinsicSum Q i e j →
          S Y → S Z → combines d R Y Z V → P i a (put d R S V) U → P j a S U) →
        (∀ i j a b (S : ((((X → X → Prop) → Prop) → X → X → Prop) → Prop)) M B Y Z V,
          rc_count Q e o i → IntrinsicSum Q i e j →
          rc_count Q e o a → IntrinsicSum Q a e b →
          S M → reads d R M B → P i a S Y → P i a S Z →
          (∀ F, binary d R F → (B F → equal (V F) (Y F)) ∧ (¬ B F → equal (V F) (Z F))) →
          P j b S V) → P k h L W
    ∀ d R k h L W, runs d R k h L W →
      ∀ i a, SameRow Q k i → SameRow Q h a → runs d R i a L W := by
  intro equal move stage level stable binary derives put combines reads runs d R k h L W path
  refine path (fun k h S V => ∀ i a, SameRow Q k i → SameRow Q h a → runs d R i a S V) ?_ ?_ ?_
  · intro i a S T io ao k h ik ah P base _ _
    exact base k h S T (am_trans (am_rev ik) io) (am_trans (am_rev ah) ao)
  · intro i j a S Y Z V U hi step y z pair ih k h jk ah P base join ask
    exact join i k h S Y Z V U hi ((ag_rows w am_refl am_refl jk).mp step) y z pair
      (ih i h am_refl ah P base join ask)
  intro i j a b S M B Y Z V hi step ha next m bit left right answer k h jk bh P base join ask
  exact ask i k a h S M B Y Z V hi ((ag_rows w am_refl am_refl jk).mp step)
    ha ((ag_rows w am_refl am_refl bh).mp next) m bit
    (left i a am_refl am_refl P base join ask) (right i a am_refl am_refl P base join ask) answer

#print axioms branch_run_row
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
