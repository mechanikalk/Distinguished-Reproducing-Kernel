import BranchRecordBundle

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

/-- Crossing the paired reading back gives the square. On products
    marked by recovered powers, equality of these squares recovers
    the entire original distinction. -/
theorem branch_mark_return (w : rw_marked Q e o f M D P) (ee : Q e e)
    (back : ∀ i j, Q i j ↔ Links L i j)
    (face : ∀ t u, IntrinsicSum Q t u o ↔ ∀ x, Links K t x ↔ Q u x)
    (sq : ∀ i j, ReadThrough Q (Links K) (Links K) i j ↔ Q i j)
    (miss : ¬ Links K e e) :
    let equal := fun A B : X → X → Prop => ∀ i j, A i j ↔ B i j
    let move := fun (A : X → X → Prop) i j => ∀ k, A i k ↔ Q j k
    let stage := fun d x T => SameViews Q T ∧ ∃ a, move T e a ∧ rpow_at Q e o a d x
    let level := fun d R T => SameViews Q R ∧ ∃ x, move R e x ∧ stage d x T
    let stable := fun F : (X → X → Prop) → Prop => ∀ U V, equal U V → (F U ↔ F V)
    let binary := fun d R (F : (X → X → Prop) → Prop) =>
      stable F ∧ ∀ U, level d R U → F U ∨ ¬ F U
    let derives := fun d R (Y Z : (((X → X → Prop) → Prop) → X → X → Prop)) =>
      ∀ F G, binary d R F → binary d R G → equal (Y F) (Y G) → equal (Z F) (Z G)
    let marks := fun t i A => SameViews Q A ∧ ∃ a, move A e a ∧ rpow_at Q e o t i a
    let small := fun t d R b (W : (((X → X → Prop) → Prop) → X → X → Prop)) =>
      ∀ F, binary d R F → ∃ i, rc_count Q e o i ∧ ro_less Q e o i b ∧ marks t i (W F)
    let opposite := fun x y => ∃ a b c g,
      ap_value Q e o x e a ∧ ap_value Q e o x f b ∧
      ap_value Q e o y e c ∧ ap_value Q e o y f g ∧
      IntrinsicSum Q a c o ∧ IntrinsicSum Q b g o
    let cross := fun (U : X → X → Prop) i j => ∃ x, opposite i x ∧ U x j
    let paired := fun U => ReadThrough Q U (cross U)
    let across := fun (W : ((X → X → Prop) → Prop) → X → X → Prop) F => paired (W F)
    ∀ t, IntrinsicSum Q e e t → ∀ d R b W, small t d R b W →
      (∀ F, binary d R F → SameViews Q (W F) ∧ SameViews Q (across W F) ∧
        equal (cross (across W F)) (ReadThrough Q (W F) (W F))) ∧
      derives d R W (across W) ∧ derives d R (across W) W := by
  intro equal move stage level stable binary derives marks small opposite cross paired across
  intro t two d R b W bound
  have read := branch_paired_reading w ee back face sq miss
  have pair := (branch_marks w ee t two).2.2.2
  have same (F G : (X → X → Prop) → Prop) (f : binary d R F) (g : binary d R G) :
      equal (across W F) (across W G) ↔ equal (W F) (W G) := by
    obtain ⟨i,_,_,u⟩ := bound F f
    obtain ⟨j,_,_,v⟩ := bound G g
    have squares := ((read _ u.1).2.2.2 _ v.1).2.1
    exact squares.trans (pair i j _ _ u v).2.1
  refine ⟨?_,fun F G f g => (same F G f g).mpr,fun F G f g => (same F G f g).mp⟩
  intro F f
  obtain ⟨_,_,_,u⟩ := bound F f
  have law := read _ u.1
  exact ⟨u.1,law.1,law.2.2.1⟩

#print axioms branch_mark_return
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
