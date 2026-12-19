import BranchMarks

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

/-- Reassociate four whole-row readings and exchange the two middle
    factors. All the intermediate comparisons have the same views. -/
theorem branch_four (w : rw_marked Q e o f M D P) (ee : Q e e) :
    let equal := fun A B : X → X → Prop => ∀ i j, A i j ↔ B i j
    ∀ A B U V, SameViews Q A → SameViews Q B → SameViews Q U → SameViews Q V →
      equal (ReadThrough Q (ReadThrough Q A B) (ReadThrough Q U V))
        (ReadThrough Q (ReadThrough Q A U) (ReadThrough Q B V)) := by
  intro equal A B U V a b u v
  have mid : equal (ReadThrough Q B (ReadThrough Q U V)) (ReadThrough Q U (ReadThrough Q B V)) := by
    have flip := branch_product_congr (Q:=Q) (branch_commute w ee b u)
      (show equal V V from fun _ _ => Iff.rfl)
    exact fun i j => (views_associate b u v w.1 i j).symm.trans
      ((flip i j).trans (views_associate u b v w.1 i j))
  have step := branch_product_congr (Q:=Q) (show equal A A from fun _ _ => Iff.rfl) mid
  exact fun i j => (views_associate a b (views_product w.1 u v) w.1 i j).trans
    ((step i j).trans (views_associate a u (views_product w.1 b v) w.1 i j).symm)

/-- Compare two inputs at each parent. Exchanging their answers
    independently at different parents preserves the product of the
    two outputs for every composition of local reversible readings. -/
theorem branch_shuffle (w : rw_marked Q e o f M D P) (ee : Q e e) :
    let equal := fun A B : X → X → Prop => ∀ i j, A i j ↔ B i j
    let move := fun (A : X → X → Prop) i j => ∀ k, A i k ↔ Q j k
    let stage := fun d x T => SameViews Q T ∧ ∃ a, move T e a ∧ rpow_at Q e o a d x
    let level := fun d R T => SameViews Q R ∧ ∃ x, move R e x ∧ stage d x T
    let stable := fun F : (X → X → Prop) → Prop => ∀ U V, equal U V → (F U ↔ F V)
    let binary := fun d R (F : (X → X → Prop) → Prop) =>
      stable F ∧ ∀ U, level d R U → F U ∨ ¬ F U
    let choose := fun (p : Prop) (U V : X → X → Prop) i j => (p ∧ U i j) ∨ (¬ p ∧ V i j)
    let built := fun d R W =>
      ∀ P : (((X → X → Prop) → Prop) → X → X → Prop) → Prop,
        (∀ T, SameViews Q T → P (fun _ => T)) →
        (∀ A U V, level d R A → SameViews Q U → SameViews Q V →
          P (fun F => choose (F A) U V)) →
        (∀ Y Z, P Y → P Z → P (fun F => ReadThrough Q (Y F) (Z F))) → P W
    let shuffle := fun d R (F G H J : (X → X → Prop) → Prop) =>
      ∀ U, level d R U → ((F U ↔ H U) ∧ (G U ↔ J U)) ∨ ((F U ↔ J U) ∧ (G U ↔ H U))
    let balanced := fun d R (W : ((X → X → Prop) → Prop) → X → X → Prop) =>
      (∀ F, binary d R F → SameViews Q (W F)) ∧
      ∀ F G H J, binary d R F → binary d R G → binary d R H → binary d R J →
        shuffle d R F G H J → equal (ReadThrough Q (W F) (W G)) (ReadThrough Q (W H) (W J))
    ∀ d R W, built d R W → balanced d R W := by
  intro equal move stage level stable binary choose built shuffle balanced d R W tree
  refine tree (balanced d R) ?_ ?_ ?_
  · intro T t
    exact ⟨fun _ _ => t,fun _ _ _ _ _ _ _ _ _ _ _ => Iff.rfl⟩
  · intro A U V a u v
    have gate (F G : (X → X → Prop) → Prop) := branch_gate X (F A) (G A) U V U V
    have live (F : (X → X → Prop) → Prop) (f : binary d R F) : SameViews Q (choose (F A) U V) := by
      rcases f.2 A a with p|p
      · exact views_congr u (fun i j => ((gate F F).1 p i j).symm)
      exact views_congr v (fun i j => ((gate F F).2.1 p i j).symm)
    have cmp (F G : (X → X → Prop) → Prop) (p : F A ↔ G A) :=
      (gate F G).2.2 p (fun _ _ => Iff.rfl) (fun _ _ => Iff.rfl)
    refine ⟨live,?_⟩
    intro F G H J _ _ h j law
    rcases law A a with ⟨p,q⟩|⟨p,q⟩
    · exact branch_product_congr (cmp F H p) (cmp G J q)
    have eq := branch_product_congr (Q:=Q) (cmp F J p) (cmp G H q)
    exact fun x y => (eq x y).trans (branch_commute w ee (live J j) (live H h) x y)
  intro Y Z y z
  refine ⟨fun F f => views_product w.1 (y.1 F f) (z.1 F f),?_⟩
  intro F G H J f g h j law
  have first := branch_four w ee _ _ _ _ (y.1 F f) (z.1 F f) (y.1 G g) (z.1 G g)
  have last := branch_four w ee _ _ _ _ (y.1 H h) (z.1 H h) (y.1 J j) (z.1 J j)
  have mid := branch_product_congr (Q:=Q) (y.2 F G H J f g h j law) (z.2 F G H J f g h j law)
  exact fun i k => (first i k).trans ((mid i k).trans (last i k).symm)

#print axioms branch_four
#print axioms branch_shuffle
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
