import BranchTraceCorner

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

/-- For two distinct parents, liveness at both singletons and
    at their pair forces liveness at the empty corner and equality
    of the two products across the four inputs. -/
theorem branch_trace_pair (w : rw_marked Q e o f M D P) (ee : Q e e) :
    let equal := fun A B : X → X → Prop => ∀ i j, A i j ↔ B i j
    let move := fun (A : X → X → Prop) i j => ∀ k, A i k ↔ Q j k
    let stage := fun d x T => SameViews Q T ∧ ∃ a, move T e a ∧ rpow_at Q e o a d x
    let level := fun d R T => SameViews Q R ∧ ∃ x, move R e x ∧ stage d x T
    let stable := fun F : (X → X → Prop) → Prop => ∀ U V, equal U V → (F U ↔ F V)
    let binary := fun d R (F : (X → X → Prop) → Prop) =>
      stable F ∧ ∀ U, level d R U → F U ∨ ¬ F U
    let blank := fun T : X → X → Prop => ∀ i j, ¬ T i j
    let named := fun T => SameViews Q T ∨ blank T
    let off := fun _ : X → X → Prop => ¬ Q e e
    let point := fun A => fun V => equal A V
    let basic := fun d R (C : ((X → X → Prop) → Prop) → Prop) =>
      C off ∧ ∀ A, level d R A → C (point A)
    let localCells := fun d R (C : ((X → X → Prop) → Prop) → Prop)
        (W : ((X → X → Prop) → Prop) → X → X → Prop) =>
      ∀ F, C F → ∀ i j, ∃ A, level d R A ∧
        ∀ G, C G → (F A ↔ G A) → (W F i j ↔ W G i j)
    let takes := fun d R (C : ((X → X → Prop) → Prop) → Prop)
        (W : ((X → X → Prop) → Prop) → X → X → Prop) =>
      localCells d R C W ∧ ∀ F, C F → named (W F)
    let duo := fun A B U => point A U ∨ point B U
    let acrossPair := fun A B (W : ((X → X → Prop) → Prop) → X → X → Prop) =>
      SameViews Q (W off) ∧
      equal (ReadThrough Q (W (point A)) (W (point B)))
        (ReadThrough Q (W off) (W (duo A B)))
    ∀ d R C W, basic d R C → (∀ F, C F → binary d R F) → takes d R C W →
      ∀ A B, level d R A → level d R B → ¬ equal A B → C (duo A B) →
        SameViews Q (W (point A)) → SameViews Q (W (point B)) →
        SameViews Q (W (duo A B)) → acrossPair A B W := by
  intro equal move stage level stable binary blank named off point
  intro basic localCells takes duo acrossPair
  intro d R C W base inputs ok A B a b apart both p q z
  have top : equal (W (duo A B)) (W (point A)) ∨ equal (W (duo A B)) (W (point B)) := by
    obtain ⟨⟨j,hit⟩,pin⟩ := branch_identify w ee z
    obtain ⟨U,u,read⟩ := ok.1 _ both e j
    rcases (inputs _ (base.2 A a)).2 U u with au|no
    · exact .inl ((pin e j hit _ p).mp ((read _ (base.2 A a)
        ⟨fun _ => au,fun h => .inl h⟩).mp hit))
    exact .inr ((pin e j hit _ q).mp ((read _ (base.2 B b)
      ⟨fun h => h.resolve_left no,fun h => .inr h⟩).mp hit))
  have localA := branch_trace_local w ee d R C W base inputs ok A a p
  have localB := branch_trace_local w ee d R C W base inputs ok B b q
  rcases top with x|y
  · have prev : equal (W (point B)) (W off) := by
      rcases localB with old|new
      · exact old
      have u := new _ both (.inr (fun _ _ => Iff.rfl))
      have same : equal (W (point A)) (W (point B)) :=
        fun i j => (x i j).symm.trans (u i j).symm
      have orig := branch_trace_corner w ee d R C W base inputs ok A B a b apart p same
      exact fun i j => (same i j).symm.trans (orig i j)
    have merge := branch_product_congr (Q:=Q) prev
      (show equal (W (point A)) (W (duo A B)) from fun i j => (x i j).symm)
    exact ⟨views_congr q prev,fun i j => (branch_commute w ee p q i j).trans (merge i j)⟩
  have prev : equal (W (point A)) (W off) := by
    rcases localA with old|new
    · exact old
    have u := new _ both (.inl (fun _ _ => Iff.rfl))
    exact branch_trace_corner w ee d R C W base inputs ok A B a b apart p
      (fun i j => (u i j).trans (y i j))
  exact ⟨views_congr p prev,branch_product_congr (Q:=Q) prev
    (show equal (W (point B)) (W (duo A B)) from fun i j => (y i j).symm)⟩

#print axioms branch_trace_pair
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
