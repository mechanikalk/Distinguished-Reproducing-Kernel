import BranchSparseCrossing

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

/-- A supplied table distinguishing the empty marking from each singleton
    distinguishes the singletons from one another. A cell that changes
    from its empty value identifies the marked parent. -/
theorem branch_repeat_points (w : rw_marked Q e o f M D P) (ee : Q e e) :
    let equal := fun A B : X → X → Prop => ∀ i j, A i j ↔ B i j
    let move := fun (A : X → X → Prop) i j => ∀ k, A i k ↔ Q j k
    let stage := fun d x T => SameViews Q T ∧ ∃ a, move T e a ∧ rpow_at Q e o a d x
    let level := fun d R T => SameViews Q R ∧ ∃ x, move R e x ∧ stage d x T
    let stable := fun F : (X → X → Prop) → Prop => ∀ U V, equal U V → (F U ↔ F V)
    let binary := fun d R (F : (X → X → Prop) → Prop) =>
      stable F ∧ ∀ U, level d R U → F U ∨ ¬ F U
    let off := fun _ : X → X → Prop => ¬ Q e e
    let blank := fun T : X → X → Prop => ∀ i j, ¬ T i j
    let named := fun T => SameViews Q T ∨ blank T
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
    let seesPoints := fun d R (W : ((X → X → Prop) → Prop) → X → X → Prop) =>
      ∀ A, level d R A → ¬ equal (W off) (W (point A))
    let separatesPoints := fun d R (W : ((X → X → Prop) → Prop) → X → X → Prop) =>
      ∀ A B, level d R A → level d R B → equal (W (point A)) (W (point B)) → equal A B
    ∀ d R C W, basic d R C → (∀ F, C F → binary d R F) →
      takes d R C W → seesPoints d R W → separatesPoints d R W := by
  intro equal move stage level stable binary off blank named point basic localCells
  intro takes seesPoints separatesPoints d R C W base inputs allowed sees A B a b same
  have change : ∃ j, ¬ (W off e j ↔ W (point A) e j) := by
    rcases allowed.2 off base.1 with live|empty
    · obtain ⟨⟨j,hit⟩,pin⟩ := branch_identify w ee live
      refine ⟨j,?_⟩
      intro agree
      rcases allowed.2 _ (base.2 A a) with active|gone
      · exact sees A a ((pin e j hit _ active).mp (agree.mp hit))
      exact gone e j (agree.mp hit)
    have active : SameViews Q (W (point A)) := by
      refine (allowed.2 _ (base.2 A a)).resolve_right ?_
      intro gone
      exact sees A a (fun i j => ⟨fun h => (empty i j h).elim,fun h => (gone i j h).elim⟩)
    obtain ⟨j,hit⟩ := (branch_identify w ee active).1
    exact ⟨j,fun agree => empty e j (agree.mpr hit)⟩
  obtain ⟨j,diff⟩ := change
  obtain ⟨U,u,read⟩ := allowed.1 off base.1 e j
  have pin (D : X → X → Prop) (l : level d R D)
      (agree : W (point D) e j ↔ W (point A) e j) : equal D U := by
    refine ((inputs _ (base.2 D l)).2 U u).resolve_right ?_
    intro no
    exact diff ((read _ (base.2 D l) ⟨fun h => (h ee).elim,fun h => (no h).elim⟩).trans agree)
  exact fun i k => (pin A a Iff.rfl i k).trans (pin B b (same e j).symm i k).symm

#print axioms branch_repeat_points
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
