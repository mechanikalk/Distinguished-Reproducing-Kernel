import BranchRepeatForget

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

/-- For an entry reporting existence, the input table must
    separate each singleton from the empty marking. The output table
    identifies every positive marking with every other one. -/
theorem branch_repeat_positive (w : rw_marked Q e o f M D P) (ee : Q e e) :
    let equal := fun A B : X → X → Prop => ∀ i j, A i j ↔ B i j
    let move := fun (A : X → X → Prop) i j => ∀ k, A i k ↔ Q j k
    let stage := fun d x T => SameViews Q T ∧ ∃ a, move T e a ∧ rpow_at Q e o a d x
    let level := fun d R T => SameViews Q R ∧ ∃ x, move R e x ∧ stage d x T
    let finds := fun d R (P : (X → X → Prop) → Prop) => ∃ U, level d R U ∧ P U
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
    let seesPoints := fun d R (W : ((X → X → Prop) → Prop) → X → X → Prop) =>
      ∀ A, level d R A → ¬ equal (W off) (W (point A))
    let normalized := fun m K (J : (X → X → Prop) → X → X → Prop) =>
      SameViews Q K ∧ (∀ U, blank U → blank (J U)) ∧
      ∀ U, SameViews Q U → ∃ A, level m A U ∧ equal (J U) (ReadThrough Q K A)
    let passAt := fun d R (C : ((X → X → Prop) → Prop) → Prop)
        (W : ((X → X → Prop) → Prop) → X → X → Prop)
        (J : (X → X → Prop) → X → X → Prop) i j =>
      ∀ F, C F → (J (W F) i j ↔ finds d R F)
    ∀ m K J, normalized m K J → ∀ d R C W, basic d R C → takes d R C W →
      ∀ i j, passAt d R C W J i j →
        seesPoints d R W ∧
        ∀ F G, C F → C G → finds d R F → finds d R G → equal (J (W F)) (J (W G)) := by
  intro equal move stage level finds blank named off point basic
  intro localCells takes seesPoints normalized passAt
  intro m K J norm d R C W base allowed i j verdict
  constructor
  · intro A a eq
    have hit := (verdict _ (base.2 A a)).mpr ⟨A,a,fun _ _ => Iff.rfl⟩
    have same := (branch_repeat_read w ee m K J norm).2.2.1 _ _ (allowed.2 _ base.1) eq
    obtain ⟨_,_,bad⟩ := (verdict off base.1).mp ((same i j).mpr hit)
    exact bad ee
  intro F G f g x y
  obtain ⟨_,_,rule⟩ := branch_repeat_fiber w ee m K J norm (W F) (allowed.2 F f)
    i j ((verdict F f).mpr x)
  exact (rule _ (allowed.2 G g)).2.mp ((verdict G g).mpr y)

#print axioms branch_repeat_positive
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
