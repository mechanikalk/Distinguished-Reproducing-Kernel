import BranchDescent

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

/-- Every comparison respects agreement of terminals. -/
theorem branch_equal_test (Q : X → X → Prop) (e o : X) :
    let equal := fun A B : X → X → Prop => ∀ i j, A i j ↔ B i j
    let move := fun (A : X → X → Prop) i j => ∀ k, A i k ↔ Q j k
    let stage := fun d x T => SameViews Q T ∧ ∃ a, move T e a ∧ rpow_at Q e o a d x
    let level := fun d R T => SameViews Q R ∧ ∃ x, move R e x ∧ stage d x T
    let stable := fun F : (X → X → Prop) → Prop => ∀ U V, equal U V → (F U ↔ F V)
    let same := fun d (F : (X → X → Prop) → Prop) U V =>
      ∀ A, level d Q A → (F (ReadThrough Q A U) ↔ F (ReadThrough Q A V))
    ∀ d F, stable F → ∀ U V, equal U V → same d F U V := by
  intro equal move stage level stable same d F ok U V eq A _
  exact ok _ _ (branch_product_congr (Q:=Q) (show equal A A from fun _ _ => Iff.rfl) eq)

/-- A single failure of invariance under the compact exchange leaves
    every distinct pair of terminals distinct under comparison. -/
theorem branch_faithful (w : rw_marked Q e o f M D P) (ee : Q e e)
    (face : ∀ t u, IntrinsicSum Q t u o ↔ ∀ x, Links K t x ↔ Q u x)
    (sq : ∀ i j, ReadThrough Q (Links K) (Links K) i j ↔ Q i j)
    (miss : ¬ Links K e e) :
    let equal := fun A B : X → X → Prop => ∀ i j, A i j ↔ B i j
    let move := fun (A : X → X → Prop) i j => ∀ k, A i k ↔ Q j k
    let stage := fun d x T => SameViews Q T ∧ ∃ a, move T e a ∧ rpow_at Q e o a d x
    let level := fun d R T => SameViews Q R ∧ ∃ x, move R e x ∧ stage d x T
    let stable := fun F : (X → X → Prop) → Prop => ∀ U V, equal U V → (F U ↔ F V)
    let same := fun d (F : (X → X → Prop) → Prop) U V =>
      ∀ A, level d Q A → (F (ReadThrough Q A U) ↔ F (ReadThrough Q A V))
    let holds := fun d R (F : (X → X → Prop) → Prop) A =>
      ∀ U, level d R U → (F U ↔ F (ReadThrough Q U A))
    ∀ t n d, IntrinsicSum Q e e t → rpow_at Q e o t n d →
      ∀ R F, stable F → ¬ holds d R F (Links K) →
        ∀ U V, level d R U → level d R V → (same d F U V ↔ equal U V) := by
  intro equal move stage level stable same holds t n d two power R F ok change U V u v
  refine ⟨?_,branch_equal_test Q e o d F ok U V⟩
  intro cmp
  obtain ⟨a,ea,_⟩ := branch_scale w (branch_last Q e o d R U u)
  obtain ⟨b,eb,_⟩ := branch_scale w (branch_last Q e o d R V v)
  have test := branch_same_scale w (branch_last Q e o d R U u) (branch_last Q e o d R V v) ea eb
  rcases branch_row_cases w a b with yes|no
  · exact test.mpr yes
  exact (change (branch_period w ee face sq miss t n d two power R F ok U V u v cmp
    (fun eq => no (test.mp eq)))).elim

/-- With every distinction visible we can keep the whole depth.
    The remaining projection has power one. -/
theorem branch_full_cut (w : rw_marked Q e o f M D P) (ee : Q e e) :
    let equal := fun A B : X → X → Prop => ∀ i j, A i j ↔ B i j
    let move := fun (A : X → X → Prop) i j => ∀ k, A i k ↔ Q j k
    let stage := fun d x T => SameViews Q T ∧ ∃ a, move T e a ∧ rpow_at Q e o a d x
    let level := fun d R T => SameViews Q R ∧ ∃ x, move R e x ∧ stage d x T
    let stable := fun F : (X → X → Prop) → Prop => ∀ U V, equal U V → (F U ↔ F V)
    let binary := fun d R (F : (X → X → Prop) → Prop) =>
      stable F ∧ ∀ U, level d R U → F U ∨ ¬ F U
    let same := fun d (F : (X → X → Prop) → Prop) U V =>
      ∀ A, level d Q A → (F (ReadThrough Q A U) ↔ F (ReadThrough Q A V))
    let cut := fun t n d R (F : (X → X → Prop) → Prop) j k q h (G : (X → X → Prop) → Prop) =>
      IntrinsicSum Q j k n ∧ rpow_at Q e o t j q ∧ rpow_at Q e o t k h ∧ binary q R G ∧
      (∀ U, level d R U ↔ ∃ A, level q R A ∧ level h A U) ∧
      (∀ A, level q R A → ∀ U, level h A U → (F U ↔ G A)) ∧
      (∀ A B, level q R A → level q R B → (same q G A B ↔ equal A B)) ∧
      ∀ A B U V, level q R A → level q R B → level h A U → level h B V →
        (same d F U V ↔ equal A B)
    ∀ t n d, IntrinsicSum Q e e t → rpow_at Q e o t n d →
      ∀ R F, binary d R F →
        (∀ U V, level d R U → level d R V → (same d F U V ↔ equal U V)) →
        cut t n d R F n o d e F := by
  intro equal move stage level stable binary same cut t n d two power R F f full
  have leaf (A : X → X → Prop) (a : level d R A) :=
    (branch_leaf w ee).1 A (branch_last Q e o d R A a)
  refine ⟨(rc_add_zero w am_refl).mpr am_refl,power,
    rpow_zero (an_sum_axis w am_unit am_unit two),f,?_,?_,full,?_⟩
  · intro U
    constructor
    · exact fun u => ⟨U,u,(leaf U u U).mpr (fun _ _ => Iff.rfl)⟩
    rintro ⟨A,a,z⟩
    exact branch_change Q e o d R A U a ((leaf A a U).mp z)
  · exact fun A a U u => (f.1 A U ((leaf A a U).mp u)).symm
  intro A B U V a b u v
  have au := (leaf A a U).mp u
  have bv := (leaf B b V).mp v
  refine (full U V (branch_change Q e o d R A U a au) (branch_change Q e o d R B V b bv)).trans ?_
  exact ⟨fun eq i j => (au i j).trans ((eq i j).trans (bv i j).symm),
    fun eq i j => (au i j).symm.trans ((eq i j).trans (bv i j))⟩

#print axioms branch_equal_test
#print axioms branch_faithful
#print axioms branch_full_cut
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
