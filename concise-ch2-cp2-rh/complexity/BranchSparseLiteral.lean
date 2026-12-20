import BranchSparseAxis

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

/-- A single literal query of the return law characterizes
    the entire domain represented by one table. On the child level
    the same column works for both orientations of every root. -/
theorem branch_sparse_literal (w : rw_marked Q e o f M D P) (ee : Q e e)
    (back : ∀ i j, Q i j ↔ Links L i j)
    (face : ∀ t u, IntrinsicSum Q t u o ↔ ∀ x, Links K t x ↔ Q u x)
    (sq : ∀ i j, ReadThrough Q (Links K) (Links K) i j ↔ Q i j)
    (miss : ¬ Links K e e)
    (turn : ∃ I, SameViews Q I ∧ ∀ i j, ReadThrough Q I I i j ↔ Links K i j) :
    let equal := fun A B : X → X → Prop => ∀ i j, A i j ↔ B i j
    let move := fun (A : X → X → Prop) i j => ∀ k, A i k ↔ Q j k
    let stage := fun d x T => SameViews Q T ∧ ∃ a, move T e a ∧ rpow_at Q e o a d x
    let level := fun d R T => SameViews Q R ∧ ∃ x, move R e x ∧ stage d x T
    let stable := fun F : (X → X → Prop) → Prop => ∀ U V, equal U V → (F U ↔ F V)
    let binary := fun d R (F : (X → X → Prop) → Prop) =>
      stable F ∧ ∀ U, level d R U → F U ∨ ¬ F U
    let query := fun S i j V => ReadThrough Q V (ReadThrough Q S V) i j
    let blank := fun T : X → X → Prop => ∀ i j, ¬ T i j
    let named := fun T => SameViews Q T ∨ blank T
    let square := fun U => ReadThrough Q U U
    let contact := fun (U V : X → X → Prop) => ∃ i j, U i j ∧ V i j
    let appears := fun d R (F : (X → X → Prop) → Prop) T =>
      named T ∧ ∀ A, level d R A → (F A ↔ contact A T)
    let oneSource := fun d R F => binary d R F ∧ ∃ T, appears d R F T
    let columnInput := fun d R (F : (X → X → Prop) → Prop) =>
      ∃ j, Contact.A Q e j ∧ ∀ A, level d R A → (F A ↔ A e j)
    let unitInput := fun m R (F : (X → X → Prop) → Prop) =>
      ∃ j, Contact.A Q e j ∧ ∀ U, level m R U → (F (square U) ↔ query Q e j U)
    let literalAt := fun m R (F : (X → X → Prop) → Prop) S i j =>
      ∀ U, level m R U → (F (square U) ↔ query S i j U)
    let oneProbe := fun m R F => ∃ S i j, SameViews Q S ∧ literalAt m R F S i j
    ∀ t n d m, IntrinsicSum Q e e t → rpow_at Q e o t n d → IntrinsicSum Q d d m →
      ∀ R, SameViews Q R → ∀ F, binary d R F →
        (oneSource d R F ↔ columnInput d R F) ∧
        (oneSource d R F ↔ unitInput m R F) ∧
        (oneSource d R F ↔ oneProbe m R F) ∧
        ∀ j, (∀ A, level d R A → (F A ↔ A e j)) ↔
          ∀ U, level m R U → (F (square U) ↔ query Q e j U) := by
  intro equal move stage level stable binary query blank named square
  intro contact appears oneSource columnInput unitInput literalAt oneProbe
  intro t n d m two power dd R r F f
  have hd := (branch_power_cancel w two power).1
  obtain ⟨lift,up⟩ := branch_orientation w ee face turn
  have compare (j : X) : (∀ A, level d R A → (F A ↔ A e j)) ↔
      ∀ U, level m R U → (F (square U) ↔ query Q e j U) := by
    have law (U : X → X → Prop) (v : SameViews Q U) :
        query Q e j U ↔ square U e j := by
      have read := branch_query w ee back face sq miss Q (views_self Q) e j
      exact (read.2.2 U v).trans (((read.2.1 e (fun _ => Iff.rfl)).2 _
        (views_product w.1 v v)).symm)
    constructor
    · intro parent U u
      obtain ⟨v,a⟩ := (branch_project w d m hd dd R U).mp u
      exact (parent _ a).trans (law U v).symm
    intro child A a
    have root := up.1 A (branch_last Q e o d R _ a)
    have u := (branch_root_level w d m hd dd R _ _ root).mpr a
    exact (f.1 _ _ root.2).symm.trans ((child _ u).trans
      ((law _ root.1).trans (root.2 e j)))
  have unit (h : columnInput d R F) : unitInput m R F := by
    obtain ⟨j,z,v⟩ := h
    exact ⟨j,z,(compare j).mp v⟩
  have free (h : unitInput m R F) : oneProbe m R F := by
    obtain ⟨j,_,v⟩ := h
    exact ⟨Q,e,j,views_self Q,v⟩
  have source (h : oneProbe m R F) : oneSource d R F := by
    obtain ⟨S,i,j,s,v⟩ := h
    exact (branch_sparse_probe w ee back face sq miss d m hd dd R r lift up F f S s i j v).1
  have axis := branch_sparse_axis w ee d R F
  exact ⟨⟨axis,fun h => source (free (unit h))⟩,⟨fun h => unit (axis h),fun h => source (free h)⟩,
    ⟨fun h => free (unit (axis h)),source⟩,compare⟩

#print axioms branch_sparse_literal
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
