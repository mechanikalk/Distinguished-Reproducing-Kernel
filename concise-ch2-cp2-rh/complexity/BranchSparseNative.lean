import BranchSparseSharp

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

/-- A single supplied table marks exactly the parents sharing one
    of its entries. The possible markings are precisely the empty input
    and the individual parents, including every name of each parent. -/
theorem branch_sparse_native (w : rw_marked Q e o f M D P) (ee : Q e e)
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
    let finds := fun d R (P : (X → X → Prop) → Prop) => ∃ U, level d R U ∧ P U
    let blank := fun T : X → X → Prop => ∀ i j, ¬ T i j
    let named := fun T => SameViews Q T ∨ blank T
    let sparse := fun d R (F : (X → X → Prop) → Prop) =>
      ∀ A B, level d R A → level d R B → F A → F B → equal A B
    let raw := fun d R (F : (X → X → Prop) → Prop) i j => ∃ A, level d R A ∧ F A ∧ A i j
    let contact := fun (U V : X → X → Prop) => ∃ i j, U i j ∧ V i j
    let appears := fun d R (F : (X → X → Prop) → Prop) T =>
      named T ∧ ∀ A, level d R A → (F A ↔ contact A T)
    ∀ t n d, IntrinsicSum Q e e t → rpow_at Q e o t n d →
      ∀ R, SameViews Q R → ∀ F, binary d R F →
        (sparse d R F ↔ ∃ T, appears d R F T) ∧
        (sparse d R F ↔ appears d R F (raw d R F)) ∧
        (blank (raw d R F) ↔ ¬ finds d R F) ∧
        ∀ A, level d R A → F A → sparse d R F → equal (raw d R F) A := by
  intro equal move stage level stable binary finds blank named sparse
  intro raw contact appears
  intro t n d two power R r F f
  have live := branch_last Q e o d R
  have force (T : X → X → Prop) (h : appears d R F T) : sparse d R F := by
    have pin (A : X → X → Prop) (a : level d R A) (x : F A) : equal A T := by
      obtain ⟨i,j,hit,z⟩ := (h.2 A a).mp x
      exact ((branch_identify w ee (live A a)).2 i j hit T
        (h.1.resolve_right (fun no => no i j z))).mp z
    exact fun A B a b x y i j => (pin A a x i j).trans (pin B b y i j).symm
  have zero : blank (raw d R F) ↔ ¬ finds d R F := by
    constructor
    · rintro no ⟨A,a,x⟩
      obtain ⟨j,h⟩ := (branch_identify w ee (live A a)).1
      exact no e j ⟨A,a,x,h⟩
    rintro no i j ⟨A,a,x,_⟩
    exact no ⟨A,a,x⟩
  have exactAt (A : X → X → Prop) (a : level d R A) (x : F A) (one : sparse d R F) :
      equal (raw d R F) A := by
    intro i j
    refine ⟨?_,fun h => ⟨A,a,x,h⟩⟩
    rintro ⟨B,b,y,h⟩
    exact (one B A b a y x i j).mp h
  have give (one : sparse d R F) : appears d R F (raw d R F) := by
    constructor
    · obtain ⟨pick,rule⟩ := branch_uniform_choice w ee back face sq miss turn t n d two power
      obtain ⟨a,find,_⟩ := rule R F r f
      rcases f.2 _ a with x|no
      · have eq := exactAt _ a x one
        exact .inl (views_congr (live _ a) (fun i j => (eq i j).symm))
      exact .inr (zero.mpr (fun hit => no (find.mpr hit)))
    intro A a
    constructor
    · intro x
      obtain ⟨j,h⟩ := (branch_identify w ee (live A a)).1
      exact ⟨e,j,h,A,a,x,h⟩
    rintro ⟨i,j,h,B,b,y,k⟩
    have eq := ((branch_identify w ee (live A a)).2 i j h B (live B b)).mp k
    exact (f.1 A B eq).mpr y
  refine ⟨⟨fun one => ⟨_,give one⟩,?_⟩,⟨give,force _⟩,zero,exactAt⟩
  rintro ⟨T,h⟩
  exact force T h

#print axioms branch_sparse_native
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
