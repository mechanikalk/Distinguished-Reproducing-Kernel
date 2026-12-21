import BranchTwinMembers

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

/-- The supplied union of both children already represents the parent
    table of a contact record. No filter or choice of an active child is applied. -/
theorem branch_twin_input (w : rw_marked Q e o f M D P) (ee : Q e e)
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
    let blank := fun T : X → X → Prop => ∀ i j, ¬ T i j
    let named := fun T => SameViews Q T ∨ blank T
    let root := fun A B => SameViews Q B ∧ equal (ReadThrough Q B B) A
    let contact := fun (U V : X → X → Prop) => ∃ i j, U i j ∧ V i j
    let appears := fun d R (F : (X → X → Prop) → Prop) T =>
      named T ∧ ∀ A, level d R A → (F A ↔ contact A T)
    let oneSource := fun d R F => binary d R F ∧ ∃ T, appears d R F T
    let raw := fun d R (F : (X → X → Prop) → Prop) i j => ∃ A, level d R A ∧ F A ∧ A i j
    let siblings := fun (F : (X → X → Prop) → Prop) U => F (ReadThrough Q U U)
    let bothChildren := fun m R F => raw m R (siblings F)
    let twin := fun (U : X → X → Prop) i j => U i j ∨ ReadThrough Q U (Links K) i j
    let represents := fun A B => (blank A ∧ blank B) ∨ ∃ U, root A U ∧ equal B (twin U)
    ∀ t n d, IntrinsicSum Q e e t → rpow_at Q e o t n d →
      ∀ R, SameViews Q R → ∀ m, IntrinsicSum Q d d m →
        ∀ F, oneSource d R F → represents (raw d R F) (bothChildren m R F) := by
  intro equal move stage level stable binary blank named root contact
  intro appears oneSource raw siblings bothChildren twin represents
  let sparse := fun d R (F : (X → X → Prop) → Prop) =>
      ∀ A B, level d R A → level d R B → F A → F B → equal A B
  intro t n d two power R r m step F f
  have down := branch_project w d m (branch_count w two power).1 step R
  have law := branch_sparse_native w ee back face sq miss turn t n d two power R r F f.1
  have thin : sparse d R F := law.1.mpr f.2
  have active := (law.2.1.mp thin).1
  refine (branch_twin_members w ee face sq miss turn _ _).mpr ⟨active,?_⟩
  intro i j
  constructor
  · rintro ⟨U,u,p,hit⟩
    obtain ⟨live,parent⟩ := (down U).mp u
    have eq := law.2.2.2 _ parent p thin
    exact ⟨U,⟨live,fun a b => (eq a b).symm⟩,hit⟩
  rintro ⟨U,⟨u,eq⟩,hit⟩
  obtain ⟨y,z⟩ := (branch_identify w ee (views_product w.1 u u)).1
  obtain ⟨A,a,p,_⟩ := (eq e y).mp z
  have same := fun x k => (eq x k).trans (law.2.2.2 A a p thin x k)
  exact ⟨U,(down U).mpr ⟨u,branch_change Q e o d R _ _ a (fun x k => (same x k).symm)⟩,
    (f.1.1 _ A same).mpr p,hit⟩

#print axioms branch_twin_input
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
