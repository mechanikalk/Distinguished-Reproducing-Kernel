import BranchTwinPin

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

/-- Every single cell has a fixed single-cell translation in either
    direction on all represented tables, including cells that are always silent. -/
theorem branch_twin_cells (w : rw_marked Q e o f M D P) (ee : Q e e)
    (face : ∀ t u, IntrinsicSum Q t u o ↔ ∀ x, Links K t x ↔ Q u x)
    (sq : ∀ i j, ReadThrough Q (Links K) (Links K) i j ↔ Q i j)
    (miss : ¬ Links K e e)
    (turn : ∃ I, SameViews Q I ∧ ∀ i j, ReadThrough Q I I i j ↔ Links K i j) :
    let equal := fun A B : X → X → Prop => ∀ i j, A i j ↔ B i j
    let blank := fun T : X → X → Prop => ∀ i j, ¬ T i j
    let root := fun A B => SameViews Q B ∧ equal (ReadThrough Q B B) A
    let twin := fun (U : X → X → Prop) i j => U i j ∨ ReadThrough Q U (Links K) i j
    let represents := fun A B => (blank A ∧ blank B) ∨ ∃ U, root A U ∧ equal B (twin U)
    ∀ i j,
      (∃ x y, ∀ A B, represents A B → (A i j ↔ B x y)) ∧
      (∃ x y, ∀ A B, represents A B → (B i j ↔ A x y)) := by
  intro equal blank root twin represents
  intro i j
  obtain ⟨_,_,test⟩ := branch_cell w ee i j
  rcases test with ⟨_,no⟩|⟨_,_,S,_,s,hit,_,_,_⟩
  · have silent (A B : X → X → Prop) (rep : represents A B) : A i j ↔ B i j := by
      obtain ⟨named,law⟩ := (branch_twin_members w ee face sq miss turn A B).mp rep
      constructor
      · intro h
        exact (no A (named.resolve_right (fun z => z i j h)) h).elim
      intro h
      obtain ⟨U,u,k⟩ := (law i j).mp h
      exact (no U u.1 k).elim
    exact ⟨⟨i,j,silent⟩,i,j,fun A B rep => (silent A B rep).symm⟩
  have read (T : X → X → Prop) (v : SameViews Q T) (x y : X) (h : T x y)
      (A B : X → X → Prop) (rep : represents A B) : A x y ↔ equal T A := by
    constructor
    · intro p
      have a := ((branch_twin_members w ee face sq miss turn A B).mp rep).1
      exact ((branch_identify w ee v).2 x y h A (a.resolve_right (fun z => z x y p))).mp p
    exact fun eq => (eq x y).mp h
  obtain ⟨lift,get,_⟩ := branch_orientation w ee face turn
  have u := get S s
  obtain ⟨y,_,k⟩ := branch_repeat_axis w ee _ u.1
  obtain ⟨z,_,l⟩ := branch_repeat_axis w ee _ (views_product w.1 s s)
  refine ⟨⟨e,y,?_⟩,e,z,?_⟩
  · intro A B rep
    refine (read S s i j hit A B rep).trans (Iff.trans ?_
      (branch_twin_pin w ee face sq miss turn _ u.1 e y k A B rep).symm)
    exact ⟨fun eq a b => (u.2 a b).trans (eq a b),
      fun eq a b => (u.2 a b).symm.trans (eq a b)⟩
  intro A B rep
  exact (branch_twin_pin w ee face sq miss turn S s i j hit A B rep).trans
    (read _ (views_product w.1 s s) e z l A B rep).symm

#print axioms branch_twin_cells
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
