import BranchTwinFlip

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

/-- The table corresponding to a live or blank parent is forced
    cell by cell. It consists of all the parent's roots, even for a blank. -/
theorem branch_twin_members (w : rw_marked Q e o f M D P) (ee : Q e e)
    (face : ∀ t u, IntrinsicSum Q t u o ↔ ∀ x, Links K t x ↔ Q u x)
    (sq : ∀ i j, ReadThrough Q (Links K) (Links K) i j ↔ Q i j)
    (miss : ¬ Links K e e)
    (turn : ∃ I, SameViews Q I ∧ ∀ i j, ReadThrough Q I I i j ↔ Links K i j) :
    let equal := fun A B : X → X → Prop => ∀ i j, A i j ↔ B i j
    let blank := fun T : X → X → Prop => ∀ i j, ¬ T i j
    let named := fun T => SameViews Q T ∨ blank T
    let root := fun A B => SameViews Q B ∧ equal (ReadThrough Q B B) A
    let twin := fun (U : X → X → Prop) i j => U i j ∨ ReadThrough Q U (Links K) i j
    let represents := fun A B => (blank A ∧ blank B) ∨ ∃ U, root A U ∧ equal B (twin U)
    ∀ A B, represents A B ↔
      named A ∧ ∀ i j, B i j ↔ ∃ U, root A U ∧ U i j := by
  intro equal blank named root twin represents
  intro A B
  have silent (no : blank A) (U : X → X → Prop) (u : root A U) : False := by
    obtain ⟨j,hit⟩ := (branch_identify w ee (views_product w.1 u.1 u.1)).1
    exact no e j ((u.2 e j).mp hit)
  have rule (U : X → X → Prop) (u : root A U) (i j : X) :
      twin U i j ↔ ∃ V, root A V ∧ V i j := by
    have a := views_congr (views_product w.1 u.1 u.1) u.2
    obtain ⟨other,diff⟩ := branch_exchange w ee face sq miss U u.1
    have v : root A (ReadThrough Q U (Links K)) :=
      ⟨other.1,fun x y => (other.2 x y).trans (u.2 x y)⟩
    constructor
    · rintro (hit|hit)
      · exact ⟨U,u,hit⟩
      exact ⟨_,v,hit⟩
    rintro ⟨V,h,hit⟩
    rcases branch_cover w ee A _ _ a u v diff V h with left|right
    · exact .inl ((left i j).mpr hit)
    exact .inr ((right i j).mpr hit)
  constructor
  · rintro (⟨a,b⟩|⟨U,u,eq⟩)
    · refine ⟨.inr a,?_⟩
      intro i j
      refine ⟨fun hit => (b i j hit).elim,?_⟩
      rintro ⟨U,u,_⟩
      exact (silent a U u).elim
    exact ⟨.inl (views_congr (views_product w.1 u.1 u.1) u.2),
      fun i j => (eq i j).trans (rule U u i j)⟩
  rintro ⟨live,h⟩
  rcases live with a|a
  · obtain ⟨lift,get,_⟩ := branch_orientation w ee face turn
    exact .inr ⟨_,get A a,fun i j => (h i j).trans (rule _ (get A a) i j).symm⟩
  refine .inl ⟨a,?_⟩
  intro i j hit
  obtain ⟨U,u,_⟩ := (h i j).mp hit
  exact silent a U u

#print axioms branch_twin_members
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
