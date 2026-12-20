import BranchPoolReturn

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

/-- Returning each live member separately preserves
    all unions. On a live input it agrees with the original
    square. The two requirements determine the result on every
    union of live tables, including the empty union. -/
theorem branch_pool_union (w : rw_marked Q e o f M D P) (ee : Q e e) :
    let equal := fun A B : X → X → Prop => ∀ i j, A i j ↔ B i j
    let contact := fun (U V : X → X → Prop) => ∃ i j, U i j ∧ V i j
    let square := fun A => ReadThrough Q A A
    let mergedTables := fun (F : (X → X → Prop) → Prop) i j => ∃ U, F U ∧ U i j
    let memberSquare := fun T i j => ∃ U, SameViews Q U ∧ contact U T ∧ square U i j
    let respectsPools := fun H : (X → X → Prop) → X → X → Prop =>
      (∀ U, SameViews Q U → equal (H U) (square U)) ∧
      ∀ F, (∀ U, F U → SameViews Q U) → ∀ T, equal T (mergedTables F) →
        ∀ i j, H T i j ↔ ∃ U, F U ∧ H U i j
    (∀ U, SameViews Q U → equal (memberSquare U) (square U)) ∧
    (∀ F T, equal T (mergedTables F) → ∀ i j,
      memberSquare T i j ↔ ∃ U, F U ∧ memberSquare U i j) ∧
    respectsPools memberSquare ∧
    ∀ H, respectsPools H → ∀ F, (∀ U, F U → SameViews Q U) →
      ∀ T, equal T (mergedTables F) → equal (H T) (memberSquare T) := by
  intro equal contact square mergedTables memberSquare respectsPools
  have live (U : X → X → Prop) (u : SameViews Q U) : equal (memberSquare U) (square U) := by
    intro i j
    constructor
    · rintro ⟨A,a,⟨x,y,p,q⟩,hit⟩
      have eq := ((branch_identify w ee a).2 x y p U u).mp q
      exact (branch_product_congr (Q:=Q) eq eq i j).mp hit
    intro hit
    obtain ⟨j,p⟩ := (branch_identify w ee u).1
    exact ⟨U,u,⟨e,j,p,p⟩,hit⟩
  have union (F : (X → X → Prop) → Prop) (T : X → X → Prop)
      (eq : equal T (mergedTables F)) (i j : X) :
      memberSquare T i j ↔ ∃ U, F U ∧ memberSquare U i j := by
    constructor
    · rintro ⟨A,a,⟨x,y,p,q⟩,hit⟩
      obtain ⟨U,u,z⟩ := (eq x y).mp q
      exact ⟨U,u,A,a,⟨x,y,p,z⟩,hit⟩
    rintro ⟨U,u,A,a,⟨x,y,p,q⟩,hit⟩
    exact ⟨A,a,⟨x,y,p,(eq x y).mpr ⟨U,u,q⟩⟩,hit⟩
  refine ⟨live,union,⟨live,fun F _ => union F⟩,?_⟩
  intro H rule F each T eq i j
  refine (rule.2 F each T eq i j).trans (Iff.trans ?_ (union F T eq i j).symm)
  constructor
  · rintro ⟨U,u,p⟩
    exact ⟨U,u,(live U (each U u) i j).mpr ((rule.1 U (each U u) i j).mp p)⟩
  rintro ⟨U,u,p⟩
  exact ⟨U,u,(rule.1 U (each U u) i j).mpr ((live U (each U u) i j).mp p)⟩

#print axioms branch_pool_union
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
