import BLfCell

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d i j k l m n p q r s t u v x y z : X}
variable {K L : X → X → X → Prop}
variable {F G H I : X → X → Prop} {A B E J N : X} {C H' I' : X → Prop} {h g : X} {R' S' T' : X → X → X → Prop} {a₁ b₁ c₁ d₁ k₁ m₁ n₁ r₁ x₁ y₁ z₁ : X}
variable {R S T U V W Y Z : X → X → Prop}

/-- Insertion of one mark is visible exactly at the old marked
    cells and the cells of that point, regardless of representatives. -/
theorem blf_mark (w : rw_marked Q e o f M D P) :
    BVMarked Q e o p (BVInsert Q F x y) i ↔
      BVMarked Q e o p F i ∨ BVCell Q e o p x y i := by
  constructor
  · rintro ⟨a,b,(hit|⟨ax,by'⟩),cell⟩
    · exact .inl ⟨a,b,hit,cell⟩
    exact .inr (bv_cell_move w cell ax by' am_refl)
  rintro (⟨a,b,hit,cell⟩|cell)
  · exact ⟨a,b,.inl hit,cell⟩
  exact ⟨x,y,.inr ⟨am_refl,am_refl⟩,cell⟩

/-- The two outputs of every scan agree after either insertion.
    There is no restriction on the previous list or the endpoint. -/
theorem blf_read (w : rw_marked Q e o f M D P)
    (same : ∀ i, BVCell Q e o p x y i ↔ BVCell Q e o p u v i) :
    CountRead Q e o (BVLeft Q e o A B p (BVInsert Q F x y)) m a b ↔
    CountRead Q e o (BVLeft Q e o A B p (BVInsert Q F u v)) m a b := by
  have agree : ∀ i, BVLeft Q e o A B p (BVInsert Q F x y) i ↔
      BVLeft Q e o A B p (BVInsert Q F u v) i := by
    intro i
    constructor
    · rintro ⟨hit,no⟩
      refine ⟨hit,?_⟩
      intro yes
      apply no
      apply (blf_mark w).mpr
      rcases (blf_mark w).mp yes with old|cell
      · exact .inl old
      exact .inr ((same i).mpr cell)
    rintro ⟨hit,no⟩
    refine ⟨hit,?_⟩
    intro yes
    apply no
    apply (blf_mark w).mpr
    rcases (blf_mark w).mp yes with old|cell
    · exact .inl old
    exact .inr ((same i).mp cell)
  exact ⟨fun read => bv_scan read agree,fun read => bv_scan read (fun i => (agree i).symm)⟩

#print axioms blf_mark
#print axioms blf_read
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
