import BranchTwinProduct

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

/-- The two representations compose in step, including either blank input. -/
theorem branch_twin_multiply (w : rw_marked Q e o f M D P) (ee : Q e e)
    (face : ∀ t u, IntrinsicSum Q t u o ↔ ∀ x, Links K t x ↔ Q u x) :
    let equal := fun A B : X → X → Prop => ∀ i j, A i j ↔ B i j
    let blank := fun T : X → X → Prop => ∀ i j, ¬ T i j
    let root := fun A B => SameViews Q B ∧ equal (ReadThrough Q B B) A
    let gate := fun i j => Q i j ∨ Links K i j
    let twin := fun (U : X → X → Prop) i j => U i j ∨ ReadThrough Q U (Links K) i j
    let represents := fun A B => (blank A ∧ blank B) ∨ ∃ U, root A U ∧ equal B (twin U)
    ∀ A B C E, represents A B → represents C E →
      represents (ReadThrough Q A C) (ReadThrough gate B E) := by
  intro equal blank root gate twin represents
  intro A B C E first second
  have emptyRight (H U V : X → X → Prop) (none : blank V) :
      blank (ReadThrough H U V) := by
    rintro i j ⟨k,_,hit⟩
    exact none k j hit
  have emptyLeft (H U V : X → X → Prop) (none : blank U) (live : SameViews H V) :
      blank (ReadThrough H U V) := by
    rintro i j ⟨k,row,hit⟩
    obtain ⟨z,col⟩ := views_row (views_reverse (views_transpose live)) j
    exact none i z ((row z).mpr ((col k).mp hit))
  rcases second with ⟨c,g⟩|⟨V,v,right⟩
  · exact .inl ⟨emptyRight Q A C c,emptyRight gate B E g⟩
  have c := views_congr (views_product w.1 v.1 v.1) v.2
  rcases first with ⟨a,b⟩|⟨U,u,left⟩
  · have g : SameViews gate E :=
      views_congr (branch_twin_views w ee face V v.1) (fun i j => (right i j).symm)
    exact .inl ⟨emptyLeft Q A C a c,emptyLeft gate B E b g⟩
  have a := views_congr (views_product w.1 u.1 u.1) u.2
  refine .inr ⟨ReadThrough Q U V,⟨views_product w.1 u.1 v.1,
    branch_product_square w ee a c u.1 v.1 u.2 v.2⟩,?_⟩
  intro i j
  exact (branch_product_congr (Q:=gate) left right i j).trans
    (branch_twin_product w ee face U V u.1 v.1 i j)

#print axioms branch_twin_multiply
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
