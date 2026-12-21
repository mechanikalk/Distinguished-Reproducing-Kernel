import BranchTwinExtend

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

/-- For a positive product entry a whole-row match is equivalent
    to three positive comparisons with a common middle row. This equivalence
    also holds for the blank inputs. -/
theorem branch_twin_witness (w : rw_marked Q e o f M D P) (ee : Q e e)
    (face : ∀ t u, IntrinsicSum Q t u o ↔ ∀ x, Links K t x ↔ Q u x) :
    let blank := fun T : X → X → Prop => ∀ i j, ¬ T i j
    let gate := fun i j => Q i j ∨ Links K i j
    ∀ A B, (SameViews gate A ∨ blank A) → (SameViews gate B ∨ blank B) →
      ∀ i j, ReadThrough gate A B i j ↔
        ∃ z t u v, A i t ∧ A i u ∧ A i v ∧ gate z t ∧ gate z u ∧ gate z v ∧
          ¬ SameRow gate t u ∧ ¬ SameRow gate t v ∧ ¬ SameRow gate u v ∧ B z j := by
  intro blank gate
  intro A B a b i j
  constructor
  · rintro ⟨z,row,hit⟩
    obtain ⟨k,col⟩ := views_row (views_reverse (views_transpose
      (b.resolve_right (fun no => no z j hit)))) j
    obtain ⟨t,u,v,zt,zu,zv,tu,tv,uv,_⟩ :=
      branch_twin_extend w ee face z ⟨k,(col z).mp hit⟩
    exact ⟨z,t,u,v,(row t).mpr zt,(row u).mpr zu,(row v).mpr zv,zt,zu,zv,tu,tv,uv,hit⟩
  rintro ⟨z,t,u,v,it,iu,iv,zt,zu,zv,tu,tv,uv,hit⟩
  obtain ⟨x,row⟩ := views_row (views_reverse (a.resolve_right (fun no => no i t it))) i
  have same := branch_twin_three w ee face x z t u v ((row t).mp it)
    ((row u).mp iu) ((row v).mp iv) zt zu zv tu tv uv
  exact ⟨z,fun k => (row k).trans (same k),hit⟩

#print axioms branch_twin_witness
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
