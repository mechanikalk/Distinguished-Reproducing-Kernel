import BranchTwinAlign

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

/-- Any three distinct positive columns of a joint row certify
    the whole row. They need no supplied orientations. -/
theorem branch_twin_three (w : rw_marked Q e o f M D P) (ee : Q e e)
    (face : ∀ t u, IntrinsicSum Q t u o ↔ ∀ x, Links K t x ↔ Q u x) :
    let gate := fun i j => Q i j ∨ Links K i j
    ∀ x y t u v, gate x t → gate x u → gate x v → gate y t → gate y u → gate y v →
      ¬ SameRow gate t u → ¬ SameRow gate t v → ¬ SameRow gate u v → SameRow gate x y := by
  intro gate
  intro x y t u v xt xu xv yt yu yv tu tv uv
  obtain ⟨a,ta,xa⟩ := branch_twin_align w ee face x t xt
  obtain ⟨b,ub,xb⟩ := branch_twin_align w ee face x u xu
  obtain ⟨c,vc,xc⟩ := branch_twin_align w ee face x v xv
  have carry {i j : X} (ij : SameRow gate i j) (yi : gate y i) : gate y j :=
    (branch_twin_symmetry w face j y).1 ((ij y).mp ((branch_twin_symmetry w face y i).1 yi))
  have apart {i j r s : X} (ir : SameRow gate i r) (js : SameRow gate j s)
      (diff : ¬ SameRow gate i j) : ¬ SameRow Q r s := by
    intro rs
    have same : SameRow gate r s := (branch_twin_rows w ee face r s).mpr (.inl rs)
    exact diff (fun k => (ir k).trans ((same k).trans (js k).symm))
  exact (branch_twin_rows w ee face x y).mpr
    (branch_twin_force w ee face x y a b c xa xb xc
      (carry ta yt) (carry ub yu) (carry vc yv)
      (apart ta ub tu) (apart ta vc tv) (apart ub vc uv))

#print axioms branch_twin_three
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
