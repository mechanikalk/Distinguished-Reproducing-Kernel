import BranchTwinTriple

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

/-- Three row-distinct contacts on one original face determine
    a row up to exchange, even when the comparison allows both faces. -/
theorem branch_twin_force (w : rw_marked Q e o f M D P) (ee : Q e e)
    (face : ∀ t u, IntrinsicSum Q t u o ↔ ∀ x, Links K t x ↔ Q u x) :
    let gate := fun i j => Q i j ∨ Links K i j
    ∀ x y t u v, Q x t → Q x u → Q x v → gate y t → gate y u → gate y v →
      ¬ SameRow Q t u → ¬ SameRow Q t v → ¬ SameRow Q u v →
      SameRow Q x y ∨ IntrinsicSum Q x y o := by
  intro gate
  intro x y t u v xt xu xv ht hu hv tu tv uv
  obtain ⟨z,yz,_⟩ := (an_group w).inverse y
  rcases branch_row_cases w x y with xy|xy
  · exact .inl xy
  rcases branch_row_cases w x z with xz|xz
  · exact .inr ((ag_rows w (am_rev xz) am_refl am_refl).mp (an_swap w yz))
  have read (i : X) (hit : gate y i) : Q y i ∨ Q z i := by
    rcases hit with h|h
    · exact .inl h
    exact .inr (((face y z).mp yz i).mp h)
  apply False.elim
  rcases read t ht with yt|zt
  · have zu := (read u hu).resolve_left (fun yu => tu (branch_unique w ee xy xt yt xu yu))
    have zv := (read v hv).resolve_left (fun yv => tv (branch_unique w ee xy xt yt xv yv))
    exact uv (branch_unique w ee xz xu zu xv zv)
  have yu := (read u hu).resolve_right (fun zu => tu (branch_unique w ee xz xt zt xu zu))
  have yv := (read v hv).resolve_right (fun zv => tv (branch_unique w ee xz xt zt xv zv))
  exact uv (branch_unique w ee xy xu yu xv yv)

#print axioms branch_twin_force
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
