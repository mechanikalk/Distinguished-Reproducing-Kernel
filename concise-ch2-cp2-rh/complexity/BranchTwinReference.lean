import BranchTwinViews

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

/-- Among tables retaining every original contact, the two faces
    together are the unique reference with the views of this union. -/
theorem branch_twin_reference (w : rw_marked Q e o f M D P) (ee : Q e e)
    (face : ∀ t u, IntrinsicSum Q t u o ↔ ∀ x, Links K t x ↔ Q u x) :
    let equal := fun A B : X → X → Prop => ∀ i j, A i j ↔ B i j
    let gate := fun i j => Q i j ∨ Links K i j
    let twin := fun (U : X → X → Prop) i j => U i j ∨ ReadThrough Q U (Links K) i j
    ∀ U, SameViews Q U → ∀ B,
      ((∀ i j, Q i j → B i j) ∧ SameViews B (twin U) ↔ equal B gate) := by
  intro equal gate twin
  intro U u B
  have live := branch_twin_views w ee face U u
  constructor
  · rintro ⟨keep,views⟩
    have both : SameViews B gate :=
      ⟨fun k p => (views.1 k p).trans (live.1 k p).symm,
        fun k p => (views.2 k p).trans (live.2 k p).symm⟩
    intro i j
    obtain ⟨x,row⟩ := views_row both i
    rcases ag_classify w i with zero|hit
    · have empty (t : X) : ¬ gate i t := by
        obtain ⟨z,tz⟩ := views_row (views_reverse (views_transpose (branch_compact w face))) t
        rintro (a|b)
        · exact zero t a
        exact zero z ((tz i).mp b)
      obtain ⟨t,jt⟩ := views_row (views_transpose both) j
      exact ⟨fun h => (empty t ((jt i).mp h)).elim,fun h => (empty j h).elim⟩
    have same := (branch_twin_rows w ee face i x).mpr
      (branch_twin_include w ee face i x hit (fun t z => (row t).mp (keep i t z)))
    exact (row j).trans (same j).symm
  intro eq
  exact ⟨fun i j h => (eq i j).mpr (.inl h),
    views_reverse (views_congr (views_reverse live) (fun i j => (eq i j).symm))⟩

#print axioms branch_twin_reference
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
