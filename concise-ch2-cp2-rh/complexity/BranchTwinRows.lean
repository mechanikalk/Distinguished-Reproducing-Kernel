import BranchTwinInclude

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

/-- The two selected faces together erase exactly the opposite-row distinction. -/
theorem branch_twin_rows (w : rw_marked Q e o f M D P) (ee : Q e e)
    (face : ∀ t u, IntrinsicSum Q t u o ↔ ∀ x, Links K t x ↔ Q u x) :
    let gate := fun i j => Q i j ∨ Links K i j
    ∀ x y, SameRow gate x y ↔ SameRow Q x y ∨ IntrinsicSum Q x y o := by
  intro gate
  have k := branch_compact w face
  intro x y
  constructor
  · intro row
    rcases ag_classify w x with zero|live
    · have none (i : X) : ¬ gate x i := by
        obtain ⟨j,ij⟩ := views_row (views_reverse (views_transpose k)) i
        rintro (a|b)
        · exact zero i a
        exact zero j ((ij x).mp b)
      exact .inl (fun i => ⟨fun h => (zero i h).elim,fun h =>
        (none i ((row i).mpr (.inl h))).elim⟩)
    exact branch_twin_include w ee face x y live (fun i hit => (row i).mp (.inl hit))
  rintro (same|neg) i
  · have eq := views_equal k (x:=x) (y:=y) same i
    exact ⟨fun h => h.elim (fun a => .inl ((same i).mp a)) (fun b => .inr (eq.mp b)),
      fun h => h.elim (fun a => .inl ((same i).mpr a)) (fun b => .inr (eq.mpr b))⟩
  have left := (face x y).mp neg i
  have right := (face y x).mp (an_swap w neg) i
  exact ⟨fun h => h.elim (fun a => .inr (right.mpr a)) (fun b => .inl (left.mp b)),
    fun h => h.elim (fun a => .inr (left.mpr a)) (fun b => .inl (right.mp b))⟩

#print axioms branch_twin_rows
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
