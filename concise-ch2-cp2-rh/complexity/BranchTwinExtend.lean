import BranchTwinPair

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

/-- At every positive row three distinct joint columns exist.
    Two of them still allow another matching row. -/
theorem branch_twin_extend (w : rw_marked Q e o f M D P) (ee : Q e e)
    (face : ∀ t u, IntrinsicSum Q t u o ↔ ∀ x, Links K t x ↔ Q u x) :
    let gate := fun i j => Q i j ∨ Links K i j
    ∀ x, (∃ j, gate x j) →
      ∃ t u v, gate x t ∧ gate x u ∧ gate x v ∧ ¬ SameRow gate t u ∧
        ¬ SameRow gate t v ∧ ¬ SameRow gate u v ∧
        ∃ y, gate y t ∧ gate y u ∧ ¬ SameRow gate x y := by
  intro gate
  rintro x ⟨j,hit⟩
  obtain ⟨t,_,xt⟩ := branch_twin_align w ee face x j hit
  obtain ⟨u,v,xu,xv,tu,tv,uv⟩ := branch_twin_triple w ee x t xt
  have apart {a b : X} (xa : Q x a) (xb : Q x b) (diff : ¬ SameRow Q a b) :
      ¬ SameRow gate a b := by
    intro h
    have neg := ((branch_twin_rows w ee face a b).mp h).resolve_left diff
    exact branch_twin_apart w ee face a x (w.1 _ _ xa)
      (((face a b).mp neg x).mpr (w.1 _ _ xb))
  exact ⟨t,u,v,.inl xt,.inl xu,.inl xv,apart xt xu tu,apart xt xv tv,apart xu xv uv,
    branch_twin_pair w ee face x t u (.inl xt) (.inl xu) (apart xt xu tu)⟩

#print axioms branch_twin_extend
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
