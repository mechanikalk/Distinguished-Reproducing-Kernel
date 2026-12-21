import BranchTwinTransport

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

/-- The original paired motion also acts on the two faces together.
    Its resulting table retains both partners of the input. -/
theorem branch_twin_views (w : rw_marked Q e o f M D P) (ee : Q e e)
    (face : ∀ t u, IntrinsicSum Q t u o ↔ ∀ x, Links K t x ↔ Q u x) :
    let gate := fun i j => Q i j ∨ Links K i j
    let twin := fun (U : X → X → Prop) i j => U i j ∨ ReadThrough Q U (Links K) i j
    ∀ U, SameViews Q U → SameViews gate (twin U) := by
  intro gate twin
  intro U u
  have a := views_paired w.1 u
  have k := branch_compact w face
  have comm := (views_commute_iff k u).mp (branch_commute w ee k u)
  have dir := branch_twin_axis w ee face
  have m : Contact.Paired gate (fun x i => ∀ t, U x t ↔ Q i t)
      (fun y j => ∀ t, Q t y ↔ U t j) := by
    refine ⟨⟨a.1.1,a.1.2.1,?_⟩,⟨a.2.1.1,a.2.1.2.1,?_⟩,?_⟩
    · intro x i xi z
      exact (dir z x).trans ((a.1.2.2 xi z).trans (dir z i).symm)
    · intro y j yj z
      exact (dir z y).trans ((a.2.1.2.2 yj z).trans (dir z j).symm)
    intro x y i j xi yj
    have one := a.2.2 xi yj
    have two := comm x y i j xi yj
    exact ⟨fun h => h.elim (fun p => .inl (one.mp p)) (fun p => .inr (two.mp p)),
      fun h => h.elim (fun p => .inl (one.mpr p)) (fun p => .inr (two.mpr p))⟩
  obtain ⟨R,r,row,_⟩ := views_table (fun i j => (branch_twin_symmetry w face i j).1) m
  refine views_congr r ?_
  intro i j
  obtain ⟨x,ix⟩ := a.1.1 i
  exact (row i x ix j).trans (branch_twin_transport w face U i x ix j).symm

#print axioms branch_twin_views
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
