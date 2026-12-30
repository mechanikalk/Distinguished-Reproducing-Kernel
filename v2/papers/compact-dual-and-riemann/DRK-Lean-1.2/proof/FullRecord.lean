import TraceStages

set_option autoImplicit false
set_option genInjectivity false
set_option maxHeartbeats 12000000
set_option maxRecDepth 14000

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State

variable {X : Type} {Q R : X → X → Prop} {e f : X}
variable {K L K' L' T V : X → X → X → Prop}

/-- Rebase at the second unit representative and transport the whole solution.
Both ordered tables then fall under the same uniqueness theorem. -/
theorem thermal_same_mark_compare
    (s : rax_solution Q e K L) (s' : rax_solution R f K' L')
    (marks : Equivalent Q R) (units : SameRow Q e f) :
    (∀ x y z, K x y z ↔ K' x y z) ∧ (∀ x y z, L x y z ↔ L' x y z) := by
  have fixed := au_criterion.mp (rax_solution_iff.mp (hs_rebase_solution s units))
  have moved : rax_solution R f K L :=
    rax_solution_iff.mpr (au_criterion.mpr (au_transfer marks fixed))
  exact rax_same_mark moved s'

/-- Compare the two readbacks on the original positions. The three arguments
on each side are conclusions of thermal_rebuild_from_datum. The only comparison
given between the two sides is agreement of the full records. -/
theorem thermal_full_record_compare
    (s : rax_solution Q e K L)
    (readQ : Equivalent Q (ContactLevel (thermal_rebuild_contact T)))
    (unitQ : ∀ i, (∀ a, T a a i) ↔ SameRow Q e i)
    (s' : rax_solution R f K' L')
    (readR : Equivalent R (ContactLevel (thermal_rebuild_contact V)))
    (unitR : ∀ i, (∀ a, V a a i) ↔ SameRow R f i)
    (records : ∀ x y z, T x y z ↔ V x y z) :
    Equivalent Q R ∧ SameRow Q e f ∧
    (∀ i, SameRow Q e i ↔ SameRow R f i) ∧
    (∀ x y z, K x y z ↔ K' x y z) ∧ (∀ x y z, L x y z ↔ L' x y z) := by
  -- Use the identity correspondence, expressed by testing all predicates.
  let J := fun x y : X => ∀ A : X → Prop, A x ↔ A y
  have diag : ∀ x, J x x := fun _ _ => Iff.rfl
  have left : ∀ x, ∃ y, J x y := fun x => ⟨x,diag x⟩
  have right : ∀ y, ∃ x, J x y := fun y => ⟨y,diag y⟩
  have carry : ir_carry J T V := by
    intro x y z u v w xu yv zw
    exact (records x y z).trans ((xu (fun i => V i y z)).trans
      ((yv (fun i => V u i z)).trans (zw (fun i => V u v i))))
  obtain ⟨common,cells⟩ := thermal_rebuild_transport left right carry
  have marks : Equivalent Q R := fun x y =>
    (readQ x y).trans ((cells (diag x) (diag y)).trans (readR x y).symm)
  have rows : ∀ i, SameRow Q e i ↔ SameRow R f i := fun i =>
    (unitQ i).symm.trans ((common (diag i)).trans (unitR i))
  have units : SameRow Q e f := (rows f).mpr am_refl
  exact ⟨marks,units,rows,thermal_same_mark_compare s s' marks units⟩

#print axioms thermal_same_mark_compare
#print axioms thermal_full_record_compare

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
