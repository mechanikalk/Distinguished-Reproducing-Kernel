import ReturnOrbitHistory


set_option autoImplicit false
set_option genInjectivity false
set_option maxHeartbeats 16000000
set_option maxRecDepth 20000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane OrbitPlane.Polar OrbitPlane.Polar.Reproduction
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Direction Generation Continuity AreaLaw
open NativeIncidencePlane (Origin Radial Grid Plus Times)
open PencilMoves (zero_axis product_axis)

variable {X : Type} {K : X → X → X → Prop} {Q : X → X → Prop}
variable {e f o a b c d h i j k l m x y z w u v t : X}

open NativeIncidenceDiagram (Area)

open MotionTest Fibres ContactsTest Readings Probes
open RootCell Cycle ScriptLimit OrbitTest SymmetryTest RankTest ReflectionTest
open Release RayCycle RowsTurn Temperature Ordered PolarCode
open NativeIncidencePlane (Power Same)
open EdgeTest

open Positive ScriptSign
open ReversalAxis
variable {D : X → X → Prop}

variable {M N : X → X → Prop}

/-- A closed countably presented instance with an exhaustive,
    strictly increasing chain from just one point. -/
theorem ro_example :
    ∃ (X : Type) (K L : X → X → X → Prop) (e f o : X) (A : Nat → X → Prop),
      ReturnsAt K e f o ∧ Partners K L e f o ∧ ro_diagonal K e ∧ ro_law (Links K) ∧
      (∀ n, fold_record K n (ro_diagonal K e ↔ ro_law (Links K))) ∧
      (∀ x, A 0 x ↔ x=e) ∧
      (∀ S : X → Prop, Batch S → ∃ m, ∀ n, m ≤ n → ∀ x, S x → A n x) ∧
      ∀ n, Batch (A n) ∧ cl_larger K (A n) (A (n+1)) ∧ nx_stage K L (A n) (A (n+1)) ∧
        ro_keep (Links K) (A n) (A (n+1)) := by
  obtain ⟨r,heat,asym⟩ := Concise.FieldModel.PolarLift.polar_model_total
  have joint := (positive_selection r).mpr ((ordered_thermal_iff r).mp ⟨fun x _ => heat x,asym⟩)
  have law := ro_invariant r ((cl_iff r).mpr ((script_sign_history_iff r).mpr joint))
  let l := Concise.FieldModel.Euclid.complexListing
  let L := Concise.FieldModel.Listing.prod l l
  have du := nx_partner r
  obtain ⟨A,start,cover,grow⟩ := ro_run du L.encode L.back law
  exact ⟨_,_,_,_,_,_,A,r,du,(ro_joint r).mpr law,law,
    fun n => fold_write r n _ (ro_joint r),start,cover,grow⟩

#print axioms ro_example
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
