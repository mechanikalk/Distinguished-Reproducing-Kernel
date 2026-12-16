import ReturnFibreModels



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


variable {L A B : X → X → X → Prop} {s s' : Bool}

/-- The same countable carrier supports both partners and the full
    return condition. Enumerate each coordinate using the scalar listing. -/
theorem kc_countable :
    ∃ (X : Type) (K L : X → X → X → Prop) (e f o : X),
      (∃ put : Nat → X, ∀ x, ∃ n, put n=x) ∧ ReturnsAt K e f o ∧
      Partners K L e f o ∧ ir_datum (Links K) := by
  obtain ⟨r,heat,asym⟩ := Concise.FieldModel.PolarLift.polar_model_total
  let l := Concise.FieldModel.Euclid.complexListing
  let points := Concise.FieldModel.Listing.prod l l
  have joint := (positive_selection r).mpr ((ordered_thermal_iff r).mp ⟨fun x _ => heat x,asym⟩)
  have full := (cl_iff r).mpr ((script_sign_history_iff r).mpr joint)
  exact ⟨_,_,_,_,_,_,⟨points.decode,fun x => ⟨points.encode x,points.back x⟩⟩,r,nx_partner r,
    (ca_datum r).mpr ((ca_iff r).mpr full)⟩

#print axioms kc_countable
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
