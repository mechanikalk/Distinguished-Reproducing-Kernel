import ReturnOrbitHistory
import ReturnOrbitSignScale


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

/-- Growth supplies every diagonal as a square and every operator.
    At a missing thermal response each intermediate point separates
    a concrete observation from its translate. -/
theorem ro_failure (r : ReturnsAt K e f o) (g : ordered_grows K e)
    (miss : ∀ w, ¬ Temperature.Response K e f x 3 2 w) :
    (∀ y d, K y y d → ro_keep (Links K) (fun z => z=e) (fun z => z=e ∨ z=d)) ∧
    ∃ d t M N, K x x d ∧ sc_pair (Links K) M N ∧ M e t ∧ M t d ∧
      ¬ ro_keep (Links K) (fun z => z=e) (fun z => z=e ∨ z=t) ∧
      ∃ S, ro_blind (Links K) S ∧ S e ∧ S d ∧ ¬ S t := by
  obtain ⟨p,_,ab,_⟩ := geometry r
  have roots := ((ordered_expansion r).mp ⟨e,g⟩).1
  constructor
  · intro y d cell
    obtain ⟨t,_,tt⟩ := roots d (Temperature.diagonal r cell).1
    exact (ro_square r (product_axis tt)).mpr ⟨t,tt⟩
  obtain ⟨d,cell⟩ := Escape.table_value r x x
  obtain ⟨sd,_,nd⟩ := Temperature.diagonal r cell
  obtain ⟨t,ft,tt⟩ := roots d sd
  obtain ⟨M,N,m,et,td⟩ := (ro_midpoint r nd).mp tt
  have no : ¬ ro_keep (Links K) (fun z => z=e) (fun z => z=e ∨ z=t) := by
    intro k
    obtain ⟨w,v⟩ := ro_heat r cell tt k
    exact miss w v
  exact ⟨d,t,M,N,cell,m,et,td,no,_,ro_detect p ab,⟨_,p.unit_left (.inl rfl)⟩,
    ⟨t,tt⟩,fun h => no ((ro_square r ft.1).mpr h)⟩

/-- Growth already fixes the orientation globally for each motion,
    even when the thermal condition fails. -/
theorem ro_rigid {L : X → X → X → Prop} (du : Partners K L e f o)
    (g : ordered_grows K e) (m : ro_sign_motion K L D) :
    (ro_sign_exact (Links K) D true ∨ ro_sign_exact (Links K) D false) ∧
      ¬ (ro_sign_exact (Links K) D true ∧ ro_sign_exact (Links K) D false) := by
  have r := datum_returns_at du.1
  have prod := (ordered_full r).mp ((ordered_expansion r).mp ⟨e,g⟩).2
  exact ro_sign_global du (ro_sign_witness r prod) m

#print axioms ro_failure
#print axioms ro_rigid
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
