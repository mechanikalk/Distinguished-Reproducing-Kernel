import ReturnCutFinite
import ReturnCutRoot
import ReturnFibreSkew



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


theorem kc_peak (r : ReturnsAt K e f o) (nx : x≠o) :
    (∃ h, kc_cut K e f o x h) ↔ ∃ y, fr_peak K e f o x y := by
  obtain ⟨t,ox,_⟩ := fr_read r o x
  constructor
  · rintro ⟨h,cut⟩
    obtain ⟨hh,y,oy,yx⟩ := kc_root r nx ox cut
    exact ⟨y,(fr_peak_iff r).mpr ((fr_optimum r nx ox).mpr ⟨h,oy,yx,hh⟩)⟩
  rintro ⟨y,peak⟩
  obtain ⟨h,oy,yx,hh⟩ := (fr_optimum r nx ox).mp ((fr_peak_iff r).mp peak)
  exact ⟨h,(kc_attain r nx ox).mpr ⟨hh,y,oy,yx⟩⟩

theorem kc_thermal (r : ReturnsAt K e f o) (nx : x≠o) :
    (∃ h, kc_cut K e f o x h) ↔ ∃ w, Temperature.Response K e f x 3 2 w :=
  (kc_peak r nx).trans ((exists_congr fun _ => fr_peak_iff r).trans (fr_thermal r nx))

theorem kc_skew (r : ReturnsAt K e f o) :
    kc_fresh K e f o ↔ ∃ i j, Adjoint (Links K) e f i j ∧
      Plus (Links K) e f i j o ∧ ¬ Origin (Links K) i :=
  (kc_fresh_iff r).trans (fr_skew r)

/-- The stronger datum asks precisely for fresh finite refinements
    and a greatest bound for each endpoint. -/
theorem kc_joint (r : ReturnsAt K e f o) :
    ir_datum (Links K) ↔ kc_fresh K e f o ∧ ∀ x, x≠o → ∃ h, kc_cut K e f o x h := by
  refine (fr_decompose r).trans (and_congr (kc_fresh_iff r).symm (forall_congr' ?_))
  intro x
  exact ⟨fun g nx => (kc_peak r nx).mpr (g nx),fun g nx => (kc_peak r nx).mp (g nx)⟩

#print axioms kc_peak
#print axioms kc_thermal
#print axioms kc_skew
#print axioms kc_joint
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
