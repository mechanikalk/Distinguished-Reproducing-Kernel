import PolarExamples
import PolarCodeForced

set_option autoImplicit false
set_option genInjectivity false
set_option maxHeartbeats 18000000
set_option maxRecDepth 20000
namespace Concise.FieldModel.PolarLift
open ClaudeModel ClaudeModel.Fld ClaudeModel.RingFast
open NativeIncidenceDiagram.LocalBook
open NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane OrbitPlane.Polar OrbitPlane.Polar.Reproduction
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open NativeIncidencePlane (Radial Grid Origin Plus Times)
open PhaseGrowth FrameBridge Rows RowsGraph EventFrame
open Probes (Entries)
open ClaudeModel.CycleForms ClaudeModel.SixPhase

variable {F : Type} [Fld F] {a b c u t w z : F} {x y : Pt F}

open SectionBalance SectionLimit Temperature
open NativeIncidencePlane (Power)
variable {X : Type} {K : X → X → X → Prop} {P : X → X → Prop} {S : X → F → Prop}
variable {e f o l m n i j k v r p : X}

open PolarThermal

/-- The field comparison is used only to express the ordered generator
    products in homogeneous coordinates. Its left side is intrinsic. -/
theorem polar_thermal_products (law : ReturnsAt K e f o)
    (s : rows_graph_axis (Links K) e f S) :
    (∃ x y a b, K x y o ∧ Times (Links K) e f x y e ∧
      Temperature.Response K e f x 3 2 a ∧ Temperature.Response K e f y 3 2 b) ↔
    ∃ d : Pt F → Pt F,
      (∀ v w x, compact (d v) (boost w x) = boost v (compact (d w) x)) ∧
      (∀ v w x, compact (d v) (compact (d w) x) = act (-𝟙) (boost v (boost w x))) := by
  refine (polar_thermal_iff law).symm.trans ((RowField.rows_graph_phase law s).trans ?_)
  constructor
  · rintro ⟨a,sq,sk⟩
    exact ⟨sm a,(products_iff _).mpr ⟨a,sq,sk,fun _ => rfl⟩⟩
  rintro ⟨d,keep⟩
  obtain ⟨a,sq,sk,_⟩ := (products_iff d).mp keep
  exact ⟨a,sq,sk⟩

/-- The stronger global demand separates the two pieces of information
    in a fully represented thermal midpoint. -/
theorem polar_thermal_classify (law : ReturnsAt K e f o)
    (s : rows_graph_axis (Links K) e f S) :
    ((∀ x, ∃ w, Temperature.Response K e f x 3 2 w) ∧
      ∃ x y a b, K x y a ∧ K y x b ∧ a≠b) ↔
    ComplexOverFixed F ∧ (∀ x : F, x†=x → Cone x ∨ Cone (-x)) :=
  (polar_heat_lift law s).trans (and_congr (polar_lift_iff F) Iff.rfl)

#print axioms polar_thermal_products
#print axioms polar_thermal_classify
end Concise.FieldModel.PolarLift
