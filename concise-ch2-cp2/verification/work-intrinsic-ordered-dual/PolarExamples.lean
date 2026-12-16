import PolarHeatLift
import PolarThermalMean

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

theorem polar_model_axis (F : Type) [Fld F] :
    let K := Entries (compactPoint (F:=F))
    rows_graph_axis (Links K) pe pf (fun x a => (h x pe,h x pf)=(a,𝟘)) := by
  intro K
  obtain ⟨r,eq⟩ := ReflectionExamples.model_frame F
  have link : ∀ x y, K x y po ↔ h x y= -𝟙 :=
    fun x y => (RayCycle.compact_link r).trans (eq x y).symm
  have herm : ∀ x y : Pt F, (h x y)†=h y x := by
    intro x y
    fring [h]
  exact (rows_graph_from_gram r link herm (model_span F)).1

/-- The midpoint criterion is inhabited on the constructed complex model. -/
theorem polar_model_total :
    let K := Entries (compactPoint (F:=Euclid.Complex))
    ReturnsAt K pe pf po ∧ (∀ x, ∃ w, Temperature.Response K pe pf x 3 2 w) ∧
      ∃ x y a b, K x y a ∧ K y x b ∧ a≠b := by
  intro K
  have law := (ReflectionExamples.model_frame Euclid.Complex).1
  obtain ⟨_,cx,sign⟩ := column_descent
  exact ⟨law,(polar_heat_lift law (polar_model_axis Euclid.Complex)).mpr
    ⟨(polar_lift_iff _).mpr cx,sign⟩⟩

/-- A phase, reproduction, and even exact lifts do not suffice for the
    response at the unit. The reciprocal pair can still be constructed. -/
theorem polar_model_gap :
    ∃ (D : Type) (_ : Fld D),
      let K := Entries (compactPoint (F:=D))
      ReturnsAt K pe pf po ∧ Reproducing D ∧ polar_lift_rule D ∧
      (∃ x y a b, K x y po ∧ Times (Links K) pe pf x y pe ∧
        Temperature.Response K pe pf x 3 2 a ∧ Temperature.Response K pe pf y 3 2 b) ∧
      ¬ ∃ w, Temperature.Response K pe pf pe 3 2 w := by
  obtain ⟨D,inst,_,cx,rep,_,_,x,_,sq,nx,nn⟩ := phase_without_totality
  have law := (ReflectionExamples.model_frame D).1
  obtain ⟨a,_,aa⟩ := (polar_half_iff D).mpr cx (-𝟙) (by fring)
  have roots := (RankTest.model_centre D).mpr ⟨a,aa,forced_skew aa⟩
  refine ⟨D,inst,law,rep,(polar_lift_iff D).mpr cx,(polar_thermal_iff law).mp roots,?_⟩
  have s := polar_model_axis D
  intro response
  obtain ⟨p,cp,pp⟩ := (polar_heat_three pe).mp
    ((polar_heat_response law s (rows_graph_marks law.spine s).1).mp response)
  rcases square_cases (pp.trans sq.symm) with pos|neg
  · exact nx (pos ▸ cp)
  exact nn (neg ▸ cp)

#print axioms polar_model_axis
#print axioms polar_model_total
#print axioms polar_model_gap
end Concise.FieldModel.PolarLift
