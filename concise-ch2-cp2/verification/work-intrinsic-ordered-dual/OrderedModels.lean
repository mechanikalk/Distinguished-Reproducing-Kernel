import OrderedSelection

set_option autoImplicit false
set_option genInjectivity false
set_option maxHeartbeats 18000000
set_option maxRecDepth 20000
namespace Concise.FieldModel.OrderedExamples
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

open Ordered PolarLift Release RootCell

/-- Read fixed roots without transporting the field structure to X. -/
theorem ordered_model_roots (law : ReturnsAt K e f o)
    (s : rows_graph_axis (Links K) e f S) (cx : ComplexOverFixed F) :
    FixedRoots (Links K) e f := by
  have p := law.spine
  have roots := (stable_iff F).mp ((complex_iff F).mp cx).1
  intro w sw
  obtain ⟨a,sa⟩ := (s.1 w).mp (norm_square_fixed p sw).1
  obtain ⟨t,eq⟩ := (polar_heat_cone p s sa).mp sw
  obtain ⟨b,hb,sq⟩ := roots t
  obtain ⟨x,sx⟩ := s.2.1 b
  exact ⟨x,(rows_graph_arithmetic p s sx sx x).2.2.mpr (hb.symm ▸ sx),
    (rows_graph_arithmetic p s sx sx w).2.1.mpr ((sq.trans eq).symm ▸ sa)⟩

theorem ordered_model_total :
    ∃ (X : Type) (K : X → X → X → Prop) (e f o : X),
      ReturnsAt K e f o ∧ ordered_grows K e ∧ ordered_cycle K ∧
      ∀ x, ∃ w, Temperature.Response K e f x 3 2 w := by
  obtain ⟨law,heat,asym⟩ := polar_model_total
  have grow := ((ordered_thermal_iff law).mp ⟨fun x _ => heat x,asym⟩).1
  exact ⟨_,_,_,_,_,law,ordered_expand_all law grow law.spine.unit,
    (ordered_cycle_iff law).mpr ((ordered_expansion law).mp grow).2,heat⟩

/-- Even the stronger central growth property leaves the sign of a
    fixed scalar undecided by norm representation in some models. -/
theorem ordered_model_gap :
    ∃ (X : Type) (K : X → X → X → Prop) (e f o : X),
      ReturnsAt K e f o ∧ ordered_grows K e ∧ ordered_cycle K ∧
      ¬ ∃ w, Temperature.Response K e f e 3 2 w := by
  obtain ⟨D,inst,law,_,lift,pair,no⟩ := polar_model_gap
  have roots := ordered_model_roots law (polar_model_axis D) ((polar_lift_iff D).mp lift)
  have phase := (PolarThermal.polar_thermal_iff law).mpr pair
  exact ⟨_,_,_,_,_,law,ordered_expand_all law ((ordered_expansion law).mpr ⟨roots,phase⟩)
    law.spine.unit,(ordered_cycle_iff law).mpr phase,no⟩

/-- Ordinary expansion and continuing comparison history can coexist
    with failure of every such fixed-point four-cycle. -/
theorem ordered_model_obstruction :
    ∃ (X : Type) (K : X → X → X → Prop) (e f o : X),
      ReturnsAt K e f o ∧ Range.Unique K ∧ Expands K K ∧ History.Continues K e f o ∧
      ¬ ordered_cycle K ∧ ¬ ∃ x, ordered_grows K x := by
  obtain ⟨D,inst,law,_,_,_,_,_,_,_,uniq,_,cont,_,no⟩ := twist_event
  exact ⟨_,_,_,_,_,law,uniq,Release.expands (datum_full law.datum) (fun _ _ _ => Iff.rfl),
    cont,fun cycle => no ((ordered_cycle_iff law).mp cycle),
    fun grow => no ((ordered_expansion law).mp grow).2⟩

#print axioms ordered_model_roots
#print axioms ordered_model_total
#print axioms ordered_model_gap
#print axioms ordered_model_obstruction
end Concise.FieldModel.OrderedExamples
