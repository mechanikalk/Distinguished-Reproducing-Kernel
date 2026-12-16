import PositiveExpansion
import PositiveReal
import PositiveModel
import PositiveArea

set_option autoImplicit false
set_option genInjectivity false
set_option maxHeartbeats 18000000
set_option maxRecDepth 20000
namespace Concise.FieldModel.PositiveExamples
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

open Positive PositiveReal PositiveArea PositiveModel

theorem positive_classification (law : ReturnsAt K e f o)
    (s : rows_graph_axis (Links K) e f S) :
    positive_joint K ↔ ComplexOverFixed F ∧ (∀ x : F, x†=x → Cone x ∨ Cone (-x)) :=
  (positive_joint_iff law).trans
    (((and_congr (positive_four_iff law) (positive_ladder_iff law)).trans and_comm).trans
      (polar_thermal_classify law s))

/-- The two evaluations of real readings exist precisely when the
    central cycle has a witness in the original table. -/
theorem positive_area_cycle {A : (Pt F → F) → F} (pos : Design.Positive A)
    (law : Design.AverageLaw compactPoint A) :
    (∃ u v : F, ∀ a b, positive_area_gram A a b =
      positive_area_reading a u * positive_area_reading b u +
      positive_area_reading a v * positive_area_reading b v) ↔
    ordered_cycle (Entries (compactPoint (F:=F))) := by
  refine (positive_area_reproduction pos law).trans
    (Iff.trans ?_ (((ordered_cycle_iff (ReflectionExamples.model_frame F).1).trans
      (RankTest.model_centre F)).symm))
  exact exists_congr fun _ => and_comm

theorem positive_example_real :
    ∃ (X : Type) (K : X → X → X → Prop) (e f o : X),
      ReturnsAt K e f o ∧ Range.Unique K ∧ positive_expand K e ∧
      ¬ positive_four K e f o ∧ ¬ ordered_cycle K := by
  obtain ⟨_,_,_,_,_,law,uniq,heat,sym⟩ := positive_real_example
  have grow := (positive_expand_iff law).mpr ((positive_ladder_iff law).mpr heat)
  exact ⟨_,_,_,_,_,law,uniq,grow,fun t => sym (positive_asymmetric law t),
    fun c => sym ((positive_cycle_iff law).mpr ⟨c,heat⟩).1⟩

theorem positive_example_twist :
    ∃ (X : Type) (K : X → X → X → Prop) (e f o : X),
      ReturnsAt K e f o ∧ Range.Unique K ∧ Expands K K ∧ History.Continues K e f o ∧
      positive_return K e f ∧ positive_four K e f o ∧ ¬ ordered_cycle K ∧
      ¬ positive_expand K e ∧ ¬ Range.Early K (positive_joint K) := by
  obtain ⟨D,inst,law,_,_,_,_,_,_,_,uniq,rep,cont,_,no⟩ := twist_event
  have g := positive_model_return rep
  have neg := fun c => no ((ordered_cycle_iff law).mp c)
  have fail := fun j => neg (positive_phase law j)
  have four := positive_restrict law g
  exact ⟨_,_,_,_,_,law,uniq,Release.expands (datum_full law.datum) (fun _ _ _ => Iff.rfl),
    cont,g,four,neg,fun ex => fail ((positive_expand_joint law).mpr ⟨four,ex⟩),
    fun recorded => fail ((Range.early_iff law _).mp recorded)⟩

theorem positive_example_gap :
    ∃ (X : Type) (K : X → X → X → Prop) (e f o : X),
      ReturnsAt K e f o ∧ positive_return K e f ∧ ordered_cycle K ∧ ¬ positive_expand K e := by
  obtain ⟨D,inst,law,rep,_,pair,no⟩ := polar_model_gap
  have phase := (PolarThermal.polar_thermal_iff law).mpr pair
  exact ⟨_,_,_,_,_,law,positive_model_return rep,(ordered_cycle_iff law).mpr phase,
    fun ex => no ((positive_ladder_iff law).mp ((positive_expand_iff law).mp ex) _)⟩

theorem positive_example_complex :
    ∃ (X : Type) (K : X → X → X → Prop) (e f o : X),
      ReturnsAt K e f o ∧ Range.Unique K ∧ positive_return K e f ∧
      positive_joint K ∧ Range.Early K (positive_joint K) ∧ ¬ Flow.ClosedTable K := by
  obtain ⟨law,heat,asym⟩ := polar_model_total
  obtain ⟨_,_,_,_,_,_,_,_,un,rep,_⟩ := constructed_event
  have joint : positive_joint (Entries (compactPoint (F:=Euclid.Complex))) :=
    ⟨asym,_,_,law.1.1,(positive_ladder_iff law).mpr heat⟩
  exact ⟨_,_,_,_,_,law,un,positive_model_return rep,joint,
    (Range.early_iff law _).mpr joint,growing_incomplete.2.2.2.2.1⟩

#print axioms positive_classification
#print axioms positive_area_cycle
#print axioms positive_example_real
#print axioms positive_example_twist
#print axioms positive_example_gap
#print axioms positive_example_complex
end Concise.FieldModel.PositiveExamples
