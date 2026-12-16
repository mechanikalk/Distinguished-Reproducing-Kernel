import ScriptSignHistory

set_option autoImplicit false
set_option genInjectivity false
set_option maxHeartbeats 18000000
set_option maxRecDepth 20000
namespace Concise.FieldModel.ScriptSignExamples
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

open ScriptSign Positive PositiveExamples PositiveModel

/-- One table realizes the joint symmetry test, including genuine
    growth of the history of transformations. The unrestricted
    script law fails at these marks. -/
theorem script_sign_model :
    ∃ (X : Type) (K : X → X → X → Prop) (e f o : X),
      ReturnsAt K e f o ∧ WholeComparison K ∧ Range.Unique K ∧
      positive_return K e f ∧ script_sign_history K ∧
      VerifiedBit K (script_sign_history K) ∧ Range.Early K (script_sign_history K) ∧
      ¬ Repeat.Law K e f o ∧ ¬ Flow.ClosedTable K := by
  obtain ⟨law,heat,asym⟩ := polar_model_total
  obtain ⟨_,_,_,_,_,_,_,_,un,rep,_⟩ := constructed_event
  obtain ⟨whole,_,_,_,no,_,miss⟩ := growing_incomplete
  have history := (script_sign_history_iff law).mpr
    ⟨asym,_,_,law.1.1,(positive_ladder_iff law).mpr heat⟩
  exact ⟨_,_,_,_,_,law,whole,un,positive_model_return rep,history,
    (law.source.verified _).mpr history,(Range.early_iff law _).mpr history,miss,no⟩

theorem script_sign_real :
    ∃ (X : Type) (K : X → X → X → Prop) (e f o : X),
      ReturnsAt K e f o ∧ Range.Unique K ∧ positive_expand K e ∧
      ¬ script_sign_history K := by
  obtain ⟨_,_,_,_,_,law,u,grow,_,no⟩ := positive_example_real
  exact ⟨_,_,_,_,_,law,u,grow,fun h => no (positive_phase law ((script_sign_history_iff law).mp h))⟩

theorem script_sign_twist :
    ∃ (X : Type) (K : X → X → X → Prop) (e f o : X),
      ReturnsAt K e f o ∧ Range.Unique K ∧ Expands K K ∧ History.Continues K e f o ∧
      positive_return K e f ∧ ¬ script_sign_history K ∧
      ¬ VerifiedBit K (script_sign_history K) := by
  obtain ⟨_,_,_,_,_,law,u,grow,hist,rep,_,no,_⟩ := positive_example_twist
  have fail := fun h => no (positive_phase law ((script_sign_history_iff law).mp h))
  exact ⟨_,_,_,_,_,law,u,grow,hist,rep,fail,fun bit => fail ((law.source.verified _).mp bit)⟩

theorem script_sign_gap :
    ∃ (X : Type) (K : X → X → X → Prop) (e f o : X),
      ReturnsAt K e f o ∧ positive_return K e f ∧ ordered_cycle K ∧
      ¬ script_sign_history K := by
  obtain ⟨_,_,_,_,_,law,rep,cycle,no⟩ := positive_example_gap
  exact ⟨_,_,_,_,_,law,rep,cycle,fun h =>
    no ((positive_expand_joint law).mp ((script_sign_history_iff law).mp h)).2⟩

#print axioms script_sign_model
#print axioms script_sign_real
#print axioms script_sign_twist
#print axioms script_sign_gap
end Concise.FieldModel.ScriptSignExamples
