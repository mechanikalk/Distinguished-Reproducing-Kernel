import RowsModel

set_option autoImplicit false
set_option genInjectivity false
set_option maxHeartbeats 16000000
set_option maxRecDepth 20000
namespace Concise.FieldModel.RowField
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane OrbitPlane.Polar OrbitPlane.Polar.Reproduction
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Direction Generation Continuity AreaLaw
open NativeIncidencePlane (Origin Radial Grid Plus Times)
open NativeIncidenceDiagram.PencilMoves (zero_axis product_axis)

variable {X : Type} {K : X → X → X → Prop} {Q : X → X → Prop}
variable {e f o a b c d i j k l m x y z w u v t : X}

open ClaudeModel ClaudeModel.Fld Rows RowsSpan
local notation "Ax" => {q : X // Radial (Links K) e q}

open RowsGraph EventFrame

open PhaseGrowth FrameBridge ClaudeModel.RingFast
open Probes (Entries)
open CycleForms SectionGlue Release ClaudeModel.SixPhase

/-- Both outcomes of the phase test occur even with a field on
    the original radial subtype and a normalized Gram function. -/
theorem rows_split :
    let test := fun (B : Prop) => ∃ (X : Type) (K : X → X → X → Prop) (e f o : X),
      let A := {q : X // Radial (Links K) e q}
      ReturnsAt K e f o ∧ Range.Unique K ∧ (CentreRoots K ↔ B) ∧
        ∃ (_ : Fld A) (G : X → X → A),
          (∀ x y, K x y o ↔ G x y= -𝟙) ∧ (∀ x y, (G x y)†=G y x) ∧ RowSpan G ∧
          (∀ a : A, G a.val e=a)
    test True ∧ test False := by
  constructor
  · obtain ⟨r,_,_,_,_,_,_,_,uniq,_,roots,_⟩ := constructed_event
    exact ⟨_,_,_,_,_,r,uniq,⟨fun _ => True.intro,fun _ => roots⟩,
      (rows_internal_iff r).mp (rows_model_cut Euclid.Complex)⟩
  obtain ⟨F,inst,r,_,_,_,_,_,_,_,uniq,_,_,_,no⟩ := twist_event
  exact ⟨_,_,_,_,_,r,uniq,⟨no,False.elim⟩,
    (rows_internal_iff r).mp (rows_model_cut F)⟩

#print axioms rows_split
end Concise.FieldModel.RowField
