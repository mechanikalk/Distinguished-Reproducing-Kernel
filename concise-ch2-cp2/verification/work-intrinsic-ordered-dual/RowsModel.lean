import RowsInternal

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

theorem rows_model_cut (F : Type) [Fld F] :
    let K := Entries (compactPoint (F:=F))
    let A := { z : Pt F // Radial (Links K) pe z }
    ∃ D : Pt F → Pt F → A → A → A, ∀ x y t b,
      Intercept (Links K) pe pf po x y t.val b.val (D x y t b).val := by
  intro K A
  obtain ⟨r,eq⟩ := ReflectionExamples.model_frame F
  have link : ∀ x y, K x y po ↔ h x y= -𝟙 :=
    fun x y => (RayCycle.compact_link r).trans (eq x y).symm
  have herm : ∀ x y : Pt F, (h x y)†=h y x := by
    intro x y
    fring [h]
  obtain ⟨s,read⟩ := rows_graph_from_gram r link herm (model_span F)
  have axes := (axis_code r link herm (model_span F)).2.1
  have xy (d : F) : (h (d,𝟘) pe,h (d,𝟘) pf)=(d,𝟘) := by
    apply pair_eq <;> dsimp only [pe,pf,h] <;> fring
  let ax : F → A := fun d => ⟨(d,𝟘),(axes _).mpr (congrArg Prod.snd (xy d))⟩
  have code (a : A) : (h a.val pe,h a.val pf)=(h a.val pe,𝟘) :=
    pair_eq rfl ((axes _).mp a.property)
  refine ⟨fun x y t b => ax ((h x y + -h t.val pe)*chartInv ((h b.val pe)†)),?_⟩
  intro x y t b
  obtain ⟨_,_,pair,_⟩ := pair_value r.spine x y
  exact (rows_divide r.spine s pair ((read _ _ _).mp pair) (code t) (code b)).mpr (xy _)

#print axioms rows_model_cut
end Concise.FieldModel.RowField
