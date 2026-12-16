import CentreCriterion
import FieldSelection

/- The concrete witnesses follow the direct argument. None is an input to it. -/
set_option genInjectivity false
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 16000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Seed Direction Generation Continuity AreaLaw
open NativeIncidencePlane (Origin Radial Same Grid Plus Times Pairing Corner)
open PencilMoves (zero_axis)
variable {X : Type} {K L A : X → X → X → Prop} {Q : X → X → Prop}
variable {e f o i j x y z u v w a b c r t : X}
variable {D M N H : X → X → Prop}

open Concise.ClaudeModel Concise.ClaudeModel.Fld Concise.FieldModel

theorem model_roots_iff (F : Type) [Fld F] :
    CentreRoots (Dual (Concise.ClaudeModel.Q : Pt F → Pt F → Prop) pe true) ↔
      ∃ c : F, c*c = -𝟙 ∧ c† = -c := by
  obtain ⟨r,a⟩ := model_return F
  exact (centre_roots_iff r.source).trans (Iff.trans
    ⟨fun t => move_phase_tests t a.reverse,fun t => move_phase_tests t a⟩
    (phase_test_iff F))

theorem extension_roots : CentreRoots constructedTable :=
  (roots_phase_datum (model_return Extension).1).mpr Concise.FieldModel.selected_phase.1

theorem ground_no_roots :
    ¬ CentreRoots (Dual (Concise.ClaudeModel.Q : Pt Concise.FieldModel.Ground → Pt Concise.FieldModel.Ground → Prop) pe true) :=
  fun h => ground_fails_phase ((phase_test_iff Concise.FieldModel.Ground).mpr ((model_roots_iff Concise.FieldModel.Ground).mp h))

theorem centre_witness :
    WholeComparison constructedTable ∧ CentreRoots constructedTable ∧
    PhaseDatum constructedTable pe pf po ∧
    VerifiedBit constructedTable (CentreRoots constructedTable) ∧
    VerifiedBit constructedTable (PhaseDatum constructedTable pe pf po) :=
  ⟨constructed_whole,extension_roots,Concise.FieldModel.selected_phase.1,
   verify_proof _ extension_roots,verify_proof _ Concise.FieldModel.selected_phase.1⟩

theorem independent_tests :
    (∃ K e f o, OrbitSource (K : Pt Extension → Pt Extension → Pt Extension → Prop) e f o ∧
      CentreRoots K ∧ WithinHeight K ∧ ¬ FillsHeight K) ∧
    (∃ K e f o, OrbitSource (K : Pt Extension → Pt Extension → Pt Extension → Prop) e f o ∧
      CentreRoots K ∧ FillsHeight K ∧ ¬ WithinHeight K) ∧
    (∃ K e f o, OrbitSource (K : Pt Concise.FieldModel.Ground → Pt Concise.FieldModel.Ground → Pt Concise.FieldModel.Ground → Prop) e f o ∧
      WithinHeight K ∧ FillsHeight K ∧ ¬ CentreRoots K) := by
  obtain ⟨⟨L,t,_,_,c,l,h,_⟩,⟨M,u,_,_,d,g,k,_⟩⟩ :=
    independent_heights (model_return Extension).1.source extension_roots
  have r := (model_return Concise.FieldModel.Ground).1
  have b := r.source.bounds_iff.mpr r
  exact ⟨⟨L,_,_,_,t,c,l,h⟩,⟨M,_,_,_,u,d,g,k⟩,⟨_,_,_,_,r.source,b.1,b.2,ground_no_roots⟩⟩

theorem comparison_insufficient :
    ¬ ∀ (Y : Type) (T : Y → Y → Y → Prop), WholeComparison T → CentreRoots T :=
  fun h => ground_no_roots (h _ _ (model_whole Concise.FieldModel.Ground))

#print axioms model_roots_iff
#print axioms extension_roots
#print axioms ground_no_roots
#print axioms centre_witness
#print axioms independent_tests
#print axioms comparison_insufficient
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
