import GapRepair
import GapExample

/- The obstruction is on the recovered incidence of the very same
   compact table. Changing the auxiliary axis or orientation cannot help. -/
set_option autoImplicit false
set_option genInjectivity false
set_option maxHeartbeats 4000000
set_option maxRecDepth 16000
namespace Concise.FieldModel
open ClaudeModel ClaudeModel.Fld
open NativeIncidencePlane (Origin Radial Plus Times Inverse Opposite)
open NativeIncidenceDiagram.LocalBook.Profile
open NativeIncidenceDiagram.LocalBook.Profile.Seed
open NativeIncidenceDiagram.LocalBook.Profile.Continuity
open NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane
open NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open NativeIncidenceDiagram.LocalBook
open NativeClosureProof (Rule Holds Valid)

theorem failed_equations :
    let P := Links constructedTable
    ∀ f i, ¬ Membership P pe f i ∧ ¬ SupportedTotal P pe f i ∧
      ¬ InfiniteEquation (unionMeaning P pe f i) ∧
      ¬ (∀ j, unionMeaning P pe f i j) ∧
      ¬ VerifiedBit constructedTable (InfiniteEquation (unionMeaning P pe f i)) := by
  intro P f i
  have no := (extension_gap _ (model_return Extension).2).2.2.2 f i
  have fail : ¬ InfiniteEquation (unionMeaning P pe f i) := fun g => no g.geometry
  exact ⟨fun h => no (membership_iff.mp h),fun h => no (supported_total.mpr h),
    fail,fun h => no (union_complete.mp h),fun h => fail ((table_verifies _).mp h)⟩

theorem no_automatic_completion :
    ¬ ∀ (X : Type) (K : X → X → X → Prop), WholeComparison K → CentreRoots K →
      ∃ Q e f i, RealizesKernel Q e f i K :=
  fun g => no_extension_realization (g _ _ constructed_whole extension_roots)

theorem missing_instruction (i : Pt Extension) :
    let V := unionMeaning (Links constructedTable) pe pf i
    ¬ (∀ j, ∃ a : Rule, Listed a ∧ a.2=j ∧ j ∉ a.1 ∧ Holds V a.1 ∧ Valid V a) := by
  intro _ h
  have v := (supported_instruction_iff (model_return Extension).1).mp h
  exact completion_gap.2.2.2.2.1 v.1.2.1

/-- The same pair of incident points is missed in both orientations. -/
theorem two_frame_obstruction :
    let P := Links constructedTable
    ∃ i j x y, i ≠ j ∧ Adjoint P pe pf i j ∧ P x y ∧
      Adjoint P pe pf x x ∧ Adjoint P pe pf y y ∧
      (∀ k, CoordinateRecovery P pe pf po k ↔ k=i ∨ k=j) ∧
      ∀ k, k=i ∨ k=j →
        let V := meaning P pe pf k
        let W := unionMeaning P pe pf k
        ¬ NativeIncidenceDiagram.PointReached P pe pf k x ∧
        ¬ NativeIncidenceDiagram.PointReached P pe pf k y ∧
        W 1 ∧ W 14 ∧ ¬ W 7 ∧ ¬ W 13 ∧ ¬ W 16 ∧
        (∀ n, ¬ W (levels P pe pf k n).count) ∧
        Restore V 15 ∧ ¬ Restore V 1 ∧ ¬ Restore V 14 := by
  intro P
  obtain ⟨r,eq⟩ := model_return Extension
  have s := r.source
  have t := gap_twin (model_tests Extension) eq (model_twin Extension)
  obtain ⟨i,j,_,_,ne,con,_,_,_,_,_,_,_,_,_,all,_⟩ := central_pair s extension_roots
  obtain ⟨a,_,y,ax,ay,hit,nx,ny⟩ := missed_contact P eq
  refine ⟨i,j,_,y,ne,con,hit,ax,ay,all,?_⟩
  intro k orient
  have u := (all k).mpr orient
  have nc := completion_gap.2.2.2.2.1
  obtain ⟨v1,v14,v7,v13,v16,levels⟩ := missed_addresses s t u nc
  exact ⟨fun v => nx ((point_observation s t u _).mpr v),
    fun v => ny ((point_observation s t u _).mpr v),
    v1,v14,v7,v13,v16,levels,failed_repairs s t u nc⟩

#print axioms two_frame_obstruction
#print axioms failed_equations
#print axioms no_automatic_completion
#print axioms missing_instruction
end Concise.FieldModel
