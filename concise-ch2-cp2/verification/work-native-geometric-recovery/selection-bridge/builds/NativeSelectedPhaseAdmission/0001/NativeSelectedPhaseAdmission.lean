import NativeSelectedCoverage
import Drk.Papers.NoFreeParameters.PhaseSectionCalculation

/-! All native unit phases and unit directions occur on both signed faces.
The actual source, its predecessor and its successor belong to the same
glued proposal. Distinct phases may correspond to different inputs. -/
noncomputable section
set_option maxHeartbeats 0
namespace Concise.NativeSelectedPhaseAdmission
open NativeCauchyScalars (CompletedScalar)
open NativeCauchyComplexEquivalence (readout fromComplex_readout)
open NativeCompletedPointGeometry (Point PhaseUnit pointNorm)
open NativeCompletedComplexGeometry NativeSelectedReturn NativeSelectedSource NativeSelectedCoverage
open NativeCompletedDatumBridge (scalarOps)
open Drk.FPL
open Drk.FPL.GlobalReturnSuccessor
open Drk.FPL.IntrinsicPhaseSuccessor
open Drk.FPL.KernelJetCarrier (kernel)
open Drk.FPL.ReproductiveSpecificationSymmetry

/-- The arbitrary original content is retained at every index. -/
def frameState (compact : Bool) {Index : Type} (d : CompletedScalar) (u : Point)
    (content : Index → sectionSpan compact) : State compact Index :=
  ⟨kernel compact 3, readout d, pointReadout u, content⟩

theorem frame_admitted_iff (compact : Bool) {Index : Type} (d : CompletedScalar) (u : Point)
    (content : Index → sectionSpan compact) :
    GluedAdmitted compact Index (frameState compact d u content) ↔ PhaseUnit d ∧ pointNorm u=1 := by
  rw [phaseUnit_norm,direction_norm]
  exact ⟨fun h => h.2,fun h => ⟨rfl,h⟩⟩

theorem relation_iff_successor {compact : Bool} {Index : Type} (s : State compact Index)
    (hs : GluedAdmitted compact Index s) (y : NOutput Index) :
    NativeJointGenericSentence.Relation scalarOps compact (toNative s) y ↔
      y=(nativeKernel compact,toNative ((gluedProposal compact Index).successor s)) := by
  have hk : gluedKernel compact Index s = kernel compact 3 :=
    (exact_return_and_admission (actual_output_satisfies hs)).1
  rw [relation_iff_actual_output s hs,nativeOutput,hk,toNative_canonical]
  rfl

/-- The native frame conditions characterize exactly which frames occur on
actual admitted sources with the given indexed content, with prior production,
exact return, and the full checker-determined successor on the same state. -/
theorem frame_iff_actual_event (compact : Bool) {Index : Type} (d : CompletedScalar) (u : Point)
    (content : Index → sectionSpan compact) :
    PhaseUnit d ∧ pointNorm u=1 ↔
      ∃ s : State compact Index, (toNative s).2.1=d ∧ (toNative s).2.2.1=u ∧
        s.content=content ∧ GluedAdmitted compact Index s ∧
        (∃ p : State compact Index, GluedAdmitted compact Index p ∧
          (gluedProposal compact Index).action p = some (kernel compact 3,s)) ∧
        (gluedProposal compact Index).action s =
          some (kernel compact 3,(gluedProposal compact Index).successor s) ∧
        NativeJointGenericSentence.Generated scalarOps compact (toNative s) ∧
        NativeJointGenericSentence.Admitted scalarOps compact (toNative s) ∧
        ∀ y, NativeJointGenericSentence.Relation scalarOps compact (toNative s) y ↔
          y=(nativeKernel compact,toNative ((gluedProposal compact Index).successor s)) := by
  constructor
  · intro h
    let s := frameState compact d u content
    have hs : GluedAdmitted compact Index s := (frame_admitted_iff compact d u content).mpr h
    obtain ⟨p,hp,hprior⟩ := (gluedDomain compact Index).prior (s := s) hs
    have hk : gluedKernel compact Index s=kernel compact 3 :=
      (exact_return_and_admission (actual_output_satisfies hs)).1
    refine ⟨s,fromComplex_readout d,pointFromComplex_readout u,rfl,hs,⟨p,hp,hprior⟩,?_,
      generated s,(admitted_iff s).mpr hs,relation_iff_successor s hs⟩
    change some (gluedKernel compact Index s,gluedStep compact Index s) = _
    rw [hk]
    rfl
  · rintro ⟨s,hd,hu,_,hs,_⟩
    rw [← hd,← hu]
    exact ((admitted_iff s).mpr hs).2

/-- Even with a fixed entering axis and fixed source kernel sections, the
actual proposal exhibits every unit phase. Its produced direction reads it
back, and the joint relation identifies the whole output. -/
theorem phase_iff_axis_event (compact : Bool) {Index : Type} (r : Index → ℂ)
    (d : CompletedScalar) :
    PhaseUnit d ↔
    let s := PhaseSectionCalculation.phaseAxisCandidate compact Index (readout d) r
    GluedAdmitted compact Index s ∧ (toNative s).2.1=d ∧
    (gluedProposal compact Index).action s =
      some (kernel compact 3,(gluedProposal compact Index).successor s) ∧
    ((gluedProposal compact Index).successor s).direction = ![0,-readout d] ∧
    NativeJointGenericSentence.Generated scalarOps compact (toNative s) ∧
    NativeJointGenericSentence.Admitted scalarOps compact (toNative s) ∧
    ∀ y, NativeJointGenericSentence.Relation scalarOps compact (toNative s) y ↔
      y=(nativeKernel compact,toNative ((gluedProposal compact Index).successor s)) := by
  dsimp only
  rw [phaseUnit_norm]
  constructor
  · intro h
    let s := PhaseSectionCalculation.phaseAxisCandidate compact Index (readout d) r
    have hs : GluedAdmitted compact Index s :=
      PhaseSectionCalculation.phaseAxisCandidate_admitted compact Index (readout d) h r
    exact ⟨hs,fromComplex_readout d,
      PhaseSectionCalculation.phaseAxisCandidate_actual_output compact Index (readout d) h r,
      PhaseSectionCalculation.phaseAxisCandidate_successor_direction compact Index (readout d) r,
      generated s,(admitted_iff s).mpr hs,relation_iff_successor s hs⟩
  · exact fun h => h.1.2.1

end Concise.NativeSelectedPhaseAdmission
