import NativeCompletedComplexGeometry
import NativeJointRelationModel
import Drk.Papers.NoFreeParameters.SelectedGeneratorIdentification

/-! The dimension-variable global proposal selects the two-coordinate carrier
and exactly one native phase for each admitted generator. All admitted kernels
and finite section presentations retain the very same generator.
This comparison uses the original complex selection theorem. -/
noncomputable section
set_option maxHeartbeats 0
namespace Concise.NativeSelectedReturn
open NativeCauchyScalars (CompletedScalar)
open NativeCauchyComplexEquivalence (readout fromComplex readout_injective readout_fromComplex)
open NativeCompletedPointGeometry (Point PhaseUnit phaseCompanion pointNorm)
open NativeCompletedComplexGeometry
open NativeCompletedDatumBridge (scalarOps)
open Drk.FPL
open Drk.FPL.CommutatorSelection (tangentGenerator)
open Drk.FPL.GlobalReturnSuccessor (sharedReturn)

abbrev pairReadout (x : Point) : ℂ × ℂ := (readout x.1,readout x.2)

theorem phaseUnit_norm (d : CompletedScalar) : PhaseUnit d ↔ ‖readout d‖=1 :=
  (phaseUnit_iff d).trans (NativeFrameKernelMeaning.phase_unit_iff _)

theorem direction_norm (u : Point) :
    pointNorm u=1 ↔ ∑ i, Complex.normSq (pointReadout u i)=1 := by
  rw [← readout_injective.eq_iff, NativeCauchyComplexEquivalence.readout_one]
  simp only [NativeCompletedPointGeometry.pointNorm, NativeCompletedPointGeometry.pairing,
    NativeCauchyComplexEquivalence.readout_add, NativeCauchyComplexEquivalence.readout_mul,
    read_star, Fin.sum_univ_two]
  exact NativeCompanionMeaning.coordinate_unit_iff _ _

theorem applyReturn_readout (u v z : Point) :
    pointReadout (NativeJointGenericSentence.applyReturn (Index := Unit) scalarOps u v z) =
      (tangentGenerator (pointReadout u) (pointReadout v)).mulVec (pointReadout z) := by
  refine Eq.trans ?_ (NativeJointRelationModel.pointOf_applyReturn
    (pairReadout u) (pairReadout v) (pairReadout z))
  simp only [pointReadout, NativeJointGenericSentence.applyReturn, scalarOps,
    read_add,read_neg,read_mul,read_star,NativeSectionRows.pointOf,
    NativeJointRelationModel.applyReturn,pairReadout,sub_eq_add_neg]

def nativeReturn (d : CompletedScalar) (u z : Point) : Point :=
  NativeJointGenericSentence.applyReturn (Index := Unit) scalarOps u (phaseCompanion d u) z

theorem nativeReturn_readout (d : CompletedScalar) (u z : Point) :
    pointReadout (nativeReturn d u z) =
      (sharedReturn (readout d) (pointReadout u)).mulVec (pointReadout z) := by
  rw [nativeReturn,applyReturn_readout,companion_readout]
  rfl

def nativeKernel (compact : Bool) (z w : Point) : CompletedScalar :=
  NativeJointGenericSentence.kernel (Index := Unit) scalarOps compact z w

/-- The selected family includes all admitted internal kernels, their actual
computed returns, and the entire finite expansion evaluator. -/
def Identifies (compact : Bool) {S : Type*} (u v : GlobalReturnSelection.Coordinate 2)
    (K : S → GlobalReturnSelection.Kernel 2) (admitted : S → Prop) (d : CompletedScalar) : Prop :=
  PhaseUnit d ∧ pointNorm (pointFromComplex u)=1 ∧
  tangentGenerator u v = sharedReturn (readout d) u ∧
  (∀ z, pointReadout (nativeReturn d (pointFromComplex u) z) =
    (tangentGenerator u v).mulVec (pointReadout z)) ∧
  (∀ t, admitted t → ∀ z w : Point,
    K t (pointReadout z) (pointReadout w) = readout (nativeKernel compact z w) ∧
    GlobalReturnSelection.returnedKernel 2 u v K t (pointReadout z) (pointReadout w) =
      readout (nativeKernel compact z w) ∧
    nativeKernel compact (nativeReturn d (pointFromComplex u) z)
      (nativeReturn d (pointFromComplex u) w) = nativeKernel compact z w) ∧
  ∀ (f : (Fin 2 → ℂ) → ℂ) (e : SectionPresentationTransport.Expansion compact 3 f),
      SectionPresentationTransport.evaluate compact 3 (tangentGenerator u v) f e =
        KernelSectionTransport.pullback (sharedReturn (readout d) u) f

/-- Neither dimension two, a choice of phase, the quadratic identity, nor a
kernel return law is a premise. The frame and proposal are the source ones. -/
theorem selected_admitted_native (compact : Bool) (m : ℕ) {S : Type*}
    (u v : GlobalReturnSelection.Coordinate m)
    (kernelIn : S → GlobalReturnSelection.Kernel m)
    (extra : S → Prop) (next : S → S)
    (D : (GlobalReturnSelection.proposal compact m u v kernelIn extra next).AdmittedDomain)
    {s : S} (hs : D.admitted s)
    (hu : ∑ i, Complex.normSq (u i) = 1)
    (htrace : (tangentGenerator u v).trace = 0) :
    ∃ h : m=2, ∃! d : CompletedScalar,
      Identifies compact (h ▸ u) (h ▸ v) (h ▸ kernelIn) D.admitted d := by
  obtain ⟨hdim, hselected⟩ := SelectedGeneratorIdentification.selected_admitted_identification
    compact m u v kernelIn extra next D hs hu htrace
  refine ⟨hdim, ?_⟩
  subst m
  dsimp only at hselected ⊢
  obtain ⟨δ, ⟨hn,hQ,hK,hsection⟩, _⟩ := hselected
  let d := fromComplex δ
  have hd : readout d=δ := readout_fromComplex _
  have hact (z : Point) : pointReadout (nativeReturn d (pointFromComplex u) z) =
      (tangentGenerator u v).mulVec (pointReadout z) := by
    rw [nativeReturn_readout,hd,pointReadout_fromComplex,hQ]
  refine ⟨d, ⟨(phaseUnit_norm d).mpr (by rw [hd]; exact hn),
    (direction_norm _).mpr (by rw [pointReadout_fromComplex]; exact hu),
    by rw [hd]; exact hQ,hact,?_,?_⟩,?_⟩
  · intro t ht z w
    obtain ⟨hin,hout⟩ := hK t ht
    refine ⟨by rw [hin]; exact (kernel_readout _ _ _).symm,
      by rw [hout]; exact (kernel_readout _ _ _).symm,?_⟩
    apply readout_injective
    unfold nativeKernel
    rw [kernel_readout,kernel_readout,hact,hact]
    have h := congrFun (congrFun hout (pointReadout z)) (pointReadout w)
    simpa only [GlobalReturnSelection.returnedKernel,hin] using h
  · rw [hd]
    exact hsection
  · intro a ha
    apply readout_injective
    rw [hd]
    exact (SelectedGeneratorIdentification.phase_unique u v hu (readout a) ha.2.2.1).trans
      (SelectedGeneratorIdentification.phase_unique u v hu δ hQ).symm

end Concise.NativeSelectedReturn
