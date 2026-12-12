import Drk.Papers.DistinguishedReproducingKernel.FixedMeasure
import Drk.Papers.DistinguishedReproducingKernel.Analytic
import Drk.Papers.NoFreeParameters.ActualSuccessorJets
import Drk.Papers.NoFreeParameters.RecursivePhaseWitness
import Drk.Papers.NoFreeParameters.ActualSuccessorCovariance
import Drk.Papers.NoFreeParameters.IntrinsicPresentationTransport

/-!
Integral evaluation presentations of the already constructed section successor.
The domain X, its coordinate realization, and a single reproducing measure
are explicit inputs. No reproducing measure on all of noncompact C² is
asserted. The domain label action realizes the same state-derived sharedReturn.

Each presentation value below is the displayed integrable convolution, not
an alias for the desired output. Its index is constant because it evaluates
the complete integral exactly, rather than a truncation. The calculated
identity then supplies its limit and identifies it with actual successor
content. This represents the existing construction; it does not derive its
return formula or a universal admission rule from ordinary reproduction.
-/

noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace Drk.FPL.ActualSectionPresentation

open MeasureTheory Filter Topology
open Drk.DRK Drk.DRK.FixedMeasure
open GlobalReturnSuccessor KernelJetCarrier KernelSectionTransport ActualSuccessorJets
open IntrinsicPhaseSuccessor RecursivePhaseWitness

variable {X : Type*} [MeasurableSpace X]

/-- Evaluate transported input content by convolution with the same kernel
and the same measure. The transport appears inside the integrand. -/
-- Review role: SUPPORT | ActualSectionPresentation.transportedEvaluation
def transportedEvaluation (μ : Measure X) (K : X → X → ℂ)
    (F : X ≃ X) (z w : X) : ℂ :=
  ∫ x, K z (F x) * K x w ∂μ

/-- Integrability follows from reproduction at the inverse evaluation point. -/
-- Review role: BRIDGE | ActualSectionPresentation.transportedEvaluation_integrable
theorem transportedEvaluation_integrable (μ : Measure X) (K : X → X → ℂ)
    (hK : ReproducesWith μ K) (F : X ≃ X)
    (hcov : ∀ z w, K (F z) (F w) = K z w) (z w : X) :
    Integrable (fun x => K z (F x) * K x w) μ := by
  have he (x : X) : K z (F x) = K (F.symm z) x := by
    simpa using hcov (F.symm z) x
  simpa only [he] using hK.1 (F.symm z) w

/-- Exact transported evaluation with no residual scalar or measure change. -/
-- Review role: BRIDGE | ActualSectionPresentation.transportedEvaluation_eq
theorem transportedEvaluation_eq (μ : Measure X) (K : X → X → ℂ)
    (hK : ReproducesWith μ K) (F : X ≃ X)
    (hcov : ∀ z w, K (F z) (F w) = K z w) (z w : X) :
    transportedEvaluation μ K F z w = K z (F w) := by
  have he (x : X) : K z (F x) = K (F.symm z) x := by
    simpa using hcov (F.symm z) x
  unfold transportedEvaluation
  simp_rw [he]
  exact hK.2 (F.symm z) w

/-- Conjugate label actions give transported integral presentations with the
same evaluations. This follows by calculation; no measure substitution or
independent operator covariance is assumed. -/
-- Review role: BRIDGE | ActualSectionPresentation.transportedEvaluation_covariant
theorem transportedEvaluation_covariant (μ : Measure X) (K : X → X → ℂ)
    (hK : ReproducesWith μ K) (F G U : X ≃ X)
    (hF : ∀ z w, K (F z) (F w) = K z w)
    (hG : ∀ z w, K (G z) (G w) = K z w)
    (hU : ∀ z w, K (U z) (U w) = K z w)
    (hconj : ∀ w, G (U w) = U (F w)) (z w : X) :
    transportedEvaluation μ K G (U z) (U w) = transportedEvaluation μ K F z w := by
  rw [transportedEvaluation_eq μ K hK G hG,
    transportedEvaluation_eq μ K hK F hF, hconj, hU]

/-- In arbitrary dimension the represented intrinsic return supplies the
conjugacy used by the integral calculation. Exact return is needed only for
the original action F: the transported action G inherits it. The coordinate
identifications concern the SAME pair construction and remain explicit; this
does not identify an unspecified generic successor with that construction. -/
-- Review role: BRIDGE | ActualSectionPresentation.intrinsic_integral_covariant
theorem intrinsic_integral_covariant {n : ℕ}
    (compact : Bool) (p : ℕ) (μ : Measure X) (coord : X → Fin n → ℂ)
    (hinj : Function.Injective coord)
    (hK : ReproducesWith μ (fun z w => kernel compact p (coord z) (coord w)))
    (U : Matrix (Fin n) (Fin n) ℂ) (hU : U.conjTranspose * U = 1)
    (u v : Fin n → ℂ) (F G V : X ≃ X)
    (hF : ∀ w, coord (F w) = (CommutatorSelection.tangentGenerator u v).mulVec (coord w))
    (hG : ∀ w, coord (G w) =
      (CommutatorSelection.tangentGenerator (U.mulVec u) (U.mulVec v)).mulVec (coord w))
    (hV : ∀ w, coord (V w) = U.mulVec (coord w))
    (hreturn : ∀ z w, kernel compact p (coord (F z)) (coord (F w)) =
      kernel compact p (coord z) (coord w)) (z w : X) :
    transportedEvaluation μ (fun z w => kernel compact p (coord z) (coord w))
        G (V z) (V w) =
      transportedEvaluation μ (fun z w => kernel compact p (coord z) (coord w)) F z w := by
  let K : X → X → ℂ := fun z w => kernel compact p (coord z) (coord w)
  have hconj : ∀ x, G (V x) = V (F x) :=
    IntrinsicPresentationTransport.intrinsic_domain_conjugacy
      coord hinj U hU u v F G V hF hG hV
  have hVK (x y : X) : K (V x) (V y) = K x y := by
    dsimp only [K]
    rw [hV, hV]
    exact kernel_unitary_invariant compact p U hU _ _
  have hGK (x y : X) : K (G x) (G y) = K x y := by
    have h := hconj (V.symm x)
    have h' := hconj (V.symm y)
    simp only [Equiv.apply_symm_apply] at h h'
    rw [h, h', hVK]
    exact (hreturn (V.symm x) (V.symm y)).trans
      (by simpa only [Equiv.apply_symm_apply] using (hVK (V.symm x) (V.symm y)).symm)
  exact transportedEvaluation_covariant μ K hK F G V hreturn hGK hVK hconj z w

/-- The integrand uses exactly the sharedReturn supplied by this carried
frame, and its value is the content of that SAME actual glued successor. -/
-- Review role: BRIDGE | ActualSectionPresentation.actual_content_integral
theorem actual_content_integral (compact : Bool) (μ : Measure X) (coord : X → Vec)
    (hK : ReproducesWith μ (fun z w => kernel compact 3 (coord z) (coord w)))
    (δ : ℂ) (u : Vec) (hδ : ‖δ‖ = 1) (hu : ∑ i, Complex.normSq (u i) = 1)
    (F : X ≃ X) (hcoord : ∀ z, coord (F z) = (sharedReturn δ u).mulVec (coord z))
    (z w : X) :
    transportedEvaluation μ (fun z w => kernel compact 3 (coord z) (coord w)) F z w =
      (((gluedProposal compact Unit).successor
        (kernelSectionState compact δ u (coord w))).content () : Section) (coord z) := by
  have hcov : ∀ z w, kernel compact 3 (coord (F z)) (coord (F w)) =
      kernel compact 3 (coord z) (coord w) := by
    intro z w
    rw [hcoord, hcoord]
    exact kernel_unitary_invariant compact 3 _ (sharedReturn_unitary δ u hδ hu) _ _
  have he := transportedEvaluation_eq μ
    (fun z w => kernel compact 3 (coord z) (coord w)) hK F hcov z w
  change transportedEvaluation μ (fun z w => kernel compact 3 (coord z) (coord w)) F z w =
    pullback (sharedReturn δ u) (kernelSection compact 3 (coord w)) (coord z)
  rw [pullback_section]
  simpa only [hcoord, kernelSection] using he

/-- Exact integral-valued presentations indexed by input phase and evaluation
point. A stage is the complete integral, hence independent of the stage index. -/
-- Review role: SUPPORT | ActualSectionPresentation.phasePresentations
def phasePresentations (compact : Bool) (μ : Measure X) (coord : X → Vec)
    (F : ℂ → X ≃ X) (w : X) : Analytic.Presentations ℂ (X → ℂ) ℕ where
  presentation _ := Unit
  nonempty _ := inferInstance
  value δ _ _ z :=
    transportedEvaluation μ (fun z w => kernel compact 3 (coord z) (coord w)) (F δ) z w

/-- A represented half-axis input gives the same concrete first-event output
used in the existing recursive witness calculation. -/
-- Review role: BRIDGE | ActualSectionPresentation.phasePresentations_value
theorem phasePresentations_value (compact : Bool) (μ : Measure X) (coord : X → Vec)
    (hK : ReproducesWith μ (fun z w => kernel compact 3 (coord z) (coord w)))
    (F : ℂ → X ≃ X)
    (hcoord : ∀ δ : ℂ, ‖δ‖ = 1 → ∀ z,
      coord (F δ z) = (sharedReturn δ ![1, 0]).mulVec (coord z))
    (w : X) (hw : coord w = ![(1 / 2 : ℂ), 0])
    (δ : ℂ) (hδ : ‖δ‖ = 1) (p : Unit) (m : ℕ) (z : X) :
    (phasePresentations compact μ coord F w).value δ p m z =
      producedAfter compact 1 δ (coord z) := by
  have he := actual_content_integral compact μ coord hK δ ![1, 0] hδ
    (by norm_num [Fin.sum_univ_two]) (F δ) (hcoord δ hδ) z w
  have hs : kernelSectionState compact δ ![1, 0] (coord w) = phaseSeed compact δ := by
    rw [hw]
    rfl
  rw [hs] at he
  exact he

/-- The calculated integral presentations converge to the actual produced
section on the supplied domain. This is a readout realization, not a claim
about the full pair action on every possible state. -/
-- Review role: BRIDGE | ActualSectionPresentation.phasePresentations_stable
theorem phasePresentations_stable (compact : Bool) (μ : Measure X) (coord : X → Vec)
    (hK : ReproducesWith μ (fun z w => kernel compact 3 (coord z) (coord w)))
    (F : ℂ → X ≃ X)
    (hcoord : ∀ δ : ℂ, ‖δ‖ = 1 → ∀ z,
      coord (F δ z) = (sharedReturn δ ![1, 0]).mulVec (coord z))
    (w : X) (hw : coord w = ![(1 / 2 : ℂ), 0]) (δ : ℂ) (hδ : ‖δ‖ = 1) :
    (phasePresentations compact μ coord F w).StableAt atTop δ
      (fun z => producedAfter compact 1 δ (coord z)) := by
  intro p
  have he : (phasePresentations compact μ coord F w).value δ p =
      fun _ : ℕ => fun z => producedAfter compact 1 δ (coord z) := by
    funext m z
    exact phasePresentations_value compact μ coord hK F hcoord w hw δ hδ p m z
  rw [he]
  exact tendsto_const_nhds

/-- The explicit integral stages satisfy the actual constructor's phase
transport law. Both probes are represented in the supplied domain. This
calculation places no requirement on how phase or stage parameters are used. -/
-- Review role: BRIDGE | ActualSectionPresentation.phasePresentations_covariant
theorem phasePresentations_covariant
    (compact : Bool) (μ : Measure X) (coord : X → Vec)
    (hK : ReproducesWith μ (fun z w => kernel compact 3 (coord z) (coord w)))
    (F : ℂ → X ≃ X)
    (hcoord : ∀ δ : ℂ, ‖δ‖ = 1 → ∀ z,
      coord (F δ z) = (sharedReturn δ ![1, 0]).mulVec (coord z))
    (w : X) (hw : coord w = ![(1 / 2 : ℂ), 0])
    (U : Matrix (Fin 2) (Fin 2) ℂ) (hU : U.conjTranspose * U = 1)
    (hfix : U.mulVec (![1, 0] : Vec) = ![1, 0]) (δ : ℂ) (hδ : ‖δ‖ = 1)
    (z z' : X) (hz' : coord z' = U.conjTranspose.mulVec (coord z))
    (p q : Unit) (m : ℕ) :
    (phasePresentations compact μ coord F w).value (U.det * δ) p m z =
      (phasePresentations compact μ coord F w).value δ q m z' := by
  have hphase : ‖U.det * δ‖ = 1 := by
    rw [norm_mul, PhaseResponseSelection.unitary_det_norm U hU, hδ, one_mul]
  rw [phasePresentations_value compact μ coord hK F hcoord w hw (U.det * δ) hphase,
    phasePresentations_value compact μ coord hK F hcoord w hw δ hδ, hz']
  exact ActualSuccessorCovariance.producedAfter_covariant compact 1 U hU hfix δ hδ (coord z)

/-- The genuine integral evaluations reproduce the already calculated raw
phase witness at every stage, with both origin factors retained. -/
-- Review role: BRIDGE | ActualSectionPresentation.phasePresentations_witness
theorem phasePresentations_witness (compact : Bool) (μ : Measure X) (coord : X → Vec)
    (hK : ReproducesWith μ (fun z w => kernel compact 3 (coord z) (coord w)))
    (F : ℂ → X ≃ X)
    (hcoord : ∀ δ : ℂ, ‖δ‖ = 1 → ∀ z,
      coord (F δ z) = (sharedReturn δ ![1, 0]).mulVec (coord z))
    (w z base : X) (hw : coord w = ![(1 / 2 : ℂ), 0])
    (hz : coord z = ![0, (1 / 2 : ℂ)]) (hbase : coord base = 0) (m : ℕ) :
    let A := phasePresentations compact μ coord F w
    A.value (-1) () m z * A.value 1 () m base -
      A.value 1 () m z * A.value (-1) () m base =
        if compact then (49 / 32 : ℂ) else (6272 / 3375 : ℂ) := by
  dsimp only
  rw [phasePresentations_value compact μ coord hK F hcoord w hw (-1) (by norm_num),
    phasePresentations_value compact μ coord hK F hcoord w hw 1 (by norm_num),
    phasePresentations_value compact μ coord hK F hcoord w hw 1 (by norm_num),
    phasePresentations_value compact μ coord hK F hcoord w hw (-1) (by norm_num), hz, hbase]
  exact one_event_phase_witness compact

/-- Neither signed branch has a zero witness in these integral presentations. -/
-- Review role: BRIDGE | ActualSectionPresentation.phasePresentations_witness_ne_zero
theorem phasePresentations_witness_ne_zero
    (compact : Bool) (μ : Measure X) (coord : X → Vec)
    (hK : ReproducesWith μ (fun z w => kernel compact 3 (coord z) (coord w)))
    (F : ℂ → X ≃ X)
    (hcoord : ∀ δ : ℂ, ‖δ‖ = 1 → ∀ z,
      coord (F δ z) = (sharedReturn δ ![1, 0]).mulVec (coord z))
    (w z base : X) (hw : coord w = ![(1 / 2 : ℂ), 0])
    (hz : coord z = ![0, (1 / 2 : ℂ)]) (hbase : coord base = 0) (m : ℕ) :
    let A := phasePresentations compact μ coord F w
    A.value (-1) () m z * A.value 1 () m base -
      A.value 1 () m z * A.value (-1) () m base ≠ 0 := by
  dsimp only
  rw [phasePresentations_witness compact μ coord hK F hcoord w z base hw hz hbase m]
  cases compact <;> norm_num

end Drk.FPL.ActualSectionPresentation
