import Drk.Papers.NoFreeParameters.StabilizerSectionDegeneracy
import Drk.Papers.NoFreeParameters.KernelEvaluationNaturality

/-!
Higher-dimensional degeneracy of the SAME actual produced section readouts.

First pass calculated section-stage symmetry through Realizes, and only then
decode spatial derivatives. Thus no derivative/limit interchange, derivative
continuity, prescribed matrix F, or kernel-section coherence premise is used.
The section may be an arbitrary function. A determinant-one anchor stabilizer
forces every decoded column onto the anchor when n > 2.

For the existing finite kernel-contraction recipe with axial sampling, stage
symmetry is calculated for every recursive depth. This gives an explicit
arbitrary-dimensional supplier once those stages are identified with the
actual presentation readout. No opaque A.value is declared to use that recipe.

The terminal contradiction concerns nondegeneracy of this SAME selected frame.
Neither nondegeneracy of the ambient metric nor preservation of a volume scalar
supplies that premise. The actual CH2 nondegenerate frame uses consecutive
events; an output-only axial frame is already degenerate in CH2.
-/

noncomputable section
namespace Drk.FPL.PresentationDegeneracy

open Matrix Filter Topology Drk.DRK
open SymmetricCandidateStates SectionFrameReconstruction KernelSectionTransport

section Limits

variable {K S I : Type*} [Zero K] [TopologicalSpace (K × S)]

/-- Evaluated symmetry fixes the complete actual section before any derivative
is taken. Only the section readout, not its spatial decoder, is continuous. -/
-- Review role: BRIDGE | PresentationDegeneracy.actual_section_fixed
theorem actual_section_fixed {n : ℕ}
    (A : Analytic.Presentations S (K × S) I) (l : Filter I) [NeBot l]
    (P : ClosureProposal K S) (hreal : Analytic.Realizes A l P)
    {s : S} {output : K × S} (hout : P.action s = some output)
    (readout : K × S → SectionFrameReconstruction.Section n)
    (hr : Continuous readout) (U : Matrix (Fin n) (Fin n) ℂ)
    (p q : A.presentation s)
    (hstage : ∀ᶠ j in l,
      readout (A.value s p j) = pullback U (readout (A.value s q j))) :
    pullback U (readout output) = readout output := by
  have hs := (hr.tendsto output).comp ((hreal s output).mp hout p)
  have ht := ((SectionActionIdentification.continuous_pullback U).tendsto
    (readout output)).comp ((hr.tendsto output).comp ((hreal s output).mp hout q))
  have ht' := ht.congr' (by
    filter_upwards [hstage] with j hj
    exact hj.symm)
  exact tendsto_nhds_unique ht' hs

/-- In n>2 the actual decoded spatial label is collinear with the input
anchor. No nonzero-response hypothesis is needed to prove this obstruction. -/
-- Review role: BRIDGE | PresentationDegeneracy.actual_label_eq_anchor
theorem actual_label_eq_anchor {n : ℕ} (hn : 2 < n) (a : Fin n) (degree : ℕ)
    (A : Analytic.Presentations S (K × S) I) (l : Filter I) [NeBot l]
    (P : ClosureProposal K S) (hreal : Analytic.Realizes A l P)
    {s : S} {output : K × S} (hout : P.action s = some output)
    (readout : K × S → SectionFrameReconstruction.Section n) (hr : Continuous readout)
    (hstage : ∀ U : Matrix (Fin n) (Fin n) ℂ,
      U.conjTranspose * U = 1 → U.det = 1 →
      U.mulVec (coordinateAnchor a) = coordinateAnchor a →
      ∃ p q : A.presentation s, ∀ᶠ j in l,
        readout (A.value s p j) = pullback U (readout (A.value s q j))) :
    labelFromSection degree (readout output) =
      (labelFromSection degree (readout output) a) • coordinateAnchor a := by
  apply StabilizerSectionDegeneracy.label_eq_anchor_of_stabilizer_fixed hn a degree
  intro U hU hdet hanchor
  obtain ⟨p, q, hcalc⟩ := hstage U hU hdet hanchor
  exact actual_section_fixed A l P hreal hout readout hr U p q hcalc

/-- Every column comes from the same actual output. The decoder is applied
after limit uniqueness; it need not be a continuous readout on raw functions. -/
-- Review role: BRIDGE | PresentationDegeneracy.actual_frame_det_zero
theorem actual_frame_det_zero {n : ℕ} (hn : 2 < n) (a : Fin n) (degree : ℕ)
    (A : Analytic.Presentations S (K × S) I) (l : Filter I) [NeBot l]
    (P : ClosureProposal K S) (hreal : Analytic.Realizes A l P)
    {s : S} {output : K × S} (hout : P.action s = some output)
    (readout : K × S → Fin n → SectionFrameReconstruction.Section n)
    (hr : ∀ i, Continuous (fun y => readout y i))
    (hstage : ∀ U : Matrix (Fin n) (Fin n) ℂ,
      U.conjTranspose * U = 1 → U.det = 1 →
      U.mulVec (coordinateAnchor a) = coordinateAnchor a →
      ∀ i, ∃ p q : A.presentation s, ∀ᶠ j in l,
        readout (A.value s p j) i = pullback U (readout (A.value s q j) i)) :
    (frameFromSections degree (readout output)).det = 0 := by
  apply StabilizerSectionDegeneracy.frame_det_zero_of_stabilizer_fixed hn a degree
  intro U hU hdet hanchor i
  obtain ⟨p, q, hcalc⟩ := hstage U hU hdet hanchor i
  exact actual_section_fixed A l P hreal hout (fun y => readout y i) (hr i) U p q hcalc

/-- Degeneracy excludes higher dimension when the SAME actual decoded frame
is nondegenerate. The premise is not replaced by ambient metric or volume
preservation; an invertible one-dimensional frame does not exclude n=1. -/
-- Review role: BRIDGE | PresentationDegeneracy.dimension_le_two_of_actual_frame
theorem dimension_le_two_of_actual_frame {n : ℕ} (a : Fin n) (degree : ℕ)
    (A : Analytic.Presentations S (K × S) I) (l : Filter I) [NeBot l]
    (P : ClosureProposal K S) (hreal : Analytic.Realizes A l P)
    {s : S} {output : K × S} (hout : P.action s = some output)
    (readout : K × S → Fin n → SectionFrameReconstruction.Section n)
    (hr : ∀ i, Continuous (fun y => readout y i))
    (hstage : ∀ U : Matrix (Fin n) (Fin n) ℂ,
      U.conjTranspose * U = 1 → U.det = 1 →
      U.mulVec (coordinateAnchor a) = coordinateAnchor a →
      ∀ i, ∃ p q : A.presentation s, ∀ᶠ j in l,
        readout (A.value s p j) i = pullback U (readout (A.value s q j) i))
    (hdet : (frameFromSections degree (readout output)).det ≠ 0) : n ≤ 2 := by
  by_contra! hn
  exact hdet (actual_frame_det_zero hn a degree A l P hreal hout readout hr hstage)

end Limits

section AxialCalculation

open KernelJetCarrier KernelEvaluationNaturality.Finite

variable {n : ℕ} {Sample : Type*} [Fintype Sample]

/-- Calculate symmetry of every recursive contraction with axial sample
labels. All coefficients, the whole section, and every evaluation are retained. -/
-- Review role: BRIDGE | PresentationDegeneracy.axial_stage_fixed
theorem axial_stage_fixed (compact : Bool) (degree : ℕ) (a : Fin n)
    (U : Matrix (Fin n) (Fin n) ℂ) (hU : U.conjTranspose * U = 1)
    (hanchor : U.mulVec (coordinateAnchor a) = coordinateAnchor a)
    (coeff : ℕ → Sample → ℂ) (weights : ℕ → Sample → ℂ) (r : ℂ) (depth : ℕ) :
    pullback U (stage compact degree (fun k i => coeff k i • coordinateAnchor a)
      weights depth (kernelSection compact degree (r • coordinateAnchor a))) =
    stage compact degree (fun k i => coeff k i • coordinateAnchor a)
      weights depth (kernelSection compact degree (r • coordinateAnchor a)) := by
  apply fixed_input_fixed_output compact degree U hU
  · intro k i
    rw [Matrix.mulVec_smul, hanchor]
  · exact axis_section_fixed compact degree U (coordinateAnchor a) hanchor r

/-- One actual presentation calculated by the recursive contraction recipe
suffices. Its stage symmetry is derived, not supplied as an hstage premise.
The explicit stage-identification equation still concerns this same family. -/
-- Review role: BRIDGE | PresentationDegeneracy.actual_axial_label_eq_anchor
theorem actual_axial_label_eq_anchor {K S I : Type*}
    [Zero K] [TopologicalSpace (K × S)]
    (hn : 2 < n) (compact : Bool) (degree : ℕ) (a : Fin n)
    (A : Analytic.Presentations S (K × S) I) (l : Filter I) [NeBot l]
    (P : ClosureProposal K S) (hreal : Analytic.Realizes A l P)
    {s : S} {output : K × S} (hout : P.action s = some output)
    (readout : K × S → SectionFrameReconstruction.Section n) (hr : Continuous readout)
    (q : A.presentation s) (coeff : I → ℕ → Sample → ℂ)
    (weights : I → ℕ → Sample → ℂ) (depth : I → ℕ) (r : ℂ)
    (hcalc : ∀ᶠ j in l, readout (A.value s q j) =
      stage compact degree (fun k i => coeff j k i • coordinateAnchor a)
        (weights j) (depth j) (kernelSection compact degree (r • coordinateAnchor a))) :
    labelFromSection degree (readout output) =
      (labelFromSection degree (readout output) a) • coordinateAnchor a := by
  apply actual_label_eq_anchor hn a degree A l P hreal hout readout hr
  intro U hU _ hanchor
  refine ⟨q, q, ?_⟩
  filter_upwards [hcalc] with j hj
  rw [hj]
  exact (axial_stage_fixed compact degree a U hU hanchor
    (coeff j) (weights j) r (depth j)).symm

end AxialCalculation
end Drk.FPL.PresentationDegeneracy
