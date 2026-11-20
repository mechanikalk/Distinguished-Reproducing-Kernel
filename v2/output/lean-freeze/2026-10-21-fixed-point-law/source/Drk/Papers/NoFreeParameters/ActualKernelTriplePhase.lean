import Drk.Papers.NoFreeParameters.KernelTriplePhase
import Drk.Papers.NoFreeParameters.ActualKernelPhaseCovector
import Drk.Papers.NoFreeParameters.RecursivePhaseWitness

/-!
A gauge-independent three-point response of the actual produced sections.
The triple uses the maintained kernel of the base successor and the points
0, q/2, q(t)/2, where q(t) is produced by the admitted input phase curve.
Every point lies in the regular interior. The kernel itself is not rescaled:
only the three-point observable is divided by its diagonal kernel values.

Its imaginary first variation is nonzero on BOTH signed branches, while its
logarithmic phase derivative is the previously calculated -3/5 or -1. This
supplies a nonreal triple from actual generated content, not arbitrary probes.
It does not identify candidate H/O transports with that same response or
derive their scalar-fiber transport law from the full reproductive datum.
-/

noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace Drk.FPL.ActualKernelTriplePhase

open Matrix KernelJetCarrier GlobalReturnSuccessor IntrinsicPhaseSuccessor
open ProducedBoundaryResponse ActualBoundaryScalarReadout KernelTriplePhase

variable {compact : Bool} {Index : Type*}

/-- The normalized triple in the literal kernel maintained by the actual
successor, along its produced-marker input-phase variation. -/
-- Review role: SUPPORT | ActualKernelTriplePhase.actualTriple
def actualTriple (s : State compact Index) (t : ℝ) : ℂ :=
  normalizedTriple ((gluedProposal compact Index).successor s).kernelIn
    0 (halfAnchor s) (halfAnchor (phaseCurve compact Index s t))

/-- Actual renewed carriage identifies the kernel in the triple, with its
original sign, degree and normalization unchanged. -/
-- Review role: BRIDGE | ActualKernelTriplePhase.actualTriple_eq_canonical
theorem actualTriple_eq_canonical {s : State compact Index}
    (hs : GluedAdmitted compact Index s) (t : ℝ) :
    actualTriple s t = normalizedTriple (kernel compact 3)
      0 (halfAnchor s) (halfAnchor (phaseCurve compact Index s t)) := by
  have hk := (glued_step_admitted compact Index hs).1
  change normalizedTriple ((gluedProposal compact Index).successor s).kernelIn _ _ _ = _
  rw [show ((gluedProposal compact Index).successor s).kernelIn = kernel compact 3 from hk]

/-- Both moving nonzero vertices have the same positive diagonal value. -/
-- Review role: BRIDGE | ActualKernelTriplePhase.halfAnchor_diagonal
theorem halfAnchor_diagonal {s : State compact Index}
    (hs : GluedAdmitted compact Index s) :
    kernel compact 3 (halfAnchor s) (halfAnchor s) = (baseValue compact : ℂ) := by
  have h := variedValue_zero hs
  simpa only [variedValue, sectionValue, phase_curve_zero,
    producedMarker_formula hs, kernelSection] using h

/-- The actual triple remains inside the regular unit-ball chart on both
branches, including every value of the admitted input phase parameter. -/
-- Review role: BRIDGE | ActualKernelTriplePhase.actual_vertices_interior
theorem actual_vertices_interior {s : State compact Index}
    (hs : GluedAdmitted compact Index s) (t : ℝ) :
    (∑ i, Complex.normSq ((0 : Vec) i)) < 1 ∧
      (∑ i, Complex.normSq (halfAnchor s i)) < 1 ∧
      (∑ i, Complex.normSq (halfAnchor (phaseCurve compact Index s t) i)) < 1 := by
  rw [halfAnchor_normSq hs, halfAnchor_normSq (phase_curve_admitted compact Index hs t)]
  norm_num

/-- The two origin factors are one. The remaining numerator is precisely
the actual varied marker evaluation, not a newly selected section value. -/
-- Review role: MAIN | ActualKernelTriplePhase.actualTriple_formula
theorem actualTriple_formula {s : State compact Index}
    (hs : GluedAdmitted compact Index s) (t : ℝ) :
    actualTriple s t = variedValue s t / (baseValue compact : ℂ) ^ 2 := by
  rw [actualTriple_eq_canonical hs]
  have hleft (z : Vec) : kernel compact 3 0 z = 1 := by simp [kernel, overlap]
  have hright (z : Vec) : kernel compact 3 z 0 = 1 := by simp [kernel, overlap]
  have hv : kernel compact 3 (halfAnchor s) (halfAnchor (phaseCurve compact Index s t)) =
      variedValue s t := by
    rw [variedValue, sectionValue,
      producedMarker_formula (phase_curve_admitted compact Index hs t)]
    rfl
  rw [normalizedTriple, triple, hleft, hright, hleft, halfAnchor_diagonal hs,
    halfAnchor_diagonal (phase_curve_admitted compact Index hs t), hv]
  simp only [one_mul, mul_one, pow_two]

/-- At the base input the normalized triple is positive, and the logarithm
can be differentiated on its ordinary analytic branch. -/
-- Review role: BRIDGE | ActualKernelTriplePhase.actualTriple_zero
theorem actualTriple_zero {s : State compact Index}
    (hs : GluedAdmitted compact Index s) :
    actualTriple s 0 = ((baseValue compact)⁻¹ : ℝ) := by
  rw [actualTriple_formula hs, variedValue_zero hs]
  cases compact <;> norm_num [baseValue]

/-- The derivative follows after identifying the literal produced section.
There is no interchange of a presentation limit and differentiation. -/
-- Review role: MAIN | ActualKernelTriplePhase.actualTriple_hasDerivAt
theorem actualTriple_hasDerivAt {s : State compact Index}
    (hs : GluedAdmitted compact Index s) :
    HasDerivAt (actualTriple s)
      (((scalarVelocity compact : ℂ) * Complex.I) / (baseValue compact : ℂ) ^ 2) 0 := by
  convert (variedValue_hasDerivAt hs).div_const ((baseValue compact : ℂ) ^ 2) using 1
  funext t
  exact actualTriple_formula hs t

/-- The endpoint-weight-independent observable has an explicit nonzero
imaginary derivative on each signed geometric branch. -/
-- Review role: MAIN | ActualKernelTriplePhase.actualTriple_imag_derivative
theorem actualTriple_imag_derivative {s : State compact Index}
    (hs : GluedAdmitted compact Index s) :
    HasDerivAt (fun t => (actualTriple s t).im)
      (if compact then (-192 / 625 : ℝ) else -27 / 64) 0 := by
  have h := Complex.imCLM.hasFDerivAt.comp_hasDerivAt 0 (actualTriple_hasDerivAt hs)
  cases compact <;>
    norm_num [baseValue, scalarVelocity, Complex.imCLM_apply, Complex.div_im,
      Complex.normSq_apply] at h ⊢ <;> exact h

/-- Dividing by positive diagonal values leaves the actual logarithmic
phase response unchanged. -/
-- Review role: MAIN | ActualKernelTriplePhase.actualTriple_log_phase_derivative
theorem actualTriple_log_phase_derivative {s : State compact Index}
    (hs : GluedAdmitted compact Index s) :
    HasDerivAt (fun t => (Complex.log (actualTriple s t)).im)
      (if compact then (-3 / 5 : ℝ) else -1) 0 := by
  have hz : actualTriple s 0 ∈ Complex.slitPlane := by
    rw [actualTriple_zero hs, Complex.ofReal_mem_slitPlane]
    exact inv_pos.mpr (baseValue_positive compact)
  have h := Complex.imCLM.hasFDerivAt.comp_hasDerivAt 0
    ((actualTriple_hasDerivAt hs).clog_real hz)
  rw [actualTriple_zero hs] at h
  cases compact <;>
    norm_num [baseValue, scalarVelocity, Complex.imCLM_apply, Complex.div_im,
      Complex.normSq_apply] at h ⊢ <;> exact h

/-- Nonzero first variation supplies a genuinely nonreal actual triple;
one does not need to insert an arbitrary nonreal kernel probe as a premise. -/
-- Review role: MAIN | ActualKernelTriplePhase.exists_nonreal_actualTriple
theorem exists_nonreal_actualTriple {s : State compact Index}
    (hs : GluedAdmitted compact Index s) : ∃ t : ℝ, (actualTriple s t).im ≠ 0 := by
  by_contra h
  push Not at h
  have hf : (fun t => (actualTriple s t).im) = fun _ : ℝ => 0 := funext h
  have hd := actualTriple_imag_derivative hs
  rw [hf] at hd
  have he := hd.unique (hasDerivAt_const (0 : ℝ) (0 : ℝ))
  cases compact <;> norm_num at he

/-- A transport identification conjugating this entire actual observable
while fixing it contradicts its calculated nonzero first variation. -/
-- Review role: MAIN | ActualKernelTriplePhase.not_pointwise_conjugation_fixed
theorem not_pointwise_conjugation_fixed {s : State compact Index}
    (hs : GluedAdmitted compact Index s) :
    ¬ ∀ t : ℝ, actualTriple s t = star (actualTriple s t) := by
  intro h
  obtain ⟨t, ht⟩ := exists_nonreal_actualTriple hs
  have hi := congrArg Complex.im (h t)
  simp only [Complex.star_def, Complex.conj_im] at hi
  apply ht
  linarith

/-- The same nonreal gauge-independent response is supplied at every
renewed event of the actual reproductive history. -/
-- Review role: MAIN | ActualKernelTriplePhase.recursive_nonreal_actualTriple
theorem recursive_nonreal_actualTriple {s : State compact Index}
    (hs : GluedAdmitted compact Index s) (m : ℕ) :
    ∃ t : ℝ, (actualTriple (((gluedProposal compact Index).successor^[m]) s) t).im ≠ 0 :=
  exists_nonreal_actualTriple
    (Drk.DRK.RecursiveResponse.orbit_admitted (gluedProposal compact Index)
      (gluedDomain compact Index) (glued_branch compact Index) hs m)

private theorem axis_admitted (compact : Bool) :
    GluedAdmitted compact Unit (RecursivePhaseWitness.phaseSeed compact 1) :=
  PhaseSectionCalculation.phaseAxisCandidate_admitted compact Unit 1
    (by norm_num) (fun _ => (1 / 2 : ℂ))

/-- The half-radius marker of the actual unit-phase coordinate seed. -/
-- Review role: BRIDGE | ActualKernelTriplePhase.axis_halfAnchor
theorem axis_halfAnchor (compact : Bool) :
    halfAnchor (RecursivePhaseWitness.phaseSeed compact 1) = ![0, -1 / 2] := by
  have hs := axis_admitted compact
  have hq : producedAnchor (RecursivePhaseWitness.phaseSeed compact 1) =
      -CarriedAnchorFrame.companion (RecursivePhaseWitness.phaseSeed compact 1).phase
        (RecursivePhaseWitness.phaseSeed compact 1).direction := own_direction hs.2.2
  rw [halfAnchor, hq]
  funext i
  fin_cases i <;>
    simp [RecursivePhaseWitness.phaseSeed, PhaseSectionCalculation.phaseAxisCandidate,
      axisCandidate, sectionCandidate, CarriedAnchorFrame.companion]
  ring

/-- The varied literal output marker retains the same computed phase action. -/
-- Review role: BRIDGE | ActualKernelTriplePhase.axis_phase_halfAnchor
theorem axis_phase_halfAnchor (compact : Bool) (t : ℝ) :
    halfAnchor (phaseCurve compact Unit (RecursivePhaseWitness.phaseSeed compact 1) t) =
      ![0, -Complex.exp ((t : ℂ) * Complex.I) / 2] := by
  rw [halfAnchor, producedAnchor_phaseCurve (axis_admitted compact), smul_comm]
  change Complex.exp ((t : ℂ) * Complex.I) •
    halfAnchor (RecursivePhaseWitness.phaseSeed compact 1) = _
  rw [axis_halfAnchor]
  funext i
  fin_cases i <;> simp [Pi.smul_apply, smul_eq_mul]
  ring

/-- The explicit coordinate triple is the literal actual-event observable,
not a separate family of arbitrary kernel probes. -/
-- Review role: MAIN | ActualKernelTriplePhase.axis_seed_triple
theorem axis_seed_triple (compact : Bool) (t : ℝ) :
    actualTriple (RecursivePhaseWitness.phaseSeed compact 1) t =
      normalizedTriple (kernel compact 3) 0 (![0, -1 / 2] : Vec)
        ![0, -Complex.exp ((t : ℂ) * Complex.I) / 2] := by
  rw [actualTriple_eq_canonical (axis_admitted compact), axis_halfAnchor, axis_phase_halfAnchor]

/-- The actual nonzero response supplied to a coordinate-slice comparison. -/
-- Review role: MAIN | ActualKernelTriplePhase.axis_seed_imag_derivative
theorem axis_seed_imag_derivative (compact : Bool) :
    HasDerivAt (fun t : ℝ =>
      (normalizedTriple (kernel compact 3) 0 (![0, -1 / 2] : Vec)
        ![0, -Complex.exp ((t : ℂ) * Complex.I) / 2]).im)
      (if compact then (-192 / 625 : ℝ) else -27 / 64) 0 := by
  convert actualTriple_imag_derivative (axis_admitted compact) using 1
  funext t
  rw [axis_seed_triple]

end Drk.FPL.ActualKernelTriplePhase
-- Review setup: SUPPORT | unnamed instances and section setup; roles: docs/lean-review-roles.md
