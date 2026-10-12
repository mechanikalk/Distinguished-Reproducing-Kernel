import Drk.Papers.NoFreeParameters.ActualBoundaryScalarReadout

noncomputable section
open Drk.FPL GlobalReturnSuccessor IntrinsicPhaseSuccessor
open PhaseSectionCalculation RecursivePhaseWitness ProducedBoundaryResponse
open KernelJetCarrier ActualSuccessorCovariance ActualBoundaryScalarReadout

local instance : NormedSpace ℝ ℂ := NormedSpace.restrictScalars ℝ ℂ ℂ
local instance : ContinuousSMul ℝ ℂ where
  continuous_smul := by
    simpa only [Complex.real_smul] using
      (Complex.continuous_ofReal.comp continuous_fst).mul continuous_snd

private theorem seed_admitted (compact : Bool) :
    GluedAdmitted compact Unit (phaseSeed compact 1) :=
  phaseAxisCandidate_admitted compact Unit 1 (by norm_num) (fun _ => (1 / 2 : ℂ))

private theorem line_derivative (q v : Vec) :
    HasDerivAt (fun t : ℝ => q + t • v) v 0 := by
  apply hasDerivAt_pi.mpr
  intro i
  have ht : HasDerivAt (fun t : ℝ => (t : ℂ)) 1 0 := by
    simpa using Complex.ofRealCLM.hasDerivAt
  simpa only [Pi.add_apply, Pi.smul_apply, Complex.real_smul, one_mul] using
    (ht.mul_const (v i)).const_add (q i)

-- Literal produced marker content has the calculated noncompact derivative.
example : HasDerivAt (indexedVariedScalar (phaseSeed false 1)) (-64 / 27) 0 := by
  simpa only [scalarVelocity, Bool.false_eq_true, ↓reduceIte] using
    (indexed_scalar_witness (seed_admitted false)).1

-- The compact branch retains its different, unnormalized kernel constant.
example : HasDerivAt (indexedVariedScalar (phaseSeed true 1)) (-75 / 64) 0 := by
  simpa only [scalarVelocity, ↓reduceIte] using
    (indexed_scalar_witness (seed_admitted true)).1

-- Observable normalization does not replace the actual maintained section.
example : HasDerivAt
    (fun t => variedScalar (phaseSeed false 1) t / (64 / 27)) (-1) 0 := by
  simpa only [baseValue, Bool.false_eq_true, ↓reduceIte] using
    normalized_scalar_derivative (seed_admitted false)

example : HasDerivAt
    (fun t => variedScalar (phaseSeed true 1) t / (125 / 64)) (-3 / 5) 0 := by
  simpa only [baseValue, ↓reduceIte] using
    normalized_scalar_derivative (seed_admitted true)

-- No pre-existing indexed section, or even inhabited index type, is required.
example (compact : Bool) (s : State compact Empty) (hs : GluedAdmitted compact Empty s) :
    HasDerivAt (indexedVariedScalar s) (scalarVelocity compact) 0 ∧
      scalarVelocity compact ≠ 0 := indexed_scalar_witness hs

-- Complete transport moves the stored content, phase, kernel, and both probes.
example {compact : Bool} {Index : Type*} (s : State compact Index)
    (hs : GluedAdmitted compact Index s) (U : Matrix (Fin 2) (Fin 2) ℂ)
    (hU : U.conjTranspose * U = 1) (t : ℝ) :
    indexedVariedScalar (transportState compact Index U s) t = indexedVariedScalar s t :=
  indexed_scalar_transport U hU hs t

-- The same literal-content derivative is supplied at a renewed event.
example (compact : Bool) :
    HasDerivAt
      (indexedVariedScalar (((gluedProposal compact Unit).successor^[5]) (phaseSeed compact 1)))
      (scalarVelocity compact) 0 ∧ scalarVelocity compact ≠ 0 :=
  recursive_indexed_scalar_witness (seed_admitted compact) 5

-- Horizontal labels are killed by this differential, not just by the selected curve.
example (compact : Bool) (q v : Vec) (hq : ∑ i, Complex.normSq (q i) = 1)
    (hv : overlap v q = 0) :
    HasDerivAt (fun t : ℝ =>
      (kernel compact 3 ((1 / 2 : ℂ) • q) ((1 / 2 : ℂ) • (q + t • v))).im) 0 0 := by
  have hc := line_derivative q v
  simpa [contact, hv] using
    half_marker_contact_derivative (compact := compact) hq (by simp) hc

-- The same differential detects the actual vertical direction with unit contact.
example (compact : Bool) (q : Vec) (hq : ∑ i, Complex.normSq (q i) = 1) :
    HasDerivAt (fun t : ℝ =>
      (kernel compact 3 ((1 / 2 : ℂ) • q)
        ((1 / 2 : ℂ) • (q + t • (Complex.I • q)))).im) (scalarVelocity compact) 0 := by
  have hc := line_derivative q (Complex.I • q)
  have h := half_marker_contact_derivative (compact := compact) hq (by simp) hc
  simpa only [(vertical_contact hq).1, mul_one] using h

-- Simultaneous phase transport of label and probe has zero imaginary readout.
example (compact : Bool) (t : ℝ) :
    (sectionValue (phaseCurve compact Unit (phaseSeed compact 1) t)
      (phaseCurve compact Unit (phaseSeed compact 1) t)).im = 0 :=
  co_moving_scalar_zero (seed_admitted compact) t

#print axioms producedMarker_formula
#print axioms actual_marker_transport
#print axioms producedAnchor_phaseCurve
#print axioms producedAnchor_normSq
#print axioms halfAnchor_normSq
#print axioms halfAnchor_phase_overlap
#print axioms variedValue_formula
#print axioms variedValue_zero
#print axioms co_moving_scalar_zero
#print axioms baseValue_positive
#print axioms scalarVelocity_nonzero
#print axioms half_marker_curve_derivative
#print axioms half_marker_contact_derivative
#print axioms variedValue_hasDerivAt
#print axioms variedScalar_hasDerivAt
#print axioms normalized_scalar_derivative
#print axioms producedAnchor_transport
#print axioms halfAnchor_transport
#print axioms sectionValue_transport
#print axioms phaseCurve_transport
#print axioms variedScalar_transport
#print axioms indexedVariedScalar_eq
#print axioms indexed_scalar_witness
#print axioms indexed_scalar_transport
#print axioms recursive_scalar_witness
#print axioms recursive_indexed_scalar_witness
