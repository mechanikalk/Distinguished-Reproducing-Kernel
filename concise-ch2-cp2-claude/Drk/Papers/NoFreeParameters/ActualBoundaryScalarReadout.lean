import Drk.Papers.NoFreeParameters.ProducedBoundaryResponse
import Drk.Papers.NoFreeParameters.ActualBoundaryMarker
import Mathlib.Analysis.Calculus.Deriv.Star
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod

/-!
A calculated scalar first variation of the existing CH2/CP2 reproductive
construction, for every admitted carried-frame state and every renewed event.

At the actual produced unit anchor q, evaluate the canonical output marker
section k_(q(t)/2) at the fixed interior probe q/2 while the existing admitted
input phase curve produces q(t) = exp(it) q. The marker is transported by the
SAME state-generated section operator from the canonical input marker. Its
kernel is read from the actual successor; no new kernel or measure is chosen.
The canonical enrichment retains every old content entry and adds this marker.
The final witness is an evaluation of its literal indexed successor content.

The scalar is the imaginary part of this actual section value. Its derivative
is -64/27 on the noncompact branch and -75/64 on the compact branch. The scalar
readout quotient by its positive base value has derivatives -1 and -3/5; this
is a quotient of observables, not a rescaling of any kernel or section.
Full unitary transport moves the base probe and the varied whole input together.

This supplies the scalar, nonzero first variation, and transport laws for the
already implemented COMPLEX dimension-two construction. The imaginary-part
readout and its phase curve are complex-specific. They do not supply a
field-neutral scalar or an invariant real line for quaternionic/octonionic
boundary isotropy, and do not prove this candidate realizes the full DRK datum.
-/

noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace Drk.FPL.ActualBoundaryScalarReadout

open Matrix KernelJetCarrier KernelSectionTransport GlobalReturnSuccessor
open IntrinsicPhaseSuccessor ProducedBoundaryResponse ActualSuccessorCovariance

variable {compact : Bool} {Index : Type*}

/-- A regular interior probe calculated from the actual produced anchor. -/
-- Review role: SUPPORT | ActualBoundaryScalarReadout.halfAnchor
def halfAnchor (s : State compact Index) : Vec := (1 / 2 : ℂ) • producedAnchor s

/-- The canonical marker uses the input's maintained kernel and anchor. -/
-- Review role: SUPPORT | ActualBoundaryScalarReadout.inputMarker
def inputMarker (s : State compact Index) : Section :=
  fun z => s.kernelIn z ((1 / 2 : ℂ) • s.direction)

/-- The canonical marker at the actual output, using its internal kernel. -/
-- Review role: SUPPORT | ActualBoundaryScalarReadout.producedMarker
def producedMarker (s : State compact Index) : Section :=
  fun z => ((gluedProposal compact Index).successor s).kernelIn z (halfAnchor s)

-- Review role: BRIDGE | ActualBoundaryScalarReadout.producedMarker_formula
theorem producedMarker_formula {s : State compact Index}
    (hs : GluedAdmitted compact Index s) :
    producedMarker s = kernelSection compact 3 (halfAnchor s) := by
  have hk := (glued_step_admitted compact Index hs).1
  funext z
  change ((gluedProposal compact Index).successor s).kernelIn z (halfAnchor s) = _
  rw [show ((gluedProposal compact Index).successor s).kernelIn = kernel compact 3 from hk]
  rfl

/-- The actual common section action produces this marker from its canonical
input marker, without changing arbitrary other indexed content. -/
-- Review role: MAIN | ActualBoundaryScalarReadout.actual_marker_transport
theorem actual_marker_transport {s : State compact Index}
    (hs : GluedAdmitted compact Index s) :
    pullback (sharedReturn s.phase s.direction) (inputMarker s) = producedMarker s := by
  rw [producedMarker_formula hs]
  have hin : inputMarker s = kernelSection compact 3 ((1 / 2 : ℂ) • s.direction) := by
    funext z
    simp only [inputMarker, hs.1, kernelSection]
  rw [hin, pullback_section, Matrix.mulVec_smul]
  rfl

-- Review role: BRIDGE | ActualBoundaryScalarReadout.producedAnchor_phaseCurve
theorem producedAnchor_phaseCurve {s : State compact Index}
    (hs : GluedAdmitted compact Index s) (t : ℝ) :
    producedAnchor (phaseCurve compact Index s t) =
      Complex.exp ((t : ℂ) * Complex.I) • producedAnchor s := by
  have hq : producedAnchor s = -CarriedAnchorFrame.companion s.phase s.direction :=
    own_direction hs.2.2
  change ((gluedProposal compact Index).successor (phaseCurve compact Index s t)).direction = _
  rw [phase_successor_direction compact Index hs, hq, smul_neg]

-- Review role: SUPPORT | ActualBoundaryScalarReadout.producedAnchor_normSq
theorem producedAnchor_normSq {s : State compact Index}
    (hs : GluedAdmitted compact Index s) :
    ∑ i, Complex.normSq (producedAnchor s i) = 1 :=
  (glued_step_admitted compact Index hs).2.2

-- Review role: BRIDGE | ActualBoundaryScalarReadout.halfAnchor_normSq
theorem halfAnchor_normSq {s : State compact Index}
    (hs : GluedAdmitted compact Index s) :
    ∑ i, Complex.normSq (halfAnchor s i) = 1 / 4 := by
  have hq := producedAnchor_normSq hs
  simp only [halfAnchor, Pi.smul_apply, smul_eq_mul, map_mul]
  norm_num [map_div₀]
  simp only [Fin.sum_univ_two] at hq
  nlinarith

private theorem overlap_smul_pair (a b : ℂ) (u v : Vec) :
    overlap (a • u) (b • v) = a * star b * overlap u v := by
  simp only [overlap, Fin.sum_univ_two, Pi.smul_apply, smul_eq_mul, StarMul.star_mul]
  ring

private theorem producedAnchor_overlap {s : State compact Index}
    (hs : GluedAdmitted compact Index s) : overlap (producedAnchor s) (producedAnchor s) = 1 := by
  have h := congrArg (fun r : ℝ => (r : ℂ)) (producedAnchor_normSq hs)
  simpa [overlap, Complex.normSq_eq_conj_mul_self, mul_comm] using h

/-- The same unit-anchor pairing gives the entire scalar phase dependence. -/
-- Review role: BRIDGE | ActualBoundaryScalarReadout.halfAnchor_phase_overlap
theorem halfAnchor_phase_overlap {s : State compact Index}
    (hs : GluedAdmitted compact Index s) (t : ℝ) :
    overlap (halfAnchor s) (halfAnchor (phaseCurve compact Index s t)) =
      (1 / 4 : ℂ) * star (Complex.exp ((t : ℂ) * Complex.I)) := by
  simp only [halfAnchor, producedAnchor_phaseCurve hs, smul_smul]
  rw [overlap_smul_pair, producedAnchor_overlap hs]
  norm_num
  ring

/-- The actual output marker of t is measured using the base event's probe. -/
-- Review role: SUPPORT | ActualBoundaryScalarReadout.sectionValue
def sectionValue (s t : State compact Index) : ℂ := producedMarker t (halfAnchor s)

-- Review role: SUPPORT | ActualBoundaryScalarReadout.variedValue
def variedValue (s : State compact Index) (t : ℝ) : ℂ :=
  sectionValue s (phaseCurve compact Index s t)

-- Review role: SUPPORT | ActualBoundaryScalarReadout.variedScalar
def variedScalar (s : State compact Index) (t : ℝ) : ℝ := (variedValue s t).im

/-- Explicit section value from the actual kernel, without normalization. -/
-- Review role: MAIN | ActualBoundaryScalarReadout.variedValue_formula
theorem variedValue_formula {s : State compact Index}
    (hs : GluedAdmitted compact Index s) (t : ℝ) :
    variedValue s t = if compact then
      (1 + (1 / 4 : ℂ) * star (Complex.exp ((t : ℂ) * Complex.I))) ^ 3 else
      ((1 - (1 / 4 : ℂ) * star (Complex.exp ((t : ℂ) * Complex.I))) ^ 3)⁻¹ := by
  rw [variedValue, sectionValue, producedMarker_formula (phase_curve_admitted compact Index hs t)]
  simp only [kernelSection, kernel, halfAnchor_phase_overlap hs]

/-- Base kernel values are positive and nonzero on both signed branches. -/
-- Review role: SUPPORT | ActualBoundaryScalarReadout.baseValue
def baseValue (compact : Bool) : ℝ := if compact then 125 / 64 else 64 / 27

-- Review role: SUPPORT | ActualBoundaryScalarReadout.scalarVelocity
def scalarVelocity (compact : Bool) : ℝ := if compact then -75 / 64 else -64 / 27

-- Review role: BRIDGE | ActualBoundaryScalarReadout.variedValue_zero
theorem variedValue_zero {s : State compact Index}
    (hs : GluedAdmitted compact Index s) : variedValue s 0 = (baseValue compact : ℂ) := by
  rw [variedValue_formula hs]
  cases compact <;> norm_num [baseValue]

/-- Moving the section and its probe together gives the unchanged real
diagonal kernel value, whereas the first-variation readout fixes the base probe. -/
-- Review role: BRIDGE | ActualBoundaryScalarReadout.co_moving_scalar_zero
theorem co_moving_scalar_zero {s : State compact Index}
    (hs : GluedAdmitted compact Index s) (t : ℝ) :
    (sectionValue (phaseCurve compact Index s t) (phaseCurve compact Index s t)).im = 0 := by
  have h := variedValue_zero (phase_curve_admitted compact Index hs t)
  simp only [variedValue, phase_curve_zero] at h
  rw [h]
  simp

-- Review role: SUPPORT | ActualBoundaryScalarReadout.baseValue_positive
theorem baseValue_positive (compact : Bool) : 0 < baseValue compact := by
  cases compact <;> norm_num [baseValue]

-- Review role: SUPPORT | ActualBoundaryScalarReadout.scalarVelocity_nonzero
theorem scalarVelocity_nonzero (compact : Bool) : scalarVelocity compact ≠ 0 := by
  cases compact <;> norm_num [scalarVelocity]

/-- The same half-anchor evaluation has a calculated differential for every
label curve. No sphere-tangent or one-dimensional response premise is needed. -/
-- Review role: BRIDGE | ActualBoundaryScalarReadout.half_marker_curve_derivative
theorem half_marker_curve_derivative {q v : Vec} {curve : ℝ → Vec}
    (hq : ∑ i, Complex.normSq (q i) = 1) (hbase : curve 0 = q)
    (hcurve : HasDerivAt curve v 0) :
    HasDerivAt (fun t => kernel compact 3 ((1 / 2 : ℂ) • q)
      ((1 / 2 : ℂ) • curve t))
      (-(scalarVelocity compact : ℂ) * overlap q v) 0 := by
  have hunit : overlap q q = 1 := by
    have h := congrArg (fun r : ℝ => (r : ℂ)) hq
    simpa [overlap, Complex.normSq_eq_conj_mul_self, mul_comm] using h
  have hpair : HasDerivAt (fun t => overlap q (curve t)) (overlap q v) 0 := by
    have hi := hasDerivAt_pi.mp hcurve
    simpa only [overlap, Fin.sum_univ_two] using
      ((hi 0).star.const_mul (q 0)).add ((hi 1).star.const_mul (q 1))
  have hquarter := hpair.const_mul (1 / 4 : ℂ)
  have hfun (t : ℝ) :
      overlap ((1 / 2 : ℂ) • q) ((1 / 2 : ℂ) • curve t) =
        (1 / 4 : ℂ) * overlap q (curve t) := by
    rw [overlap_smul_pair]
    norm_num
  cases compact
  · have hpow := ((hasDerivAt_const (0 : ℝ) (1 : ℂ)).sub hquarter).pow 3
    have h := (hasDerivAt_inv (x := (27 / 64 : ℂ)) (by norm_num)).scomp_of_eq
      (0 : ℝ) hpow (by norm_num [hbase, hunit])
    convert h using 1
    · funext t
      simp only [kernel, Bool.false_eq_true, ↓reduceIte, hfun, Function.comp_def]
      rfl
    · norm_num [scalarVelocity, hbase, hunit, smul_eq_mul]
      ring
  · have h := ((hasDerivAt_const (0 : ℝ) (1 : ℂ)).add hquarter).pow 3
    convert h using 1
    · funext t
      simp only [kernel, ↓reduceIte, hfun]
      rfl
    · norm_num [scalarVelocity, hbase, hunit]
      ring

/-- The produced-section scalar differentiates to the actual contact covector,
with the same explicit nonzero constant as its phase response. -/
-- Review role: MAIN | ActualBoundaryScalarReadout.half_marker_contact_derivative
theorem half_marker_contact_derivative {q v : Vec} {curve : ℝ → Vec}
    (hq : ∑ i, Complex.normSq (q i) = 1) (hbase : curve 0 = q)
    (hcurve : HasDerivAt curve v 0) :
    HasDerivAt (fun t => (kernel compact 3 ((1 / 2 : ℂ) • q)
      ((1 / 2 : ℂ) • curve t)).im)
      (scalarVelocity compact * contact q v) 0 := by
  have hswap : (overlap q v).im = -contact q v := by
    have h : overlap q v = star (overlap v q) := by
      simp [overlap, mul_comm]
    rw [h]
    simp [contact]
  have h := Complex.imCLM.hasFDerivAt.comp_hasDerivAt 0
    (half_marker_curve_derivative (compact := compact) hq hbase hcurve)
  simpa [Complex.mul_im, hswap] using h

/-- Differentiate the same actually produced section at its fixed interior probe. -/
-- Review role: MAIN | ActualBoundaryScalarReadout.variedValue_hasDerivAt
theorem variedValue_hasDerivAt {s : State compact Index}
    (hs : GluedAdmitted compact Index s) :
    HasDerivAt (variedValue s) ((scalarVelocity compact : ℂ) * Complex.I) 0 := by
  have hid : HasDerivAt (fun t : ℝ => (t : ℂ)) 1 0 := by
    simpa using Complex.ofRealCLM.hasDerivAt
  have hquarter : HasDerivAt
      (fun t : ℝ => (1 / 4 : ℂ) * star (Complex.exp ((t : ℂ) * Complex.I)))
      (-(Complex.I / 4)) 0 := by
    convert ((hid.mul_const Complex.I).cexp.star.const_mul (1 / 4 : ℂ)) using 1
    norm_num [Complex.star_def]
    ring
  cases compact
  · have hpow := ((hasDerivAt_const (0 : ℝ) (1 : ℂ)).sub hquarter).pow 3
    have h := (hasDerivAt_inv (x := (27 / 64 : ℂ)) (by norm_num)).scomp_of_eq
      (0 : ℝ) hpow (by norm_num)
    convert h using 1
    · funext t
      exact variedValue_formula hs t
    · norm_num [scalarVelocity, smul_eq_mul]
      ring
  · have h := ((hasDerivAt_const (0 : ℝ) (1 : ℂ)).add hquarter).pow 3
    convert h using 1
    · funext t
      exact variedValue_formula hs t
    · norm_num [scalarVelocity]
      ring

/-- Nonzero REAL first variation is computed, rather than supplied. -/
-- Review role: MAIN | ActualBoundaryScalarReadout.variedScalar_hasDerivAt
theorem variedScalar_hasDerivAt {s : State compact Index}
    (hs : GluedAdmitted compact Index s) :
    HasDerivAt (variedScalar s) (scalarVelocity compact) 0 := by
  have h := Complex.imCLM.hasFDerivAt.comp_hasDerivAt 0 (variedValue_hasDerivAt hs)
  simpa [variedScalar, Complex.mul_im] using h

/-- Division is applied only to the scalar observable, not to K or its section. -/
-- Review role: MAIN | ActualBoundaryScalarReadout.normalized_scalar_derivative
theorem normalized_scalar_derivative {s : State compact Index}
    (hs : GluedAdmitted compact Index s) :
    HasDerivAt (fun t => variedScalar s t / baseValue compact)
      (if compact then (-3 / 5 : ℝ) else -1) 0 := by
  have h := (variedScalar_hasDerivAt hs).div_const (baseValue compact)
  cases compact <;> norm_num [scalarVelocity, baseValue] at h ⊢ <;> exact h

-- Review role: BRIDGE | ActualBoundaryScalarReadout.producedAnchor_transport
theorem producedAnchor_transport (U : Matrix (Fin 2) (Fin 2) ℂ)
    (hU : U.conjTranspose * U = 1) {s : State compact Index}
    (hs : GluedAdmitted compact Index s) :
    producedAnchor (transportState compact Index U s) = U.mulVec (producedAnchor s) := by
  unfold producedAnchor
  rw [glued_successor_covariance compact Index U hU hs]
  rfl

-- Review role: BRIDGE | ActualBoundaryScalarReadout.halfAnchor_transport
theorem halfAnchor_transport (U : Matrix (Fin 2) (Fin 2) ℂ)
    (hU : U.conjTranspose * U = 1) {s : State compact Index}
    (hs : GluedAdmitted compact Index s) :
    halfAnchor (transportState compact Index U s) = U.mulVec (halfAnchor s) := by
  rw [halfAnchor, producedAnchor_transport U hU hs, halfAnchor, Matrix.mulVec_smul]

/-- Full input transport changes every carried field and both canonical probes. -/
-- Review role: MAIN | ActualBoundaryScalarReadout.sectionValue_transport
theorem sectionValue_transport (U : Matrix (Fin 2) (Fin 2) ℂ)
    (hU : U.conjTranspose * U = 1) {s t : State compact Index}
    (hs : GluedAdmitted compact Index s) (ht : GluedAdmitted compact Index t) :
    sectionValue (transportState compact Index U s) (transportState compact Index U t) =
      sectionValue s t := by
  simp only [sectionValue,
    producedMarker_formula (transportState_admitted compact Index U hU ht),
    producedMarker_formula ht, kernelSection, halfAnchor_transport U hU hs,
    halfAnchor_transport U hU ht]
  exact kernel_unitary_invariant compact 3 U hU _ _

-- Review role: BRIDGE | ActualBoundaryScalarReadout.phaseCurve_transport
theorem phaseCurve_transport (U : Matrix (Fin 2) (Fin 2) ℂ)
    (s : State compact Index) (t : ℝ) :
    transportState compact Index U (phaseCurve compact Index s t) =
      phaseCurve compact Index (transportState compact Index U s) t := by
  cases s
  simp [phaseCurve, transportState, mul_left_comm]

/-- The computed real scalar has exact transport multiplier one. -/
-- Review role: MAIN | ActualBoundaryScalarReadout.variedScalar_transport
theorem variedScalar_transport (U : Matrix (Fin 2) (Fin 2) ℂ)
    (hU : U.conjTranspose * U = 1) {s : State compact Index}
    (hs : GluedAdmitted compact Index s) (t : ℝ) :
    variedScalar (transportState compact Index U s) t = variedScalar s t := by
  unfold variedScalar variedValue
  rw [← phaseCurve_transport]
  rw [sectionValue_transport U hU hs (phase_curve_admitted compact Index hs t)]

/-- Evaluate the literal marker content of the actual phase-varied successor.
The enrichment preserves every pre-existing carried field and content entry. -/
-- Review role: SUPPORT | ActualBoundaryScalarReadout.indexedVariedScalar
def indexedVariedScalar (s : State compact Index) (t : ℝ) : ℝ :=
  ((((gluedProposal compact (Option Index)).successor
    (phaseCurve compact (Option Index) (ActualBoundaryMarker.enrich s) t)).content none
      : Section) (halfAnchor s)).im

-- Review role: BRIDGE | ActualBoundaryScalarReadout.indexedVariedScalar_eq
theorem indexedVariedScalar_eq {s : State compact Index}
    (hs : GluedAdmitted compact Index s) (t : ℝ) :
    indexedVariedScalar s t = variedScalar s t := by
  rw [indexedVariedScalar, ← ActualBoundaryMarker.phase_curve,
    ActualBoundaryMarker.produced_content]
  simp only [variedScalar, variedValue, sectionValue,
    producedMarker_formula (phase_curve_admitted compact Index hs t), halfAnchor]

/-- All ingredients are supplied by the admitted construction: the scalar is
the imaginary evaluation of actual produced content, with nonzero derivative. -/
-- Review role: MAIN | ActualBoundaryScalarReadout.indexed_scalar_witness
theorem indexed_scalar_witness {s : State compact Index}
    (hs : GluedAdmitted compact Index s) :
    HasDerivAt (indexedVariedScalar s) (scalarVelocity compact) 0 ∧
      scalarVelocity compact ≠ 0 := by
  refine ⟨?_, scalarVelocity_nonzero compact⟩
  convert variedScalar_hasDerivAt hs using 1
  funext t
  exact indexedVariedScalar_eq hs t

/-- The literal produced-content scalar respects transport of the full input. -/
-- Review role: MAIN | ActualBoundaryScalarReadout.indexed_scalar_transport
theorem indexed_scalar_transport (U : Matrix (Fin 2) (Fin 2) ℂ)
    (hU : U.conjTranspose * U = 1) {s : State compact Index}
    (hs : GluedAdmitted compact Index s) (t : ℝ) :
    indexedVariedScalar (transportState compact Index U s) t =
      indexedVariedScalar s t := by
  rw [indexedVariedScalar_eq (transportState_admitted compact Index U hU hs),
    indexedVariedScalar_eq hs, variedScalar_transport U hU hs]

/-- The same scalar witness exists at every actual renewed event. -/
-- Review role: MAIN | ActualBoundaryScalarReadout.recursive_scalar_witness
theorem recursive_scalar_witness {s : State compact Index}
    (hs : GluedAdmitted compact Index s) (m : ℕ) :
    (∀ t : ℝ, GluedAdmitted compact Index
      (phaseCurve compact Index (((gluedProposal compact Index).successor^[m]) s) t)) ∧
    HasDerivAt (variedScalar (((gluedProposal compact Index).successor^[m]) s))
      (scalarVelocity compact) 0 ∧ scalarVelocity compact ≠ 0 := by
  have hm := Drk.DRK.RecursiveResponse.orbit_admitted (gluedProposal compact Index)
    (gluedDomain compact Index) (glued_branch compact Index) hs m
  exact ⟨phase_curve_admitted compact Index hm, variedScalar_hasDerivAt hm,
    scalarVelocity_nonzero compact⟩

/-- The literal produced-content witness recurs at every actual renewed input. -/
-- Review role: MAIN | ActualBoundaryScalarReadout.recursive_indexed_scalar_witness
theorem recursive_indexed_scalar_witness {s : State compact Index}
    (hs : GluedAdmitted compact Index s) (m : ℕ) :
    HasDerivAt (indexedVariedScalar (((gluedProposal compact Index).successor^[m]) s))
      (scalarVelocity compact) 0 ∧ scalarVelocity compact ≠ 0 := by
  exact indexed_scalar_witness
    (Drk.DRK.RecursiveResponse.orbit_admitted (gluedProposal compact Index)
      (gluedDomain compact Index) (glued_branch compact Index) hs m)

end Drk.FPL.ActualBoundaryScalarReadout
