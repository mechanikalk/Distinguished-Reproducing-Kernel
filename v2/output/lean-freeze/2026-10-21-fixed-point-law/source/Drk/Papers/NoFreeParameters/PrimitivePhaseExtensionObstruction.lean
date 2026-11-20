import Drk.Papers.NoFreeParameters.QuaternionicInverterSquare
import Drk.Papers.NoFreeParameters.ActualKernelTriplePhase
import Drk.Papers.NoFreeParameters.KernelTriplePhaseVariation

/-!
The root obstruction can be tested on one produced scalar phase curve. It
need not identify a hypothetical kernel with the compact cubic kernel on
all pairs of chart points. Here the tested curve is the half-radius marker
of the actual phase-one axis seed, for either signed branch.

Both genuine H/O product roots have a square fixing the zero vertex and
base marker and reversing this curve. Any uniform weighted linear or
conjugating law on one complex scalar line therefore makes its normalized
triple even. The actual produced imaginary response has nonzero derivative,
so it cannot agree with that candidate observable.

The SAME one-curve scalar identification, nonzero fiber weights, and root
transport law remain explicit obligations. These calculations do not derive
that identification for every candidate, or assume complex differentiability
of quaternionic/octonionic boundary transports.
-/

noncomputable section
namespace Drk.FPL.PrimitivePhaseExtensionObstruction

open KernelTriplePhase ActualKernelTriplePhase GlobalReturnSuccessor
open RecursivePhaseWitness PhaseSectionCalculation KernelTriplePhaseVariation IntrinsicPhaseSuccessor

/-- The actual produced half-radius marker at the phase-one axis input. -/
-- Review role: SUPPORT | PrimitivePhaseExtensionObstruction.markerCurve
def markerCurve (t : ℝ) : Fin 2 → ℂ :=
  ![0, -Complex.exp ((t : ℂ) * Complex.I) / 2]

/-- Conjugation reverses its real phase parameter. -/
-- Review role: BRIDGE | PrimitivePhaseExtensionObstruction.markerCurve_conjugate
theorem markerCurve_conjugate (t : ℝ) :
    (fun i => star (markerCurve t i)) = markerCurve (-t) := by
  have he : star (Complex.exp ((t : ℂ) * Complex.I)) =
      Complex.exp (((-t : ℝ) : ℂ) * Complex.I) := by
    rw [Complex.star_def, ← Complex.exp_conj]
    congr 1
    simp
  funext i
  fin_cases i <;> simp [markerCurve, he]

/-- On the single-quaternion slice the square fixes both stationary vertices
and reverses the entire moving marker curve, in arbitrary horizontal dimension. -/
-- Review role: MAIN | PrimitivePhaseExtensionObstruction.quaternionic_root_reversal
theorem quaternionic_root_reversal {m : ℕ} (a : Fin m) :
    QuaternionicInverterSquare.inverterRoot m
      (QuaternionicInverterSquare.inverterRoot m 0) = 0 ∧
    QuaternionicInverterSquare.inverterRoot m
      (QuaternionicInverterSquare.inverterRoot m
        (QuaternionicInverterSquare.slice a (markerCurve 0))) =
      QuaternionicInverterSquare.slice a (markerCurve 0) ∧
    ∀ t : ℝ, QuaternionicInverterSquare.inverterRoot m
      (QuaternionicInverterSquare.inverterRoot m
        (QuaternionicInverterSquare.slice a (markerCurve t))) =
      QuaternionicInverterSquare.slice a (markerCurve (-t)) := by
  refine ⟨by simp, ?_, ?_⟩
  · rw [QuaternionicInverterSquare.root_square,
      QuaternionicInverterSquare.inverter_slice, markerCurve_conjugate, neg_zero]
  · intro t
    rw [QuaternionicInverterSquare.root_square,
      QuaternionicInverterSquare.inverter_slice, markerCurve_conjugate]

/-- The same square-reversal calculation holds for the actual Fano product root. -/
-- Review role: MAIN | PrimitivePhaseExtensionObstruction.octonionic_root_reversal
theorem octonionic_root_reversal :
    OctonionicInverterSquare.inverterRoot
      (OctonionicInverterSquare.inverterRoot 0) = 0 ∧
    OctonionicInverterSquare.inverterRoot
      (OctonionicInverterSquare.inverterRoot
        (OctonionicCompactPhaseAudit.slice (markerCurve 0))) =
      OctonionicCompactPhaseAudit.slice (markerCurve 0) ∧
    ∀ t : ℝ, OctonionicInverterSquare.inverterRoot
      (OctonionicInverterSquare.inverterRoot
        (OctonionicCompactPhaseAudit.slice (markerCurve t))) =
      OctonionicCompactPhaseAudit.slice (markerCurve (-t)) := by
  refine ⟨by simp, ?_, ?_⟩
  · rw [OctonionicInverterSquare.root_square,
      OctonionicCompactPhaseAudit.inverter_slice, markerCurve_conjugate, neg_zero]
  · intro t
    rw [OctonionicInverterSquare.root_square,
      OctonionicCompactPhaseAudit.inverter_slice, markerCurve_conjugate]

/-- A quaternionic candidate cannot reproduce even this one imaginary phase
curve under its root symmetry, with either uniform scalar transport category. -/
-- Review role: MAIN | PrimitivePhaseExtensionObstruction.quaternionic_excluded_of_phase_curve
theorem quaternionic_excluded_of_phase_curve {m : ℕ} (a : Fin m) (compact : Bool)
    (K : QuaternionicBoundaryObstruction.Horizontal m →
      QuaternionicBoundaryObstruction.Horizontal m → ℂ)
    (weight : QuaternionicBoundaryObstruction.Horizontal m → ℂ)
    (hweight : ∀ x, weight x ≠ 0)
    (htransport :
      (∀ x y, K (QuaternionicInverterSquare.inverterRoot m x)
        (QuaternionicInverterSquare.inverterRoot m y) = weight x * star (weight y) * K x y) ∨
      (∀ x y, K (QuaternionicInverterSquare.inverterRoot m x)
        (QuaternionicInverterSquare.inverterRoot m y) =
          weight x * star (weight y) * star (K x y)))
    (hphase : ∀ t : ℝ,
      (normalizedTriple K 0 (QuaternionicInverterSquare.slice a (markerCurve 0))
        (QuaternionicInverterSquare.slice a (markerCurve t))).im =
      (actualTriple (phaseSeed compact 1) t).im) : False := by
  obtain ⟨h0, hb, hc⟩ := quaternionic_root_reversal a
  have hs : GluedAdmitted compact Unit (phaseSeed compact 1) :=
    phaseAxisCandidate_admitted compact Unit 1 (by simp) (fun _ => (1 / 2 : ℂ))
  exact no_nonzero_identified_variation K (QuaternionicInverterSquare.inverterRoot m)
    weight hweight htransport 0 (QuaternionicInverterSquare.slice a (markerCurve 0))
    (fun t => QuaternionicInverterSquare.slice a (markerCurve t)) h0 hb hc
    (fun t => (actualTriple (phaseSeed compact 1) t).im) hphase
    (if compact then (-192 / 625 : ℝ) else -27 / 64)
    (actualTriple_imag_derivative hs) (by cases compact <;> norm_num)

/-- The octonionic root gives the same contradiction from one identified
actual phase response, without any assumption of whole-kernel restriction. -/
-- Review role: MAIN | PrimitivePhaseExtensionObstruction.octonionic_excluded_of_phase_curve
theorem octonionic_excluded_of_phase_curve (compact : Bool)
    (K : OctonionicBoundaryObstruction.Horizontal → OctonionicBoundaryObstruction.Horizontal → ℂ)
    (weight : OctonionicBoundaryObstruction.Horizontal → ℂ)
    (hweight : ∀ x, weight x ≠ 0)
    (htransport :
      (∀ x y, K (OctonionicInverterSquare.inverterRoot x)
        (OctonionicInverterSquare.inverterRoot y) = weight x * star (weight y) * K x y) ∨
      (∀ x y, K (OctonionicInverterSquare.inverterRoot x)
        (OctonionicInverterSquare.inverterRoot y) =
          weight x * star (weight y) * star (K x y)))
    (hphase : ∀ t : ℝ,
      (normalizedTriple K 0 (OctonionicCompactPhaseAudit.slice (markerCurve 0))
        (OctonionicCompactPhaseAudit.slice (markerCurve t))).im =
      (actualTriple (phaseSeed compact 1) t).im) : False := by
  obtain ⟨h0, hb, hc⟩ := octonionic_root_reversal
  have hs : GluedAdmitted compact Unit (phaseSeed compact 1) :=
    phaseAxisCandidate_admitted compact Unit 1 (by simp) (fun _ => (1 / 2 : ℂ))
  exact no_nonzero_identified_variation K OctonionicInverterSquare.inverterRoot
    weight hweight htransport 0 (OctonionicCompactPhaseAudit.slice (markerCurve 0))
    (fun t => OctonionicCompactPhaseAudit.slice (markerCurve t)) h0 hb hc
    (fun t => (actualTriple (phaseSeed compact 1) t).im) hphase
    (if compact then (-192 / 625 : ℝ) else -27 / 64)
    (actualTriple_imag_derivative hs) (by cases compact <;> norm_num)

end Drk.FPL.PrimitivePhaseExtensionObstruction
-- Review setup: SUPPORT | unnamed instances and section setup; roles: docs/lean-review-roles.md
