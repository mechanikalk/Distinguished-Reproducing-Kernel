import Drk.Papers.NoFreeParameters.PrimitivePhaseExtensionObstruction

noncomputable section
open Drk.FPL PrimitivePhaseExtensionObstruction KernelTriplePhase ActualKernelTriplePhase
open RecursivePhaseWitness ActualBoundaryScalarReadout IntrinsicPhaseSuccessor KernelJetCarrier

-- The moving label is exactly the marker of the actual recursive phase
-- seed, rather than an arbitrary phase curve added to the target geometry.
example (compact : Bool) (t : ℝ) :
    halfAnchor (phaseCurve compact Unit (phaseSeed compact 1) t) = markerCurve t :=
  axis_phase_halfAnchor compact t

-- Its gauge-independent scalar response has the calculated nonzero
-- derivative on either signed branch, using the literal produced markers.
example (compact : Bool) :
    HasDerivAt (fun t : ℝ =>
      (normalizedTriple (kernel compact 3) 0 (markerCurve 0) (markerCurve t)).im)
      (if compact then (-192 / 625 : ℝ) else -27 / 64) 0 := by
  simpa only [markerCurve, Complex.ofReal_zero, zero_mul, Complex.exp_zero] using
    axis_seed_imag_derivative compact

-- Conjugation reverses the literal phase curve and fixes its base value.
example : (fun i => star (markerCurve 0 i)) = markerCurve 0 ∧
    ∀ t : ℝ, (fun i => star (markerCurve t i)) = markerCurve (-t) := by
  exact ⟨by simpa only [neg_zero] using markerCurve_conjugate 0,
    markerCurve_conjugate⟩

-- A scalar kernel can support both transport categories: the obstruction
-- specifically uses the independently identified nonzero actual response.
example :
    (∀ x y : QuaternionicBoundaryObstruction.Horizontal 1,
      (fun _ _ => (1 : ℂ)) (QuaternionicInverterSquare.inverterRoot 1 x)
        (QuaternionicInverterSquare.inverterRoot 1 y) =
        (1 : ℂ) * star 1 * (fun _ _ => (1 : ℂ)) x y) ∧
    (∀ x y : QuaternionicBoundaryObstruction.Horizontal 1,
      (fun _ _ => (1 : ℂ)) (QuaternionicInverterSquare.inverterRoot 1 x)
        (QuaternionicInverterSquare.inverterRoot 1 y) =
        (1 : ℂ) * star 1 * star ((fun _ _ => (1 : ℂ)) x y)) := by simp

-- That constant kernel cannot also agree with the actual response, even
-- in the smallest nonzero quaternionic horizontal dimension.
example (compact : Bool)
    (hphase : ∀ t : ℝ,
      (normalizedTriple (fun _ _ : QuaternionicBoundaryObstruction.Horizontal 1 => (1 : ℂ))
        0 (QuaternionicInverterSquare.slice 0 (markerCurve 0))
        (QuaternionicInverterSquare.slice 0 (markerCurve t))).im =
      (actualTriple (phaseSeed compact 1) t).im) : False := by
  apply quaternionic_excluded_of_phase_curve (0 : Fin 1) compact (fun _ _ => 1)
    (fun _ => 1) (fun _ => one_ne_zero) (Or.inl ?_) hphase
  intro x y
  simp

-- Only the imaginary normalized triple must be identified. No equality of
-- all kernel pairs, full source/candidate section operators, or spatial
-- derivative decoder continuity is assumed by this octonionic endpoint.
example (compact : Bool)
    (K : OctonionicBoundaryObstruction.Horizontal → OctonionicBoundaryObstruction.Horizontal → ℂ)
    (weight : OctonionicBoundaryObstruction.Horizontal → ℂ)
    (hweight : ∀ x, weight x ≠ 0)
    (hroot : ∀ x y, K (OctonionicInverterSquare.inverterRoot x)
      (OctonionicInverterSquare.inverterRoot y) = weight x * star (weight y) * star (K x y))
    (hphase : ∀ t : ℝ,
      (normalizedTriple K 0 (OctonionicCompactPhaseAudit.slice (markerCurve 0))
        (OctonionicCompactPhaseAudit.slice (markerCurve t))).im =
      (normalizedTriple (kernel compact 3) 0 (markerCurve 0) (markerCurve t)).im) : False := by
  apply octonionic_excluded_of_phase_curve compact K weight hweight (Or.inr hroot)
  intro t
  rw [hphase, axis_seed_triple]
  simp [markerCurve]

#print axioms markerCurve_conjugate
#print axioms quaternionic_root_reversal
#print axioms octonionic_root_reversal
#print axioms quaternionic_excluded_of_phase_curve
#print axioms octonionic_excluded_of_phase_curve
