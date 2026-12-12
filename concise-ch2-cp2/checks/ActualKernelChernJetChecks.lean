import Drk.Papers.NoFreeParameters.ActualKernelChernJet

noncomputable section
set_option backward.isDefEq.respectTransparency false
open Drk.FPL GlobalReturnSuccessor IntrinsicPhaseSuccessor KernelJetCarrier
open ActualBoundaryScalarReadout ActualKernelTriplePhase ActualKernelChernJet
open PhaseSectionCalculation RecursivePhaseWitness

private theorem seed_admitted (compact : Bool) :
    GluedAdmitted compact Unit (phaseSeed compact 1) :=
  phaseAxisCandidate_admitted compact Unit 1 (by norm_num) (fun _ => (1 / 2 : ℂ))

-- This is a genuinely two-coordinate unit vector with a nonreal component;
-- the angular calculation is not confined to an axis-aligned marker.
example (compact : Bool) :
    unitaryConnection compact ((1 / 2 : ℂ) • ![(3 / 5 : ℂ), 4 * Complex.I / 5])
        (Complex.I • ((1 / 2 : ℂ) • ![(3 / 5 : ℂ), 4 * Complex.I / 5])) =
      ((-3 / (4 + (if compact then 1 else -1)) : ℝ) : ℂ) * Complex.I := by
  apply half_unit_angular_connection
  norm_num [Fin.sum_univ_two, Complex.normSq_apply]

-- The same formula gives zero on radial velocities; angular nonvanishing
-- does not identify the radial and phase directions.
example (compact : Bool) (z : Vec) : unitaryConnection compact z z = 0 := by
  simp [unitaryConnection]

-- The local coefficient at the chart origin vanishes in every direction.
example (compact : Bool) (v : Vec) : unitaryConnection compact 0 v = 0 := by
  simp [unitaryConnection, overlap]

-- Both literal actual branch values retain the half-radius and kernel degree.
example :
    (unitaryConnection true (halfAnchor (phaseSeed true 1))
      (Complex.I • halfAnchor (phaseSeed true 1))).im = -3 / 5 ∧
    (unitaryConnection false (halfAnchor (phaseSeed false 1))
      (Complex.I • halfAnchor (phaseSeed false 1))).im = -1 :=
  ⟨actual_angular_connection (seed_admitted true),
    actual_angular_connection (seed_admitted false)⟩

-- The same produced normalized triple supplies the derivative. There is no
-- derivative interchange with an arbitrary presentation sequence.
example (compact : Bool) :
    HasDerivAt (fun t => (Complex.log (actualTriple (phaseSeed compact 1) t)).im)
      (unitaryConnection compact (halfAnchor (phaseSeed compact 1))
        (Complex.I • halfAnchor (phaseSeed compact 1))).im 0 :=
  actualTriple_connection_derivative (seed_admitted compact)

-- The connection coefficient is imaginary for all vectors, independently
-- of whether the signed denominator is positive or nonzero.
example (compact : Bool) (z v : Vec) : (unitaryConnection compact z v).re = 0 := by
  rw [unitaryConnection_formula]
  simp

#print axioms unitaryConnection_formula
#print axioms half_unit_diagonalBase
#print axioms half_unit_angular_connection
#print axioms actual_angular_connection
#print axioms actualTriple_connection_derivative
#print axioms actual_angular_connection_nonzero
