import Drk.Papers.NoFreeParameters.ActualKernelTriplePhase

noncomputable section
set_option backward.isDefEq.respectTransparency false
open Drk.FPL GlobalReturnSuccessor IntrinsicPhaseSuccessor KernelJetCarrier
open ActualBoundaryScalarReadout ActualKernelTriplePhase KernelTriplePhase
open PhaseSectionCalculation RecursivePhaseWitness

private theorem seed_admitted (compact : Bool) :
    GluedAdmitted compact Unit (phaseSeed compact 1) :=
  phaseAxisCandidate_admitted compact Unit 1 (by norm_num) (fun _ => (1 / 2 : ℂ))

-- The diagonal-normalized triple at t=0 is positive, not identically one.
-- These values retain the original compact/noncompact kernel normalization.
example : actualTriple (phaseSeed true 1) 0 = (64 / 125 : ℂ) ∧
    actualTriple (phaseSeed false 1) 0 = (27 / 64 : ℂ) := by
  constructor
  · rw [actualTriple_zero (seed_admitted true)]
    norm_num [baseValue]
  · rw [actualTriple_zero (seed_admitted false)]
    norm_num [baseValue]

-- The actual compact marker, not an arbitrary probe, supplies this derivative.
example : HasDerivAt (fun t => (actualTriple (phaseSeed true 1) t).im)
    (-192 / 625) 0 := actualTriple_imag_derivative (seed_admitted true)

-- The noncompact marker supplies a distinct but again nonzero derivative.
example : HasDerivAt (fun t => (actualTriple (phaseSeed false 1) t).im)
    (-27 / 64) 0 := actualTriple_imag_derivative (seed_admitted false)

-- Dividing by the two diagonal values does not alter logarithmic phase.
example (compact : Bool) :
    HasDerivAt (fun t => (Complex.log (actualTriple (phaseSeed compact 1) t)).im)
      (if compact then (-3 / 5 : ℝ) else -1) 0 :=
  actualTriple_log_phase_derivative (seed_admitted compact)

-- All three points remain regular interior points for every input phase.
example (compact : Bool) (t : ℝ) :
    (∑ i, Complex.normSq ((0 : Vec) i)) < 1 ∧
      (∑ i, Complex.normSq (halfAnchor (phaseSeed compact 1) i)) < 1 ∧
      (∑ i, Complex.normSq
        (halfAnchor (phaseCurve compact Unit (phaseSeed compact 1) t) i)) < 1 :=
  actual_vertices_interior (seed_admitted compact) t

-- The supplied nonreal triple persists at every actual renewed event; it
-- is not confined to the special coordinate seed or its first successor.
example (compact : Bool) (m : ℕ) :
    ∃ t : ℝ, (actualTriple
      (((gluedProposal compact Unit).successor^[m]) (phaseSeed compact 1)) t).im ≠ 0 :=
  recursive_nonreal_actualTriple (seed_admitted compact) m

-- The computed observable is exactly what the multiplier-cancellation
-- theorem transports. This check preserves the same maintained kernel;
-- no candidate transport law is supplied merely by defining the triple.
example {compact : Bool} {Index : Type*} {s : State compact Index}
    (hs : GluedAdmitted compact Index s) (f : Vec → Vec) (a : Vec → ℂ)
    (htransport : ∀ x y, kernel compact 3 (f x) (f y) =
      a x * star (a y) * kernel compact 3 x y)
    (ha : ∀ x, a x ≠ 0) (t : ℝ) :
    normalizedTriple (kernel compact 3) (f 0) (f (halfAnchor s))
      (f (halfAnchor (phaseCurve compact Index s t))) = actualTriple s t := by
  rw [actualTriple_eq_canonical hs]
  exact normalized_weighted_transport _ f a htransport _ _ _ (ha _) (ha _) (ha _)

#print axioms actualTriple_eq_canonical
#print axioms halfAnchor_diagonal
#print axioms actual_vertices_interior
#print axioms actualTriple_formula
#print axioms actualTriple_zero
#print axioms actualTriple_hasDerivAt
#print axioms actualTriple_imag_derivative
#print axioms actualTriple_log_phase_derivative
#print axioms exists_nonreal_actualTriple
#print axioms not_pointwise_conjugation_fixed
#print axioms recursive_nonreal_actualTriple
#print axioms axis_halfAnchor
#print axioms axis_phase_halfAnchor
#print axioms axis_seed_triple
#print axioms axis_seed_imag_derivative
