import Drk.Papers.NoFreeParameters.CompactCubicQuaternionicObstruction

noncomputable section
open Drk.FPL CompactCubicSections CompactCubicTransport
open CompactCubicSemilinearTransport CompactCubicQuaternionicObstruction
open QuaternionicPhaseCharacter

-- The selected eigendirection is the actual degree-three monomial z1^3.
example (z : Vec) : synthesis cubicAxis z = (z 1) ^ 3 := by
  norm_num [synthesis_apply, cubicAxis, Pi.single_apply, monomial,
    firstDegree, secondDegree, Fin.sum_univ_succ, Fin.ext_iff]

-- The witness is nonzero in the full ten-coordinate section carrier.
example : cubicAxis ≠ 0 := by
  intro h
  have h9 := congrFun h 9
  norm_num [cubicAxis] at h9

-- Its quarter phase is the same calculated coefficientQuarter action.
example : coefficientQuarter cubicAxis = Complex.I • cubicAxis := cubicAxis_quarter

-- All ten coefficients, including lower-degree monomials, enter the proof
-- that the +i eigenspace is a single complex line.
example (c : Fin 10 → ℂ) (h : coefficientQuarter c = Complex.I • c) :
    c = c 9 • cubicAxis := positive_i_eigenline c h

-- The known real-linear involution DOES invert the actual quarter input.
example (f : sectionSpace) :
    conjugation (quarterInput f) = quarterInput.symm (conjugation f) := by
  simpa only [conjugation_involutive] using conjugation_inverts_quarter (conjugation f)

-- But that same involution cannot obey the quaternionic square requirement.
example : ¬ ∀ f : sectionSpace,
    conjugation (conjugation f) = quarterInput (quarterInput f) := by
  intro hsq
  apply no_antilinear_quaternion conjugation.toLinearMap conjugation_complex_smul _ hsq
  intro f
  simpa only [conjugation_involutive] using conjugation_inverts_quarter (conjugation f)

-- The quaternion group itself supplies the two relations; they are not
-- independently assigned to an unrelated proposed operator.
example (ρ : PhaseGroup →* (sectionSpace ≃ₗ[ℝ] sectionSpace))
    (hi : ∀ f, ρ iPhase f = quarterInput f)
    (hj : ∀ a : ℂ, ∀ f, ρ jPhase (a • f) = star a • ρ jPhase f) : False :=
  no_semilinear_phase_representation ρ hi (Or.inr hj)

#print axioms cubicAxis_quarter
#print axioms positive_i_eigenline
#print axioms no_antilinear_coefficient_quaternion
#print axioms no_antilinear_quaternion
#print axioms no_semilinear_quaternion
#print axioms no_semilinear_phase_representation
