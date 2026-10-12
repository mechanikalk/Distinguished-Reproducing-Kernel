-- Review setup: SUPPORT | unnamed instances and section setup; roles: docs/lean-review-roles.md
import Drk.Papers.NoFreeParameters.QuaternionicHardyMixedJet

/-! Tests keep full quaternion-valued derivatives and the literal endpoint
kernel. They do not assert a positive RKHS or identify a generic candidate. -/

noncomputable section
open Drk.FPL Quaternion
open QuaternionicHardyEndpoint (kernel)
open QuaternionicHardyMixedJet

-- Two noncommuting imaginary directions give the third imaginary unit.
example : HasDerivAt
    (fun s : ℝ => deriv (fun t : ℝ =>
      kernel (s • (⟨0, 1, 0, 0⟩ : ℍ)) (t • (⟨0, 0, 1, 0⟩ : ℍ))) 0)
    (⟨0, 0, 0, 1⟩ : ℍ) 0 := by
  convert mixed_jet (⟨0, 1, 0, 0⟩ : ℍ) (⟨0, 0, 1, 0⟩ : ℍ) using 1
  ext <;> norm_num [mixedForm]

-- The arbitrary-direction result agrees with the same finite-axis response.
example (q : ℍ) (a : Fin 4) :
    deriv (fun t : ℝ => kernel q (t • QuaternionicHardyEndpoint.axis a)) 0 =
      QuaternionicHardyEndpoint.firstSection a q := by
  rw [first_directional_deriv, mixed_axis]

-- The diagonal derivative is an actual scalar quaternion with coefficient3.
example (u : ℍ) :
    deriv (fun s : ℝ => deriv (fun t : ℝ => kernel (s • u) (t • u)) 0) 0 =
      ((3 * normSq u : ℝ) : ℍ) := by
  rw [mixed_deriv, mixed_diagonal]

-- The real metric coefficient3 is distinct from the imaginary coefficient.
example (u v : ℍ) : (mixedForm u v).re = 3 * (star v * u).re := by
  simp [mixedForm]
  ring

example : mixedForm (1 : ℍ) ⟨0, 0, 1, 0⟩ = (⟨0, 0, -1, 0⟩ : ℍ) ∧
    mixedForm (⟨0, 0, 1, 0⟩ : ℍ) 1 = (⟨0, 0, 1, 0⟩ : ℍ) := by
  constructor <;> ext <;> norm_num [mixedForm]

-- A zero direction has zero response; no nonvanishing premise is hidden.
example (v : ℍ) :
    deriv (fun s : ℝ => deriv (fun t : ℝ => kernel (s • (0 : ℍ)) (t • v)) 0) 0 = 0 := by
  rw [mixed_deriv]
  simp [mixedForm]

-- Cubic diagonal does not mean three copies of the quaternionic pairing.
example : mixedForm (⟨0, 1, 0, 0⟩ : ℍ) (⟨0, 0, 1, 0⟩ : ℍ) ≠
    (3 : ℝ) • (star (⟨0, 1, 0, 0⟩ : ℍ) * (⟨0, 0, 1, 0⟩ : ℍ)) := by
  intro h
  have := congrArg (fun q : ℍ => q.imK) h
  norm_num [mixedForm] at this

#print axioms Drk.FPL.QuaternionicHardyMixedJet.directional_formula
#print axioms Drk.FPL.QuaternionicHardyMixedJet.first_directional_derivative
#print axioms Drk.FPL.QuaternionicHardyMixedJet.first_directional_deriv
#print axioms Drk.FPL.QuaternionicHardyMixedJet.mixed_axis
#print axioms Drk.FPL.QuaternionicHardyMixedJet.mixed_jet
#print axioms Drk.FPL.QuaternionicHardyMixedJet.mixed_deriv
#print axioms Drk.FPL.QuaternionicHardyMixedJet.mixed_diagonal
#print axioms Drk.FPL.QuaternionicHardyMixedJet.mixed_hermitian
#print axioms Drk.FPL.QuaternionicHardyMixedJet.mixed_symmetric
#print axioms Drk.FPL.QuaternionicHardyMixedJet.mixed_antisymmetric
