import Concise.IncidenceValidityBase
import Concise.IncidenceReciprocalCoordinates

/-! Reciprocal and division validity, above the finite-number interpretation.
Generic and four-operation declarations are re-exported from IncidenceValidityBase. -/
namespace Concise.IncidenceValidity
open Matrix ProjectiveArithmetic ProjectiveArithmetic.Construction

/-- Reciprocal incidence stays valid at zero, where its output is affine infinity. -/
theorem reciprocal_of_formula (x y : ℂ)
    (h : CubicCheckerCore.Holds IncidenceReciprocalCore.reciprocalFormula) :
    Valid (coordinates x y) ProjectiveReciprocal.reciprocalConstruction := by
  apply valid_of_nonzero
  rw [IncidenceReciprocalCoordinates.reciprocal_of_formula x y h]
  intro hz
  exact one_ne_zero (congrFun hz 1)

/-- Raw projective division excludes precisely the simultaneous zero inputs.
This is a validity condition, not a claim that the output is finite. -/
theorem division_valid_iff_of_formula (x y : ℂ)
    (h : CubicCheckerCore.Holds IncidenceReciprocalCore.divisionFormula) :
    Valid (coordinates x y) ProjectiveReciprocal.divisionConstruction ↔ x ≠ 0 ∨ y ≠ 0 := by
  classical
  rw [valid_iff_nonzero, IncidenceReciprocalCoordinates.division_of_formula x y h]
  constructor
  · intro hn
    by_cases hx : x = 0
    · refine Or.inr (fun hy => hn ?_)
      ext i
      fin_cases i <;> simp [hx, hy]
    · exact Or.inl hx
  · intro hxy hz
    cases hxy with
    | inl hx => exact hx (congrFun hz 1)
    | inr hy => exact hy (congrFun hz 0)

/-- The existing finite-division consumer keeps its nonzero denominator premise. -/
theorem division_of_formula (x y : ℂ) (hy : y ≠ 0)
    (h : CubicCheckerCore.Holds IncidenceReciprocalCore.divisionFormula) :
    Valid (coordinates x y) ProjectiveReciprocal.divisionConstruction := by
  apply valid_of_nonzero
  rw [IncidenceReciprocalCoordinates.division_of_formula x y h]
  intro hz
  exact hy (congrFun hz 0)

theorem reciprocal_of_accepted (x y : ℂ) (proof : CubicCheckerCore.Proof)
    (h : CubicCheckerCore.check proof IncidenceReciprocalCore.reciprocalFormula = true) :
    Valid (coordinates x y) ProjectiveReciprocal.reciprocalConstruction :=
  reciprocal_of_formula x y (CubicCheckerCore.check_sound _ _ h)

theorem division_of_accepted (x y : ℂ) (hy : y ≠ 0) (proof : CubicCheckerCore.Proof)
    (h : CubicCheckerCore.check proof IncidenceReciprocalCore.divisionFormula = true) :
    Valid (coordinates x y) ProjectiveReciprocal.divisionConstruction :=
  division_of_formula x y hy (CubicCheckerCore.check_sound _ _ h)

end Concise.IncidenceValidity
