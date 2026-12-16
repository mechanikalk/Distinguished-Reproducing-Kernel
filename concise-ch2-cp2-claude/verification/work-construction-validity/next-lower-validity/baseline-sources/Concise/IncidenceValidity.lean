import Concise.IncidenceNegSubCoordinates
import Concise.IncidenceReciprocalCoordinates

/-!
Whole-tree validity follows from a nonzero output because the cross product
annihilates a zero child. The existing checked output-coefficient formulas
therefore supply validity of the literal arithmetic recipes, without another
certificate format or separate coordinate-expansion validity proof.

This is a geometric interpretation in the existing complex model. Membership
of the coefficient formulas is not direct internal membership of an encoded
geometric Valid proposition, and the scalar foundations remain.
-/
namespace Concise.IncidenceValidity
open Matrix ProjectiveArithmetic ProjectiveArithmetic.Construction

private theorem cross_nonzero_inputs {p q : H} (h : crossProduct p q ≠ 0) :
    p ≠ 0 ∧ q ≠ 0 := by
  constructor
  · intro hp
    apply h
    rw [hp, map_zero]
    rfl
  · intro hq
    apply h
    rw [hq, map_zero]

/-- Zero absorption propagates nonzeroness to every child and atom leaf. -/
theorem valid_of_nonzero {ρ : Atom → H} {k : Kind} (e : Construction k)
    (h : eval ρ e ≠ 0) : Valid ρ e := by
  induction e with
  | atom a => exact h
  | join p q hp hq =>
    have children := cross_nonzero_inputs h
    exact ⟨hp children.1, hq children.2, h⟩
  | meet p q hp hq =>
    have children := cross_nonzero_inputs h
    exact ⟨hp children.1, hq children.2, h⟩

theorem valid_iff_nonzero {ρ : Atom → H} {k : Kind} (e : Construction k) :
    Valid ρ e ↔ eval ρ e ≠ 0 :=
  ⟨fun h => valid_nonzero h, valid_of_nonzero e⟩

theorem addition_of_formula (x y : ℂ)
    (h : CubicCheckerCore.Holds IncidenceCertificateCore.additionFormula) :
    Valid (coordinates x y) addConstruction := by
  apply valid_of_nonzero
  rw [IncidenceCoordinates.addition_of_formula x y h]
  exact numberPoint_ne_zero _

theorem multiplication_of_formula (x y : ℂ)
    (h : CubicCheckerCore.Holds IncidenceCertificateCore.multiplicationFormula) :
    Valid (coordinates x y) mulConstruction := by
  apply valid_of_nonzero
  rw [IncidenceCoordinates.multiplication_of_formula x y h]
  exact numberPoint_ne_zero _

theorem negation_of_formula (x y : ℂ)
    (h : CubicCheckerCore.Holds IncidenceNegSubCore.negationFormula) :
    Valid (coordinates x y) negConstruction := by
  apply valid_of_nonzero
  rw [IncidenceNegSubCoordinates.negation_of_formula x y h]
  exact numberPoint_ne_zero _

theorem subtraction_of_formula (x y : ℂ)
    (h : CubicCheckerCore.Holds IncidenceNegSubCore.subtractionFormula) :
    Valid (coordinates x y) subConstruction := by
  apply valid_of_nonzero
  rw [IncidenceNegSubCoordinates.subtraction_of_formula x y h]
  exact numberPoint_ne_zero _

theorem addition_of_accepted (x y : ℂ) (proof : CubicCheckerCore.Proof)
    (h : CubicCheckerCore.check proof IncidenceCertificateCore.additionFormula = true) :
    Valid (coordinates x y) addConstruction :=
  addition_of_formula x y (CubicCheckerCore.check_sound _ _ h)

theorem multiplication_of_accepted (x y : ℂ) (proof : CubicCheckerCore.Proof)
    (h : CubicCheckerCore.check proof IncidenceCertificateCore.multiplicationFormula = true) :
    Valid (coordinates x y) mulConstruction :=
  multiplication_of_formula x y (CubicCheckerCore.check_sound _ _ h)

theorem negation_of_accepted (x y : ℂ) (proof : CubicCheckerCore.Proof)
    (h : CubicCheckerCore.check proof IncidenceNegSubCore.negationFormula = true) :
    Valid (coordinates x y) negConstruction :=
  negation_of_formula x y (CubicCheckerCore.check_sound _ _ h)

theorem subtraction_of_accepted (x y : ℂ) (proof : CubicCheckerCore.Proof)
    (h : CubicCheckerCore.check proof IncidenceNegSubCore.subtractionFormula = true) :
    Valid (coordinates x y) subConstruction :=
  subtraction_of_formula x y (CubicCheckerCore.check_sound _ _ h)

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
