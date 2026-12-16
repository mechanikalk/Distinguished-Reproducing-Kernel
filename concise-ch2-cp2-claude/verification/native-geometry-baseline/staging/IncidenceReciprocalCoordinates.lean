import Concise.IncidenceReciprocalCoreDraft
import Concise.IncidenceCoordinates
import Concise.ProjectiveReciprocal

/-!
The exact existing reciprocal/division incidence trees acquire their homogeneous
coordinate identities from finite coefficient truth. No old reciprocal/division
coordinate, normalization, finiteness or readout theorem supplies the identities.
The raw polynomial equalities hold even at degenerate inputs; validity and finite
projective output are distinct conditions. Reciprocal has valid incidence at
zero but outputs affine infinity. Finite reciprocal requires x≠0; finite division
requires y≠0, which also supplies the existing independently proved node validity.

The core semantic interface asserts balanced positive/negative sums only. The
complex subtraction and field inverse/division used in this comparison remain
part of the existing field model, with explicit nonzero domains. No inverse or
subtraction operation is asserted in an arbitrary semiring. Full projective
extension and calibrated frame assumptions are unchanged.
-/
noncomputable section
namespace Concise.IncidenceReciprocalCoordinatesDraft

open Matrix IncidenceCertificateCore IncidenceCoordinates

theorem reciprocal_exact_syntax :
    geometryConstruction IncidenceReciprocalCoreDraft.reciprocalConstruction =
      ProjectiveReciprocal.reciprocalConstruction := rfl

theorem division_exact_syntax :
    geometryConstruction IncidenceReciprocalCoreDraft.divisionConstruction =
      ProjectiveReciprocal.divisionConstruction := rfl

/-- Supplied coefficient truth, rather than a precomputed coordinate identity,
is the semantic premise. This is the raw homogeneous output for every x,y. -/
theorem reciprocal_of_formula (x y : ℂ)
    (h : CubicCheckerCore.Holds IncidenceReciprocalCoreDraft.reciprocalFormula) :
    ProjectiveArithmetic.Construction.eval (ProjectiveArithmetic.coordinates x y)
      ProjectiveReciprocal.reciprocalConstruction = ![x, 1, 0] := by
  have ht := IncidenceReciprocalCoreDraft.reciprocal_of_formula
    KernelFromCore.complexInterpretation x y h
  have hv := vector_of_balanced x y IncidenceReciprocalCoreDraft.reciprocalOutput
    IncidenceReciprocalCoreDraft.reciprocalTarget ht
  change vectorValue x y
    (eval symbolicFrame IncidenceReciprocalCoreDraft.reciprocalConstruction) = _ at hv
  rw [construction_meaning, reciprocal_exact_syntax] at hv
  exact hv.trans (by simp [vectorValue, IncidenceReciprocalCoreDraft.reciprocalTarget,
    value_x, value_one, value_zero])

theorem division_of_formula (x y : ℂ)
    (h : CubicCheckerCore.Holds IncidenceReciprocalCoreDraft.divisionFormula) :
    ProjectiveArithmetic.Construction.eval (ProjectiveArithmetic.coordinates x y)
      ProjectiveReciprocal.divisionConstruction = ![y, x, 0] := by
  have ht := IncidenceReciprocalCoreDraft.division_of_formula
    KernelFromCore.complexInterpretation x y h
  have hv := vector_of_balanced x y IncidenceReciprocalCoreDraft.divisionOutput
    IncidenceReciprocalCoreDraft.divisionTarget ht
  change vectorValue x y
    (eval symbolicFrame IncidenceReciprocalCoreDraft.divisionConstruction) = _ at hv
  rw [construction_meaning, division_exact_syntax] at hv
  exact hv.trans (by simp [vectorValue, IncidenceReciprocalCoreDraft.divisionTarget,
    value_y, value_x, value_zero])

theorem reciprocal_of_accepted (x y : ℂ) (certificate : CubicCheckerCore.Proof)
    (h : CubicCheckerCore.check certificate IncidenceReciprocalCoreDraft.reciprocalFormula = true) :
    ProjectiveArithmetic.Construction.eval (ProjectiveArithmetic.coordinates x y)
      ProjectiveReciprocal.reciprocalConstruction = ![x, 1, 0] :=
  reciprocal_of_formula x y (CubicCheckerCore.check_sound certificate _ h)

theorem division_of_accepted (x y : ℂ) (certificate : CubicCheckerCore.Proof)
    (h : CubicCheckerCore.check certificate IncidenceReciprocalCoreDraft.divisionFormula = true) :
    ProjectiveArithmetic.Construction.eval (ProjectiveArithmetic.coordinates x y)
      ProjectiveReciprocal.divisionConstruction = ![y, x, 0] :=
  division_of_formula x y (CubicCheckerCore.check_sound certificate _ h)

theorem reciprocal_finite_iff_of_formula (x y : ℂ)
    (h : CubicCheckerCore.Holds IncidenceReciprocalCoreDraft.reciprocalFormula) :
    (ProjectiveArithmetic.Construction.eval (ProjectiveArithmetic.coordinates x y)
        ProjectiveReciprocal.reciprocalConstruction 0 ≠ 0 ∧
      ProjectiveArithmetic.Construction.eval (ProjectiveArithmetic.coordinates x y)
        ProjectiveReciprocal.reciprocalConstruction 2 = 0) ↔ x ≠ 0 := by
  rw [reciprocal_of_formula x y h]
  simp

theorem division_finite_iff_of_formula (x y : ℂ)
    (h : CubicCheckerCore.Holds IncidenceReciprocalCoreDraft.divisionFormula) :
    (ProjectiveArithmetic.Construction.eval (ProjectiveArithmetic.coordinates x y)
        ProjectiveReciprocal.divisionConstruction 0 ≠ 0 ∧
      ProjectiveArithmetic.Construction.eval (ProjectiveArithmetic.coordinates x y)
        ProjectiveReciprocal.divisionConstruction 2 = 0) ↔ y ≠ 0 := by
  rw [division_of_formula x y h]
  simp

/-- Zero reciprocal is an actual nonzero point at affine infinity. -/
theorem reciprocal_zero_infinity_of_formula (y : ℂ)
    (h : CubicCheckerCore.Holds IncidenceReciprocalCoreDraft.reciprocalFormula) :
    ProjectiveArithmetic.Construction.eval (ProjectiveArithmetic.coordinates 0 y)
      ProjectiveReciprocal.reciprocalConstruction =
        ProjectiveArithmetic.Construction.eval (ProjectiveArithmetic.coordinates 0 y)
          ProjectiveArithmetic.X := by
  rw [reciprocal_of_formula 0 y h]
  rfl

/-- The raw polynomial value at 0/0 is zero; it is not a projective point. -/
theorem division_origin_zero_of_formula
    (h : CubicCheckerCore.Holds IncidenceReciprocalCoreDraft.divisionFormula) :
    ProjectiveArithmetic.Construction.eval (ProjectiveArithmetic.coordinates 0 0)
      ProjectiveReciprocal.divisionConstruction = 0 := by
  rw [division_of_formula 0 0 h]
  ext i
  fin_cases i <;> rfl

/-- Scalar inverse enters only in this field-model normalization comparison. -/
theorem reciprocal_normalized_of_formula (x y : ℂ) (hx : x ≠ 0)
    (h : CubicCheckerCore.Holds IncidenceReciprocalCoreDraft.reciprocalFormula) :
    ProjectiveArithmetic.Equivalent (ProjectiveArithmetic.numberPoint x⁻¹)
      (ProjectiveArithmetic.Construction.eval (ProjectiveArithmetic.coordinates x y)
        ProjectiveReciprocal.reciprocalConstruction) := by
  rw [reciprocal_of_formula x y h]
  refine ⟨x, hx, ?_⟩
  ext i
  fin_cases i <;> simp [ProjectiveArithmetic.numberPoint, Pi.smul_apply, smul_eq_mul, hx]

theorem division_normalized_of_formula (x y : ℂ) (hy : y ≠ 0)
    (h : CubicCheckerCore.Holds IncidenceReciprocalCoreDraft.divisionFormula) :
    ProjectiveArithmetic.Equivalent (ProjectiveArithmetic.numberPoint (x / y))
      (ProjectiveArithmetic.Construction.eval (ProjectiveArithmetic.coordinates x y)
        ProjectiveReciprocal.divisionConstruction) := by
  rw [division_of_formula x y h]
  refine ⟨y, hy, ?_⟩
  ext i
  fin_cases i <;>
    simp [ProjectiveArithmetic.numberPoint, Pi.smul_apply, smul_eq_mul, mul_div_cancel₀, hy]

/-- Generic projective covariance includes every finite nonzero scaling of
both input representatives, retaining the explicit reciprocal readout domain. -/
theorem reciprocal_representatives_of_formula (p q : ProjectiveArithmetic.Number)
    (hp : ProjectiveArithmetic.readout p ≠ 0)
    (h : CubicCheckerCore.Holds IncidenceReciprocalCoreDraft.reciprocalFormula) :
    ProjectiveArithmetic.Equivalent
      (ProjectiveArithmetic.numberPoint (ProjectiveArithmetic.readout p)⁻¹)
      (ProjectiveArithmetic.Construction.eval (ProjectiveArithmetic.frame p.val q.val)
        ProjectiveReciprocal.reciprocalConstruction) :=
  ProjectiveArithmetic.equivalent_trans
    (reciprocal_normalized_of_formula (ProjectiveArithmetic.readout p)
      (ProjectiveArithmetic.readout q) hp h)
    (ProjectiveArithmetic.Construction.eval_equivalent
      (ProjectiveArithmetic.frame_equivalent (ProjectiveArithmetic.number_equivalent p)
        (ProjectiveArithmetic.number_equivalent q)) _)

theorem division_representatives_of_formula (p q : ProjectiveArithmetic.Number)
    (hq : ProjectiveArithmetic.readout q ≠ 0)
    (h : CubicCheckerCore.Holds IncidenceReciprocalCoreDraft.divisionFormula) :
    ProjectiveArithmetic.Equivalent
      (ProjectiveArithmetic.numberPoint (ProjectiveArithmetic.readout p / ProjectiveArithmetic.readout q))
      (ProjectiveArithmetic.Construction.eval (ProjectiveArithmetic.frame p.val q.val)
        ProjectiveReciprocal.divisionConstruction) :=
  ProjectiveArithmetic.equivalent_trans
    (division_normalized_of_formula (ProjectiveArithmetic.readout p)
      (ProjectiveArithmetic.readout q) hq h)
    (ProjectiveArithmetic.Construction.eval_equivalent
      (ProjectiveArithmetic.frame_equivalent (ProjectiveArithmetic.number_equivalent p)
        (ProjectiveArithmetic.number_equivalent q)) _)

/-- Independent actual geometry proves every node nondegenerate, including x=0. -/
theorem reciprocal_certified (x y : ℂ) :
    ProjectiveArithmetic.Construction.Valid (ProjectiveArithmetic.coordinates x y)
        ProjectiveReciprocal.reciprocalConstruction ∧
      ProjectiveArithmetic.Construction.eval (ProjectiveArithmetic.coordinates x y)
        ProjectiveReciprocal.reciprocalConstruction = ![x, 1, 0] :=
  ⟨ProjectiveReciprocal.reciprocal_valid x y,
    reciprocal_of_accepted x y IncidenceReciprocalCoreDraft.reciprocalCertificate
      IncidenceReciprocalCoreDraft.reciprocal_accepted⟩

/-- Finite division uses the exact nonzero denominator domain. -/
theorem division_certified (x y : ℂ) (hy : y ≠ 0) :
    ProjectiveArithmetic.Construction.Valid (ProjectiveArithmetic.coordinates x y)
        ProjectiveReciprocal.divisionConstruction ∧
      ProjectiveArithmetic.Construction.eval (ProjectiveArithmetic.coordinates x y)
        ProjectiveReciprocal.divisionConstruction = ![y, x, 0] :=
  ⟨ProjectiveReciprocal.division_valid x y hy,
    division_of_accepted x y IncidenceReciprocalCoreDraft.divisionCertificate
      IncidenceReciprocalCoreDraft.division_accepted⟩

end Concise.IncidenceReciprocalCoordinatesDraft
