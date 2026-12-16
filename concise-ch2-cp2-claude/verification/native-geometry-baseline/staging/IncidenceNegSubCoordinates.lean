import Concise.IncidenceNegSubCoreDraft
import Concise.IncidenceCoordinates

/-!
The actual existing negation/subtraction join/meet syntax is interpreted through
the generic signed-polynomial semantics. Coefficient truth is an explicit input
at the generic boundary; the concrete endpoints supply it by checked finite
certificates. Complex subtraction and the calibrated geometric frame remain
external interpretations. Nondegeneracy is proved separately for every node.
-/
noncomputable section
namespace Concise.IncidenceNegSubCoordinatesDraft

open IncidenceCertificateCore IncidenceCoordinates

theorem negation_exact_syntax : geometryConstruction negConstruction =
    ProjectiveArithmetic.negConstruction := rfl

theorem subtraction_exact_syntax : geometryConstruction subConstruction =
    ProjectiveArithmetic.subConstruction := rfl

theorem negation_of_formula (x y : ℂ)
    (h : CubicCheckerCore.Holds IncidenceNegSubCoreDraft.negationFormula) :
    ProjectiveArithmetic.Construction.eval (ProjectiveArithmetic.coordinates x y)
      ProjectiveArithmetic.negConstruction = ProjectiveArithmetic.numberPoint (-x) := by
  have ht := IncidenceNegSubCoreDraft.negation_of_formula
    KernelFromCore.complexInterpretation x y h
  have hv := vector_of_balanced x y IncidenceNegSubCoreDraft.negationOutput
    IncidenceNegSubCoreDraft.negationTarget ht
  change vectorValue x y (eval symbolicFrame negConstruction) = _ at hv
  rw [construction_meaning, negation_exact_syntax] at hv
  exact hv.trans (by simp [vectorValue, IncidenceNegSubCoreDraft.negationTarget,
    ProjectiveArithmetic.numberPoint, value_one, value_sub, value_zero, value_x])

theorem subtraction_of_formula (x y : ℂ)
    (h : CubicCheckerCore.Holds IncidenceNegSubCoreDraft.subtractionFormula) :
    ProjectiveArithmetic.Construction.eval (ProjectiveArithmetic.coordinates x y)
      ProjectiveArithmetic.subConstruction = ProjectiveArithmetic.numberPoint (x - y) := by
  have ht := IncidenceNegSubCoreDraft.subtraction_of_formula
    KernelFromCore.complexInterpretation x y h
  have hv := vector_of_balanced x y IncidenceNegSubCoreDraft.subtractionOutput
    IncidenceNegSubCoreDraft.subtractionTarget ht
  change vectorValue x y (eval symbolicFrame subConstruction) = _ at hv
  rw [construction_meaning, subtraction_exact_syntax] at hv
  exact hv.trans (by simp [vectorValue, IncidenceNegSubCoreDraft.subtractionTarget,
    ProjectiveArithmetic.numberPoint, value_one, value_sub, value_zero, value_x, value_y])

theorem negation_of_accepted (x y : ℂ) (certificate : CubicCheckerCore.Proof)
    (h : CubicCheckerCore.check certificate IncidenceNegSubCoreDraft.negationFormula = true) :
    ProjectiveArithmetic.Construction.eval (ProjectiveArithmetic.coordinates x y)
      ProjectiveArithmetic.negConstruction = ProjectiveArithmetic.numberPoint (-x) :=
  negation_of_formula x y
    (CubicCheckerCore.check_sound certificate IncidenceNegSubCoreDraft.negationFormula h)

theorem subtraction_of_accepted (x y : ℂ) (certificate : CubicCheckerCore.Proof)
    (h : CubicCheckerCore.check certificate IncidenceNegSubCoreDraft.subtractionFormula = true) :
    ProjectiveArithmetic.Construction.eval (ProjectiveArithmetic.coordinates x y)
      ProjectiveArithmetic.subConstruction = ProjectiveArithmetic.numberPoint (x - y) :=
  subtraction_of_formula x y
    (CubicCheckerCore.check_sound certificate IncidenceNegSubCoreDraft.subtractionFormula h)

theorem negation_certified (x y : ℂ) :
    ProjectiveArithmetic.Construction.Valid (ProjectiveArithmetic.coordinates x y)
      ProjectiveArithmetic.negConstruction ∧
    ProjectiveArithmetic.Construction.eval (ProjectiveArithmetic.coordinates x y)
      ProjectiveArithmetic.negConstruction = ProjectiveArithmetic.numberPoint (-x) :=
  ⟨ProjectiveArithmetic.neg_valid x y,
    negation_of_accepted x y IncidenceNegSubCoreDraft.negationCertificate
      IncidenceNegSubCoreDraft.negation_accepted⟩

theorem subtraction_certified (x y : ℂ) :
    ProjectiveArithmetic.Construction.Valid (ProjectiveArithmetic.coordinates x y)
      ProjectiveArithmetic.subConstruction ∧
    ProjectiveArithmetic.Construction.eval (ProjectiveArithmetic.coordinates x y)
      ProjectiveArithmetic.subConstruction = ProjectiveArithmetic.numberPoint (x - y) :=
  ⟨ProjectiveArithmetic.sub_valid x y,
    subtraction_of_accepted x y IncidenceNegSubCoreDraft.subtractionCertificate
      IncidenceNegSubCoreDraft.subtraction_accepted⟩

end Concise.IncidenceNegSubCoordinatesDraft
